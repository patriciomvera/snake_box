import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xee1cc33837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd159b244)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xea1941a825)) (.fork (leaf 0x17a2844e895) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x103e003fe)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224446889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1298a2)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb155b2b4)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11c63126e)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63dc79873)) (.fork (leaf 0x19224444809) (leaf 0x145683286))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12689c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3345688d)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x110619268)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf8dea25a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x11e88c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12be50278)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd85a9248)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2844f89b) (leaf 0x2bf))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10a60d418)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2744c895) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf05d9256)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb956b236)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13a8c4)) (leaf 0x1f636c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2744680d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe3dc024e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1722dc5a8b3)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11562326a)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62744d893) (leaf 0x152874))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfedf63ea)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x120890)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x133e6027c)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 37 5 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239454869)) (.fork (leaf 0x1021e43b875) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd4da2246)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0xea1cc1a833)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x107607262)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x13625449883) (leaf 0x14a864))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xecdd2254)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb5563234)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x139842)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f63cc59873)) (.fork (leaf 0x15a2744688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe0dba24c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x14227c4e89b)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1358ba)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x14620c11803)) (.fork (leaf 0x1b22644a889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xfbdf03de)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11f88e)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12fe5827a)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 17 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x12622c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdbdb035e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x20238440861)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10d613424)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x4e01c)) (.fork (leaf 0x13e2644b893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf45e1258)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13b8c6)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19e27c4788b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe65c5388)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1a233c668cb)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11862926c)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xee15c1b817)) (.fork (leaf 0x1b627c4d88b) (leaf 0x154878))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x101dfc260)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xcd593242)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x13666527e)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23a4728c9)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xd2d9e33a)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x13a2544681d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x105e04262)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeadce252)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb355f2bc)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x11e635270)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x11e23445883) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xdfdb824c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3544e895)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x11161b268)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722644b889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfadee25c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc3d802fe)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x12de54278)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x1021fc3b83f) (leaf 0x142854))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12581a)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233c2884f)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10c611266)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x5)) (.fork (leaf 0x1aa2744a815) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf25dd256)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xbc5712e0)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x10a16d) (leaf 0x125e44274)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x128820)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba354668c5)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x116e2626c)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62744d81b) (leaf 0x153876))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xffdf83ee)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcb58f240)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x134e6227c)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(inc h 33 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0x141852))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd65a5348)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xda19426845)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2b7))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10960b414)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x110a1f)) (.fork (leaf 0x1aa2644a893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee5d53a8)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x11b806)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12263d272)) (leaf 0x1be36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x17a2d4568a5)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11462126a)) (leaf 0x1e636c69853)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x15222414809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x12f82e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc758730c)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13e84c)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1f63d4798b3)) (.fork (leaf 0x18624c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023f44087d)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x10e615428)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12d8aa)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xc05792f0)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x129e4c276)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe75c738c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11a62d26e)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x102dfe3fa)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xcf597242)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x108175) (leaf 0x1376674cc)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1dc33857) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd1d9c336)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2844e81d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1318b2)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe9dcc252)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb255d2b8)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x102169) (leaf 0x1388c0)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19226444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xdf5b724c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de33c5788f)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xd219422825) (leaf 0x110e1a268)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x2402803004003004)) (.fork (leaf 0x13225c4a889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12e82c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x12ce52278)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021f43a86d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd95ab248)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xda1ac2684b)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xd619431823) (leaf 0x10ae0e41a)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023e478881)) (.fork (leaf 0x1aa2d44c895) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf15db256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba56d236)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x125643274)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe45c124e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3cc5b8b3)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13683c)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62744d88b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xff5f73ec)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xca58d240)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x13466127c)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 33 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021e43a869) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd5da4246)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2b3))) (.fork (.fork (leaf 0x10aa13) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x13a2644a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xae15429843) (leaf 0xeddd4254)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xb6565234)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12163b272)) (leaf 0x1f63746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12781e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1be36c4f89b)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x113e2026a)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x12222408809)) (.fork (leaf 0x1b22844c889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xfcdf225c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc6d8623e)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x130e5a27a)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x18622c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdc5b1360)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c440871)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10de14426)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x5702e)) (.fork (leaf 0x16e27c4c897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xf55e3258)) (leaf 0x38c3986b0ce19031c43046))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x128e4a276)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1478de))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe6dc638a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be36c678cb)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13783e)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1025fd3f8)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xce595242)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x136e664ca)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23a472869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x123896)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2744681d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x106605262)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x340580a012223846010) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12a824)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb4561234)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x11f637270)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63cc71873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x144858))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xe05b924c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be35c4f897)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x111e1c268)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x11620c05803)) (.fork (leaf 0x1422644a889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xfb5ef3dc)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc4d82302)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13d8ca)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023c4778e9)) (.fork (leaf 0x2022043f87d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdb5af24a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xea1cc2a853)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10ce12422)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x7)) (.fork (leaf 0x10e195) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12c8a8)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x126e46274)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe5dc4250)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b627c4d893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x130830)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x121812)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13f84e)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 33 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3946686d)) (.fork (leaf 0xf61cc3583b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x124898)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbe15c27847)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2bb))) (.fork (.fork (leaf 0xce19431843) (leaf 0x109e0c416)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2744a893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12b826)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb8569236)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x12363f272)) (leaf 0x1f636c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x14585a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe35bf24e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x17e2dc578a7)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x114e2226a)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfe5f525e)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc8589310)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x13365f27c)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x13224444809) (leaf 0x1438d6))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdd5b3364)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x17a2b44e88d)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1348b8)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x72064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf7de825a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc157b2f4)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x13c848)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14224447889) (leaf 0x148860))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc728e3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11b62f26e)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x14227c1081f)) (.fork (leaf 0x13a26c4681d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x122894)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x137e684ce)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23a4728c9)) (.fork (leaf 0xee1cc2b837) (leaf 0x140850))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd1d9c244)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xde19c17827)) (.fork (leaf 0x1422744a81d) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x131832)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16224446889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe95cb252)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb1d5c2b6)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x138840)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15226444809) (leaf 0x145683504))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdedb624c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x17e2bc4f88f)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x110619430)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x610a212422843084)) (.fork (leaf 0x16e27c4b817) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf95eb25a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc2d7e23c)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x12c651278)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 16 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23bc678af)) (.fork (leaf 0x102a03) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd8daa248)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xa213c2684b)) (.fork (leaf 0x14227c4d81f) (leaf 0x63e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10ae0e264)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023f478881)) (.fork (leaf 0x1aa2744c895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf0dda256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb9d6c236)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x124e42274)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2744680d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe3dc037e)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x115623444)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xff5f725e)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0xc9d8c240)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x133e604be)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 3 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 37 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021e43b839) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd55a3246)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1328b4)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x107151) (leaf 0xed5d3254)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb5d64234)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1398c2)) (leaf 0x1f637c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2744688b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe0dba372)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c4e89b)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11361f26a)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x18620c21803)) (.fork (leaf 0x1722844c889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xfc5f13e0)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc658523e)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13065927a)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 10 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x14622c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd219c32863)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10de14266)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x5602c)) (.fork (leaf 0x16e2644b893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf4de2258)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x11d88a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x128649276)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe6dc6250)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba36c668cb)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x118e2a26c)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xcdd94242)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x136e6627e)) (leaf 0x1ea394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 4 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x105145) (leaf 0x123816)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2744a81d) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x105e04406)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1a22c448889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc214426811) (leaf 0xeb5cf252)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x11a804)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x11ee36270)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f63cc718b3)) (.fork (leaf 0x13623445883) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdfdb836e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x17e2dc4f897)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x11161b434)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22644b889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xfb5ef25c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc4581300)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13d84a)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1161ef)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12589a)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb215c2a853)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10ce12266)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x85)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14c868))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12c828)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xbcd722e2)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x126645274)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1288a0)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da394668c5)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11762726c)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xea1541a815)) (.fork (leaf 0x17627c4d893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1005f93f0)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xcbd9031e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x134e624c2)) (leaf 0x1da394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x124818)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xea1942a845)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x2b9))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x109e0c264)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2744a893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xeedd63aa)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb7d68236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x122e3e272)) (leaf 0x1f637c6d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744888d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da394568a5)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x114621440)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19222424809)) (.fork (leaf 0x13e2744d893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12f8ae)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc7d8830e)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x132e5e27c)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f63d479873)) (.fork (leaf 0x18628c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xdd5b324a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc4087f)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x134838)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x6d05a)) (.fork (leaf 0x16e27c4b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf75e725a)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc0d7a2f2)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x12a64d276)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe7dc8250)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63cc6d8d3)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1422741081d)) (.fork (leaf 0x1422744d895) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1035ff260)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x122814)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x137e6827e)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 20 3 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1dc33837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd259d338)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x10215d) (leaf 0x105603262)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16228448889) (leaf 0x149862))) (.fork (.fork (leaf 0xe214426849) (leaf 0xea5cd252)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xb2d5e2ba)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x11de34270)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1922a444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xdf5b736c)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x17a2d44e895)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x110e1a432)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x640a813024043084)) (.fork (leaf 0x1422644b889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12e8ac)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc357f2fc)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x12d653278)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1de33c5786f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd9dac248)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xde1ac2784b)) (leaf 0x14227c4b81f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x133836)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023c460881)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf1ddc256)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xbbd702de)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x10616d) (leaf 0x125643484)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2444788b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe45c1380)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f63cc5d8b3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1368bc)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xffdf825e)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xcad8e240)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1346614c0)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 33 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd5da4346)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x20230440841)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2b5))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10960b264)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x10ea1b)) (.fork (leaf 0x16a2644a893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xee5d5254)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb6d66234)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x121e3c272)) (leaf 0x1f63746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2344580d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe25bd24e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f636c5d89b)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x113e2043e)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1322240c809)) (.fork (leaf 0x1b22e44c889) (leaf 0x151872))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xfcdf23e2)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc758723e)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13165b27a)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ee3d479873)) (.fork (leaf 0x14624c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdcdb224a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023e440879)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x10e615266)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x6704e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xf5de4258)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xbfd782ee)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x12964b276)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15e27c4780f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe75c7250)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1378be)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x102dfe260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xced96242)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x13766727e)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 19 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 38 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239464869)) (.fork (leaf 0x106a0b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd45a1246)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2744681d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x12e25449883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12a8a4)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb4d62234)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x11fe38270)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f63cc69873)) (.fork (leaf 0x15a2444688b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe05b9370)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee35c5b897)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x111e1c436)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x12620c09803)) (.fork (leaf 0x1722644a889) (leaf 0x150870))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xfbdf025c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11f80e)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f65727a)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 1 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2022043f861) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdbdb024a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xee1cc2b853)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10d613266)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x87)) (.fork (leaf 0x10f195) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf3de0258)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xbdd742e6)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13b846)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15e27c4788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe65c5250)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be35c678c7)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x13e25c0f817)) (.fork (leaf 0x17627c4d88b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1308b0)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x121892)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13f8ce)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3945686d)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd7da8248)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4d897) (leaf 0x2bd))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10a60d264)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023fc78881)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12b8a6)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb8d6a236)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13a844)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe35bf37c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1622bc568ab)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x114e22442)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfedf625e)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x120810)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13365f4bc)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15224444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x12681c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba3344e88d)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x10fe18268)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x79072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf85e925a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x13c8c8)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x129822)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb0d5a2b2)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11be3026e)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x15a29416825)) (.fork (leaf 0x17a2744d81d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x103e00260)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd0d9a244)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x13866927e)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aba734ce6915513b5e7348aa69dab39a45524ed39cd22a8a768ce691541399e7338a8a9d9f399c5444ecd9cce2a1a765ce6715093b267338a829d8f3a2453d4ec59cea2892761ce7514453b0673a8a209d7f39d450f4ebd9d02280a73dce7b13e53aee73d89f09cfb39f44f24e719cfa278a6e5c9d51b9639c44e34eb99b96270a75bc8af0d693ad645584aa9d6722b40874eb1915a0222757c8ad00893ab645480369d571eec45d4ea991761e944ba87a89d4f21cc25386129d4b08bc1c84ea391761d3c3e887a29d4322d42e389450b893a7e27988930ca93a7645b83b1043a097274dc5c90ae216d274cc5510aa6232a6b8cd711c853a5e5c88e5117253a5631d863d0c7e19047248e938e621cd44654e919c9a1d0c3ac88b900d60182747c8b30b6a24f42d94e8d852a0ba410782e29b9b27ec4fe8e6d895201e445c4e6794fe393c5404e69953a2a7c73bc57f021a22d2739ca8d11fe2a3a737cab91cd704c409c88b30b2e22d273ccaab1cae2ab2743ca6b14d228fc47d8a409d17030c52a4e899d12299452a8e7f1d123a0c73a8a651d1628545128a371d1239d47408a651d16299c5268a4f147e29045198a231d0e284a73fca2911f228aa745ca55141623bc5064e899d123a2c73a8a271d06286473f8a091cf627e473c8e6b1cde39cc73b8e691cce348468f89889ccf399c4cb4e699cd2269273bce77135d39ce73989bc9cdf39bc4e64e6b9cd6277273cce7913d53a2e73a8e831d0239ec73e8a3b147a28ac5128a15142e283450289f313ca3a2c7388e6d138a271c4e089b51b9a26ca745c9d50a562742744ce751d063a045288a53147e29047428a37144a285c743ca0313f623a44fe4e85948228fc51488f71455372e6e589b11c9626ca6e5ce6d136939d650d8e5514393a0e7408e7f140d3a067408e831cea39c473689d713b227444e289c7138226d46e589b29d0739f44f34e819cf627d273fce7f1cfa39e44f44e7f9cf627da73ec9df1ca6278273dc9ed1c9a27ba73cce6b1cea276a735ce6f1cd6272a737ce731cde26ea739ce771ce626b273bce771cf2347c68e89869cf3399c4ca4e779cd2268a73ace6b1ce22722735ce6f1cd626e2737ce731cde26aa739ce731cea347468d89849ceb399c4c94e739cd22682738ce6b1cda26da735ce6f1cd626a2737ce6f1ce2346c68c89829ce3399c4c84e6f9cd2267a736ce6b134e39b47378d171a2a25fa737ce67131939b6734899a9cd739ac7368d191a2e2602736ce67131d39ae4ce8e69915a2662733c8a913153996004893b0015398e00489390015398600489370015397e00489350015397600489310015396e00489170015396600288db000d395e00288d9000d395600288d7000d394e00288d5000d394600088d30005393e00088d10005393600088cf0005392e00088cd0005392645788ab118d391e45688a91189391645588af1185390e45488ad1181390600588a7001138fe00588a5001138f600588a3001138ee00588a1001138e6005889f001138de445800a9c6b20b40054e338fc2002a718c6cf000d38be36680069c5b1b2c0034e2b8d92001a714c6c7000d389e36280069c4b1b0c0034e238d82001a710c6bf000d387e35e80069c3b1a3c0014e1b8d1a000a70cc68b0005385e34480029c2b1a1c0014e138d0a000a708c6810015383e33f800a9c1b16340034e0b8b16001a704c589000d381e2c380069c0b16140034e038b06001a700c581000d37fe2b280029bfb158c0014dfb8ac2000a6fcc55f000537de26b80069beb13540034df389a6001a6f8c4d1000d37be26780069bdb13340034deb8996001a6f4c4c9000d379e26380069bcb13140034de38922000a6f0c48f0005377e24580069bbb12240034ddb890e001a6ecc485000d375e24180069bab12040034dd388fe001a6e8c47d000d373e23d80069b9b112c0014dcb8892000a6e4c007088e00126e3c007088a00126e2c007088600126e1c007088200126e0c007087e00126dfc007087a00126dec003087600026ddc003087200026dcc003086e00026dbc003086a00026dac003086600026d9c003086200026d8c009085e002a6d7c009085a002a6d6c429001136ae21280089b5310540044da7882600226d2c4110011368e1df80089b430ef40044d9f877600226cec3170011366e11580049b3308a40024d97844e00126cac2250009364e11180049b2308840024d8f83e600026c6c1f10001362e0f780009b1307b40004d8783d600026c2c1e70011360e0f280089b0304940024d7f824600126bec121000935ee08f80049af304740024d77823600126bac119000935ce08b80049ae303cc0004d6f81e200026b6c0ef000135ae04f80049ad302740024d67813600126b2c0990009358e04b80049ac302540024d5f812600126aec0910009356e04780049ab302340024d5780be00026aac05d0001354e02d80009aa301640004d4f80ae00126a6c0550009352e02980049a9301440024d47809e00126a2c04d0009350e02580049a8300a40004d3f804e000269ec025000134ee0028023000d34e60028021000d34de002801f000d34d6002801d000d34ce002801b000d34c60028019000d34be0008017000534b60008015000534ae0008013000534a600080110005349e000800f00053496000800d0005) (ReplayFast.packedGroup 6 0x3b0c7448e811d0639d453d8a6914fa28a47428e8b145628a45358a6913f627f405984fb11613a2e5018a171d1628ac535851f14193a2e5128a13144628e45268e8b14c13b0e7618a331d8e3a1c5244ec59d8e3a1c7628a4d14c63a2453e4e739cde2b0a82ecad715aa41745628e73158d41767678a971dae3b7c73ece6f15813b3e7678e7d1cf6298c82e8ec5149d39f653c8e7b14ba295453b8a6b11fa29a273dd05d14962924742905f9d8228ba82ecec11d8628d2760cec120ba417c73d8e7d20b6372a82fcdcd140141768238a10a0b7416c4e7847913a1416e45b905b13a211dc4e7505b916a274402189cea0b32e0c72d8b84a0af2ef472c8bbea0ab22ec5e58fe71799414e6398f8518e9406680c88bd1982207465f5019997e0e746604f679ece338c8048ce09ecf22f47b38ce3203233827b3cf67117d3af66818e631a0941466858e651a193b167618a391d8a411c7418a149d873b0c8288dcd1d7941468238a129b9b27ec6e688b100ee27f2827cbb1043e2eba826c8bb1e6a391436d87a2a09722f418c8f24a0932cec0d78b3ca08f282c2618a0ca08b29a4535855d0ab63922821c06d00c1410645c829503f20b2281fc8bf117621543d286d91ead40f636c87bf08a61bd281dc8bf10ba217c3aa8f56a073392472a8e46a06f0c8c0fe835ca06b1efc22f86d70de940ce10b823703e940c622c85b6a05f22f47128e1f0fe940b634f86fca0571bdc37e845d1c3e3922814c63f0c7a3c32812c7212049409e2508612a04b1c9c72450238fbe1aea6f9c4b50a6a37cc3194e01916a17047008ddf1c9140866f58df50a69380645a8fcd1c02170280fc8b50cee15f47e6501d8102391a80dcc4d189e3e5c3c688b89d4b0ec4752501987c6405e80488bca02b22dc7758e4700763cca809c21d06bd40462d888b2a01f22dc186900d807a0972805c7471175402643883e7117d401e29b8de7200b150c7245003872a0e7c46450018a3222c27ffc8eb02e53ff60cd80f902e93fee77b8e47006203027fcc3eb033e05c27fbc8bd07360c8c1a94ff586e20dcc7234ff3815602b47214ff1866a0ccc7214fef916e3e141334fed8e5e1ce47244feb91721a943da87431fd321b47f04fe78dbe08ec45b4fe591721da44b6876a9bcf14dc6f385329fc735dc6c083649fc31d9445c4fdf87be0c841eb4fdd8fee22f27edc7a911753f660ce8e469faf01d405b4fd59dfa0b747e9c7890f1e39227e8c8bb0f56255c3d64fcf82de23940b94fcd8b7a22d27e5c21506e23f261b4890306c53dd614b8f749f8f1f343ea88ca9f8b085417982dc9f8722ec449875709ee1e8a7e0cb3b034a2cf27dfc5e70bca232a79ac7571e693ef636b8e449f7722ec3aa86d70f493d9e6708ce31ece21d445c4fb98e02384c37c4fb78c9e232a7dac261116d3ece5798b089f632cec0d08b3c9f5f1f5c3d74fad896a18ca7d5c76d11713e0618d8f809f5322ec27087570f553e9e45985c90b2215a42d94fa58afa18b27acc8831eb13e8e24a8f3a9c17382c4594fa18ada159a7cfcde51bda14e27cecccf1cbe33427c4c8bb0f7e3e227cdcde51bda14fa7ccc6d30f553e5e62682ed189d3e56724869f0ed93e4e44188871e913e466138c389f1f31f472e8c7e9f0f33b47c34f8d864e0f327c5c92d07a53e2645d84df0da61eac7a7c97b1e9d39867308cf69f0f398467a4f6d9eda22e27c2c7dd061e22da7c1c4df0a293e061ef83d49eff0f5448883cc9ef33de429c4f7d9c5638bc3794f7b916616e42dd85b09ef3250c29d4e07840e1aa445e4e0b9c16381c2d64f7789b6124a7bac3df07a13dce19088bc9ee30ee408a4f6f9176139c44987a89edb0b1448d82c69ed7172c2e788ca9ed332ac1ba8cac9ecf33841f98ce29ecb1c544a287129ec71bd44b886f29cc333c47308cf29ec31b5c3aa86930d213d7e21088bb0f7e1b4c7a74f5d8c0e18147224f5b8a66254429a4e379ea218b471b8f59910e232a7abc6030c0239127aac4e10a253d4e45d86d31e6d3d4631b89650c5d3d3e45d84df1e9b1f5c3d34f4b8b7a257c2df4f498e321c6c4654f478d3e1bca7a2c8b31e8615ac2b88e451c921b5c34986f49e8722cc2d7895f0b593d067188e489e7f2cec0d18b3c9e7b1a9443687f69dff3bfc45c4f3b8eae180c27084929e730d9449083669e6f22ec3a787d10f593cd63aa8e449e6722dc798891f04c13cc613288b69e5f17fc45f4f2d820215e445e4f2b8d321bd2794c231045a390a793c8b71c923c3435787129e4b22f41a9835b1afa0dc47234ef9846a3be2791c8890c593c8672785f70ad6159a78fc87310ad3c7645881c700d202ea78dc5df0bca3bf278cc1c702a606fa78bc2eb05d2391a78ac88d10d6208444d4f138cc2199c4654f11917e21744bd88589e1f22c403a81c701753c3638e87171c913c2e22e871d0df13c2618d83d69e0f145c4584f05864e3c0e20083cc9dfb1dec77e4f018f6e1ec44654eff9c521da477ec77f1c913bee28d88b09df308cc7214ef781b2036c7234ef588060f32779c3cd1de30a8414f8e429ddf1c4445b4e2991721d9471487689ddb22c417e806b016d3bae13582711c8d3ba66898d229d2f3a5c5ce4ee79d2e2e6a772ce9717313b8e74b8b969dc33a5c5ca4e799cf22ada76fce7915693b7673c8ab29db739e45584ed99cf2)) (q (ReplayFast.packedGroup 6 0x3ba667d8ee89d9b33e47744ed799f633fa76fccf919fd45ae8b58ae89cfb45ac573505da2d641745754edb9db62b3a8b5d16b1cfa3b7c76b8ecd1d9e2a628b5cedb15a545a676d8ad09dd333f47744e6199de39827b3ccdf1ecd459e66e8f66a123336c8484f9d997a3e72829ccbb1f3939c665c8e709d7731c475d4dcd98de37327c7cc6d1f1e414c63b4f8f9f1e32028b2cc1d22c7301c83bcbf1209f41545ed4ecb975a3b2a769cbab1da53b565d48ed4a0af2e9476e50559dc2415482b8ba3209e2eca82bd0571781415682a8bce9d2f2dcc74b4ee796e23b9a772cb6f1dc941665b58ee29dc34584770905916d241dc5bc5059a0b22e1a8b0cb5322bf2cfc8aecb2922b72c5482dcb071d732bc4764cadd1da339bc5644ed994de411a737d0191cde3b647688a9114da3b22737ce6f1575406652b8ebd945a290a75fc9c11d7d41464df8ebe9dd33ba48288ebd1a1141468288d109dd33ba480c8ebd1a0d40668288d0e9f3b3e74666901919893e767ce8cd49ce339c46659019198539c67ce8cd29d773aec8298c7a9d773e3c6424dcd9b9a414c63c4dcd9f1e320a765cecb1b9a413c5dd4dcda0ae2f22765d05517ad3b4e7698ecb209e2ee2765d057178d3b4e82a8bd49dab3b54769904f176d3b4e82b8bc49dab41545e94edd9dba3b548278bb49dab415c5e14edda0aa2f4274bce971dba41dc5c04edda0b22e3a773cee71dba41dc5bf4edda0b22e32772cee51dba41dc5be4edda0b22e2a771cee31dba41dc5bd4edda0b22e2276dcedb1dba3b3454a8ed49db739bc55f5047a08e3b6c7698ecb1525411e7378abc9d7f3afc8238dcd1d7639c475c905aa2b3118484788b0a2af331c1da8cc8a2ab1f9c2b785f721a53bce45f83ff1de5454e45f84031de5454644a8391027a35c2838cc4d189e406c838514f9c9a1264249514d9c9a01a40304ffd87fe41a2819ce51206540c645985cd2061419643790649fff066c07c8fff1ff93dd67ba88be9f43393c7d0514b9c9a021403051499ca207ec18e81f4a28f3934035829900c13ee670b8fb89ec339447b04f779c9a3dda79dce4d1e753a6e74d88b2a28b19ec0f05143917e21bc3f288569e0b3c1445f4f7d9c5638bc73f8f7ca2830b8449082e2a08702bc7268083053205448214d699ab635a416f513f85ca23b416f513d916214544a48efaa27722ec3d289550f5944e648481be9ccb19f473288250fb622727b2cf65116d44de72a80a0a26b170445a51338b8e22d2898c3d3117d44be1e688bea25b396c341512b8b8622d2894c5c51169449e2db88b2a24b0b0445c51239ca21a4272fce5f105d44863fc88bca23f1c3445b511d9cc6109a88dc0bb1161446628988b0a22f144445851158a2a22c2889ce5509b144463b588b8a21f1d9c45c4eb39cee3aca758c4c31d61443672881f4a2171da445c51099ca61232883ce5d0fc5441638a88b6a2071c4c45b51018e1e22da87fc7ad117543f63d288baa1f71e9c45d50f986a622f287bc2bf117143d616188b8a1e70b1445c50f1859222e2877c2c7117143b672b858ea1d7393403050e9816a22c2873c0bf1161439605b88b0a1c702e445850e1817a22c286fc7ab117543761ad88bca1b70d5c45e50d986aa22f286bc3591179435672f83c0a1a7393c2b350d19cb607a2867c7a31175433612f88b6a1971fec45e50c98ffa22f2863c5b3116543162d688b2a18716d445950c18b5e22ca85fc7ff117942f6731889aa177099c45b50b984ba22da85bc859117d42d642e88bea167215445f50b18fea22f2857c85f117d42b642d88bea157215c45f50a9879e22fa853ce4d0925428e732842aa14b18f47a84e7f92e61be282fc8bd103640247ee508f806a11944594ecd9d9a423c5398a7514d629a4743905f211e29cc534854914d5417e45880e114aa2964522905f1cf728a451584f51175423e8478e7b14aa39fc73d8a55214a423c851905f148e28b475f90471b9a3aec738905b1d7226fc47089c0a14b39ec52a908f1162290452290a320bd39fe51f8a451cfe417a851ca29015228aa850c2370472390a84fc8bb0f4625cc7ed509d95da17445774f3d9e7a22f284dc8b70fae1b4c3895099864a390a84bce65083610aa84ace4b0daa11cc22650938f0a1e2c465505ba0b6274a73dce7b14b93d9e7b38ce6a1233d9c672508f9cf6297a6e6cdcd13fd411e8238a0ea11b22e435287c70ec9422e0b8890102e94226352876ca10f300c1398c04a10b2cec3218b3ca10731343c08c4ea1032cec3248b3ca0ff1bf437d881b08c622cc01a88b0a0fb22d423a88231f9941ee7f387a4a0f317740a48e491cb2391a83bcb770cf62dd283acb491676245459e507398061c7c60250718f0e232a837c4c3010a18b2836c8b1016e23cc05a506b9ca20a548195069843a0da2833c4a50f8e40b6786902d1c91419645e887310ee22e41028352a0c722fc7ac88cb10ce216a830c8bb1e023f6a6e5c8bd040a0fc41a94ec78efa1de44654f039e0622fa745c8b1017e237c05d4e8589823c8a73ac4550de93a0e0b181611c853a0626085329eff3dfc45f4dd59baa37743794e8988ea11dc761c263116d3b161db90129ccf392c2264f2d81fe3cb44594e698e8a1d047224e7998060a0c6024e7391761e9c4bb87a2a0bb41747398e791cd23b3c54d8e671d8a) (ReplayFast.packedGroup 6 0x13c472252db85720af488d52d98a72374429952d79112102c172521d9162150c22d921d25ab251c88a522b896a48aa969c5450a8e232a90ed21d11614b462538fe0a59f25247d552cd9c9211ac80352cb8a8212d429c52c989763dda962c81d25894b1e459881b0aee3d0a962c39d1179389e37b8e270de94b0e22f812d11654b0610c910ca57f13047ad4f4b9e9622d295ecfbf22114aee7fa8f38a48701f492152b98a9a152c4655255a53a495295bc8b50b9215ec89952b5916a17242bd8ea0a4b33c3492c5189984630dc6229188a5670e6c45e52b19e1a392435086fca55f39dc7505257a4ae1bf2956c3b522014aae13c8e46a55310041eb4e9b916617242b88e9b1282449a953c39311914a962e48e48a547172c89a52a19ed232ba94fc695224549e603a9278a53b37b46f28534a5372bb40a28aeea5332cec3268b3ca08f427456d91649f5b30c46208c50a0533c348148fac9d0f12ec3164ecf9d9e3a1c8235297a11e117c8725295a0a2423c75f529397c22fda948caed0bc62bba947c571251b19947534d49a23643946b48d491c8d4a2e655881119594a2688d8d4921c94a1e576814115dd4a1662682f7189d4a0e1b1891f06cd4a0664a8ca0a4ff1944724527d95da1774577527b96262c6a93cc0fd02d949de1f083d6a4eb2cec3288b3c9fa731347e98c4ea4e737dc6f7910aa4e303f486b4e038c66380c316526f9f5637c47f0526d84360d7a935c699224549a60eb81df2469499e0ad815d1c8549960a781511c853bbe45b910112de3bba931cc9f1ed246446518caf246d49865cf8e071741497e63491cb18d549765cf86a7174148d61b79234a4b7072c0e188c8a47322242608e851c0618ca8c4d189237e462c630918d1b9a48e2924c63b24914966724902d0d3e495e4a086faa4ab40848855253916a17247359132a4a329ac534924f81ce03b4723524da1a63912925ce491dfa1abc3bb52498c82232a923cc4518a949166ef8dd32265490e03190eaa4833154630523f87620e42882c8b71e1a39243579104a47b206c785523b92b2404291cd191191a48dc64b8ca3195d48de8298e711cc2424476f8f871d9948d61b688c89bbb374c6ee8534a46718fc72452318b221654722522f96362cba916c6f712d21be2915c63f0c6548a6252876ea44b1f6491252279ca23912912c4c108ea14ca704cfdd1c1242fa911c57b0c7a18d2910ce0d1c0a18d290fc53d129a14da7cac6a51bb31bd46ec86fc9dff22e477f8efd094a3e5290ec45b0a86400290dc541096e14e290cc8b90d4a21fc7f0521788be206c37a5215897a429a909c8b10f8a117c45884a70cca4462908c1c303aa06fa907c8b91c923bf42529110a41b1974900501787ea405a905c8b9094a478a904ce4523ee399a903c575102242c2902c4c3010614ca901c6592403164c32a51ff876a0ec488f51fd8d4642c28e2cf0d0c9647126fac4b51f3614fc6fa8fe4a3f712d42a0853ea3f3114c73351f78b3e167472251f58256390a8f9c4c3010e14ca8f8c6970d56448a8f7c8b51046173c89a4e01a23e44047108e00a3db166c2cc8e44a3d7115473351e9863e0c7472151e780563f5a8f2c8b9093e21fc8f1c8b90d4a46f28f0c8b1094615047834e2ba19238ac7ee51df8d36448a8eec4b1229d476e1968319064e22f48ecc86f215539b673688b0a3af23ac877500987ca40248555099864642627ebc8b1039a3f5a8eac1f92219474e10d910c9f033e0445f51d183fa44328e7c331065e390a8e6c0752249402680483f31179472e18087c71171472649f88b1211e1f043da90e500ea22e28e3c7e50fce39128e2cf490c8a3c328e1c7e523831ac489151bf98aa315c7cb8c41185230c28dec8b90f6a3f828ddc1ad02d546e61cc83191d493c561b783fd06d1398e3de8e630cce3c528dbc8b121ce239c87151b5881204241af5163a2c6310a8d9cc2d188546c66168c3ea35f302460f51ada0aa2fca8d5cbdd17e5415e5ee8bf8a0b3416482b51a996822d5282dcb4116b5458675c8b2a9dc72c5c5954ee1962e2cc2764cec9161139be7378ae49dbb2b2c572515f9cde2b7a8b2cacb15bd458e8b19165185d458e83b9163184141de82790771815413e82a904f17e9415682a915f1dba3b845d35055a0aa2f7a8afd15f1dc645845b6515fa2ba457c5ab515da2b645745a1515b9d72456c5964eb99d72416c58c4eb99d923ae45854ec99da23b2457a4ed19cde3b445704e6f9db239bc56651a79c9a02ac035815d00c140e614787250e520a2481c50798bae051c83c4fa39c9a12cc7d151a58cce398c3e1882110fa226a8d1c8990d71468644b84aca33f0c5401c519d87720a4a8cdc3b900914666207820a9ecf103c0894ebd88460e1280cc423060d3b0621181b29d9f3b3c76050479d9e2964823901914e13b667678ed91d7a296a7cecf9d1ecd459e7ce9166a0a7414c8b35197995232d28cacca71969464e6548cb2a323329c659518f991e32728c6cc8f1935462e6328ebaa313312c62d51879892316a8c2cc4b18b1460e6248c58a303309c61d517f97fe30528becc01182945ee6008c16a2f33b2c5f44e9796c23a5a8bbcb631d2d45d659c8b4ca2e72cdc5a6517196722d3a8b7cb111645417682e8b00a2db417457f4ec194b23b62767cecf1d8228c2767ca2d148d))) (q (q (ReplayFast.packedGroup 6 0x34dc928932911614c7e98f8e70a7df3114920d2411b994fb660193e318094fae6028c0304fa4fa683988b6a7cf300c4948c04a7cb09f414088c8a7c71c7c14088b6a7c30b4461e53df8e8e0a5c45c4fbd8db23ef2854c8bf215224bc8985101916e1f5c23a9100a7bb04dc45a53db8fae14ca9ecc63312ba18c29ebd36f11614f06270849b0bde4f0299fd33f116148d691a80e501d63fd29eac84d10a644ea6cbcd971c8d4f4e7fa8d6382da358c0b953d1964e42145978b44a63b22cc22f931ca79f0fc403a8176a1ef22c452090f6a79b300c6028e7904b209e47238f1700fa450279fcf3f11754dbe45d84e926dd4f2e45d8ea312a63cda79fd0ff12a6433a968c87325a13f067e08f3f11913f660cd8fd8a79322c40538f0ea78f0f941eb53c5917a15cc7ee4f23897e180c79153c38e9a1d4472253c18ea212fc85353bf96762cf4840865311954ef614e81f9045a4b02825c8bd07e2080c82553bb917613cc9da52a7872e4a9a83acb4b20ea2c9c59753b9916e08bc74e53b78dee389c9228e489fbf0a5c2018fdea76b22ec3a787d3213d3ed645b8ec3123a3ed29d9c217052a47429d8c8b10cca4e92986c8bb0e864c329d7c32923a54eb623993ab8b2a4ea62288e66a74f4a6493a8e48a12b165484a53a591621efc22f9114a74722ec3a187b921f94e7e057939ea09b22ec82690cea743352c6a790e8a73f020c875539d81460294721539b85f623229ccd34d192d4e5e45d8fbb21fa1b647ae539580ea3faa9c9c4a31c914e4627c84f71c894e3e45c820327094e3603a8e6d23794e2e3e087b521e54e2679690b0a70f0b8448e82dea70b22e487888e721e94dfe9bf88bca7070e6c87c4e6d80ee39b29c0d2f11ca6391a9bfd12112b642fa9bece5305e6391a9bdc10706bd4de607b816ca6ef22e434e886d1f554dd68e183b1116d413636e904ca6e71f948ef5371839a05b29b7c7bf21f9477e36b91dea6db09fc464536b8d660da29b4c0311c8d4b7e45e8e45238e4b7a9b3c7c10f6a4492868c0dd21a13d863558f60a6cb22dc8398c0c9c5b1bf46ec8e2d1c9148562769214a54722d433792a29deb22fc0af8ef4a0832bb457781470292391a8ebc29503f2475c82050058a8240129b1c537129614ea9b0c8bb0da61efc87d4d7b82da35ec0b8535f9cee0d8a9aec4750a6d4d6e06e80df11914d6614a821b23a94d5e6cd8e46a18322cc1cc88bd0aee207c86052038cea480a9aac04308f222da9a9c8bd0732372a87bcecf1db24b8c52a52a987c24aa282ac8b920aa43da997c8b900ea4cbc1f89055925644928b4c7d709e6433a8c4c7c11f0a43fa828ce571c91497e45b88230e363bba967c8b9259e443a8abd15724be41446098c25181a4622931d15724c548de8ab9236a317497c8c54f8fa4be3e3a94ad29522d1416692e90589d7f4a5492e8ebf20aa2fe276ad25d1da9457694a8ebf22ba2d6a769d25d1da545e692e91789cfb4a5473e4edba52a3b6a737cebf252a39ba8b5d29522d5413e94a925d1d7e413a8d6cebf252a49748d65161a52a3afc8b0515ba52a3afc8ad50779d7e4a5492e9077183d457e75f929522bd4d4675f929522ba2d52764d2951d7e3b22768d2951d7e3b4276cd2951d7e3b62767d2951d7e3b3a75cd2951d7e3ae4598516fa2da45ba8b1d29524ba3afc8b15053a2ae414a7ced1571f39459e8ab91669ce3455c738518fa0a2463a8c6d0512319373692f8dcc9d77497c6338ebaa69f4144645534da0a23232703c6a71c0e22e29a5c8bb09da1d5c86753499172391499d86991fc14d1e09d813d1c854d164858390a00f370c2349006a6873e143eb87d3116e087416d5341825e22ca99fd0e111ba446a99ed10f12d2442a99dc7490e96391299ccd931c8d4cde459912712b6404281ccc032072301299ac02d21c94b463dc92d0a6672cec0d68b3ca6630bbc17a88c8a65f22e403a83f121ed4cb645f85ff111242ca995c1c722714ca6535854914d13eb645c8c2b1f2e3eb2993cf2d0aee05d2992c0e501c6400a991d1c71c8a1a74400532188423f6a980d1c72602391298fccb1193e328298ec66521814c6e65592f119594c660ec80a7037d4c5e75f92951da23ecc764909d15b54c563e090dea6270734872531180ea01dc7f0530f8db24c363da90fca61722c487188e521c14c26233844f1ccd4c1e037819d02e93f5e458803305fa3f5a93cc3f124f14c168438bf726072f645f05197a0a2497c64988bd17de22dc5f18bf71826309461a8c4518aa31846e68c8d192e465c64a8c8b1f1e317c6288c411862308c97fcc0d181e421c5ec91aaa32f455c65292a1232e459c7388e6121223e1c97f505d8c5e258431652fd8da21b547225301917a21b434e8fdca2db4a548b6930115b2498497e905ca60339f482e5261a50e2b12828cc87065a322294aca8d1e5a2a3a75fcebf252a22c42319050a4bb497493088b8a4bf31ac634925f0f9222c297fcd011dd14bf676d916aa5f713b425d90a6a5f313c423791eaa5ef427456352f5843a4bce1d8835e9f0322fc1ff8f80a5e320444078e48a5df0be417f88c8a5db1f0489d52eb89da12ec29e51e79162479c93252e98986130416f52e79f0a1f4c1725207a40e22f2972c4f108de399a971ca6b01c229a2970c8bd0d421bf471790b0a5bf1a6c7ee52dd89da) (ReplayFast.packedGroup 6 0x240486d55018f3a1e547d554ffa732328aa7ec6db0dba3912a7dcf011f554e969698663274953e60ec9405037d47d609991f4a9ef1ee43b751a9a35241628d3c0850532469a9d6c4e50dba4eb2a7ac2e311e20b92a70c2fd29c153ce5358a690ab2155c46553c39c8a4f0c89154f1a67622e287bce7b14aa4ca47684ed99cf63b6487b54efa86e2fea938c8bd073649c2a76c08505b553ae15582e4a9d30c848b84ed9a6523b62a73c8b90f6a3eaa97cc6d925f153963cd87a10a65538e7368075221d538645c8205265d4146179878920a147e627291f8a9bf0bac03f9140a9bb021c91b54db9dca2d145ac54d9852a390a91bc2db12560b72a68d4d12165517e458930b21ce1f049884ee79f5a4d3a968d2d111713b968b58ee49d2f45ac8ba8b351d2e2d248bc8b5d22fe3b9c7c8943723062feca008c1123223094a2f9236a0b345ac82c54d7a2d63b9a8bbd16b22ed53568b58e96a09f45ac82751ada2d646b283bd16b20ed534e10e8f64a9a3258c85754cf89be1efc3d754cda02e42baa65c40901020b7a828d0511c8d4ab61d892aca9930a54107910ca98f0bf445c54c5916e1f5c7004d5785361d1c45c4d979f0a4b9c6af8d96a7774eec45d4d539aa6355c16d54c39af63c5a6afc2e51abe0b6aa60c45f116552fe87d94bd92f6437a7c4c8bb0fae3e22a5dc8b10f8a117c88c54b9917e21cc39f90b69e3f22fc3a18f1ea96f03f40e2926500da05b2a5ac1590542020c8a654b3917a03ec1b990d6a963420c61e527b969241d4842927aa45b4a147e98e531fe940b6786902d08ba48b2a57cdf10ebe1d7471654ad87e205b2a55d01710de05b2a54c37b06fa391aa38c46f28e144ae45a846d2255529e57685e915dd4e061be9380a44b19dc91254a587ba44727e8c8bb0f6a1b4c7e854a38fa6527a955cc03180a39e495554a1920e48fa894d13322524d541da90b8a93f22ec96e8e450db2437a893d1271282430aa4ec8bb0f6a5202a4dc6570cbe232aa4cc6a326fd525e23685cd2269525672c8e48a407224c2fa9202a9274bc49c4538186f64e02a48cd6127f9523e1c390baa91b466c045548ba5e60ec4a44cd7906d1513e45c877b289d521e2e6844f218d521673b92f2a90736d46dc85910ada15f4a3753bb91264eeaa40c8bb0fa23e62a3fc19f03322322761c8b72176238c761547d8bee17e4722547b98063fb460250ed8ae218f42e490eca8f322dc1db8041217151de45881c728eb22c406c93fca7370c0c9cd51e1917e5144859544d9162513449e91e0a2d72d9ca198b64a31f463c8b5947315c545ae8b58afaa8e72bb45778adb121e2b62805cc1b18320a6c80588b8a8e3138c8fc546fa38e4932a36c54f0aaa3922a35c6f923921bf2a34c4c125b1364e6cd8d9521dd4e2e3da87c12716364c892523f864e48fa864c8b105fa00cc8365121917a44844b590c8a8cf13ac2778e44a8cb391c7ec807328c735846b38d59226d518676283b7043a24cc1b0545f986a32bc6228ca328bb3154a069398a8b72b1c76e88b315ee2be49438ad922c9516634c8e692245515e26e8654a8ab4d3c8d8cc5118a6420c61e91b0a8a722cc2e4857321854e4e70988b926ee21b471193931fc1514614d88b90e8622eaa27c6a3259d513645884a30a824002a25c7d9257d51260b9944791d605d2a1fc743287d511645d874f0fa6433aa21cb3b03562cf2878c8b921de23ac878544187de4472a1fc86d1da945c645f83e1215145d68ba917116762cf45998915164d50f645e886f1fb950ee14d909e9d971ed43a187ae9bdb44546f691189dab22fc8558965215d4d366018737180947f645e85cf0b96169c2e48f011c9220248fe518ba3164d3275dcebb2699463675d918c9dcb3b9476a4e7d9cfa2bea8c7d16b15f94d369a6918ea4bb4d3464c4ed39da649747658beaa8733b4c5f354379da62f926e6cc631b9950d67cb88b91fa6176c2ec9070a867073c45981d30cd222c29bace1326e94c8e4369322a39f34b48e753d386760cfc9e9539792ce4e5aa18c1c724ca06fa9d9d0a11c8642649d95301a60222f2a17cf8528454f5e05693d6a39b22e41f891cca1830e8c8605169a2d222ea97cc59525f1401e6e09006a85b209c18c8390a627114c458845508ae4c4c459530fa61e22ea8e1c7532385474618e821b23a150ae80b83f6a81f08dca0753bd865e4ef29acc23306524d6290ac75124294dce3aa9372a12b115484a542986460a540fe9032a67b4cf445c4eb59cda3ad2a13ce071152082276ed2951db9509624e8f3b897e3ceaa11c8bb0f72137c7ed5421884242b2a0fc69d0edd507643990aca8372224856541986520cac721541790da22faa0ad1c7216d504e27386710bfe4832a08c12f1165503e19492c0a81b31846e64fcd88ea3f32a05c1c9038223226e8c57d0bda37428e7d1cf2581502639f88be9ba315bc869512b8b9a44aa6edcddb1ba244caa03c1c702e1438687088f521d1501605780b11c85500e3529216a803462c8c653eda11e439a9f5d3eb27da23229ffced11d923ecc9438ad8a6ab4d5423b88b49ab335646ae8170a7fb22c40378e8a9f1f31449a7d34f18be3e3a9fdc80719594fe63da907a9acf35946b581709ac335846b38170a7ef22c4783893d20014a962e692a4a7eb19cc32a53f38bfa17ec72253f19a72)) (q (ReplayFast.packedGroup 6 0xb728c0c6e1180954965898b1b1dc25492769cc4718a94dd682b95a52a7241cc5f791aaa6a32c4c8ad91a92a5e4d42aced47f05165672a8dcb3b167a4124a8d4f339dd63cca83cd07915d952de6559381195947f623491349baf16ac6eb91fca59336ec6d992c89a4b34b469294b6a8b31b5c6de94589c2f385c3a99374a90736f43009482a2ef45dc76954d5a9aa3b4a8bcd17722f13b5ea6a91789cc3398476b4edf9cc23b7aa99d53323014e4ea998c36aa6f54cc61a4e7d9cfa54da8c7d18f2a6d535e5af94d6aa6b2be4a9a51299d4244a26cbc7d31b2d386670c9392ab8f571c45c54e7a9ce22e289ed13d1161559eab388b2aad355a445c51c18e7a4702a9dd53b11614ffe9ff88ba9f5b22c401780ed21cd47868f088bea8e3167ca38520389e6480a8e7cd29239d50fea1f88bea09734e469a904aa3af475c45c55a98e8a56a275fc49b1d7d5416a8288baa433486445c4f079e0e22c28fcc6d923f152d605194b4a99307dca6451d1852a474275bc21f1d6d3e1e7c38facaa1f35aca875197a802465aaf2c15920b301a40b655bf94d629a4adf9250a11b405c1f0908d11794436106910caaeb01ecaba5351a6a24162ab7d56f1955578e5a2905aab1b2fdc5a3958ca483311c920559dab3a3f62772cf2d02d945768ae8ee4abc313842728e44abbf22dc7758e47041a3cc2aeecfb31dc1576e25e8f78a8b7516ca9a5539981e54e2aecd39924c5575e5f095b6abab42145a25571843a55c2ae9d13f05ca4ba47c28f5aaba311a429e55cf9ad60b72ae6c4c32685572e97390deab4329ac53495a124a1572692a87971bcd56461869590a9cf1a7c3c494e6ab8f12943c7933cab8b11b488455c38d3e1c5c37d55c19cae4aaaadfce5928d956f682291acab77401c72455b9a4ba328a9b2cd991c8d4f9ea9c93e726c956de5fb95a4aa4b54947d88b44a2e345c445f55b581d248d2ad9cb5d29ad56c63cb9254a95332aca548cacab5f2bdca9a55ada4fa4e9a794cf292b4d56461509590ab5701fc17b82dca0f341e457754ed854253b2ad4c49f2b25569e77891cf1c8556966069538ab4701bc0b555a19cae51b28a7c4b3229d567e45d87b527223aa2ac7cb452b1d5676142947eab3745947d9559982ae056472155979aba35ac9c355958f6a44ea7f3cfe71175564e2f792faab23020c16d558f97ee56365ac8ee517c155beab78cacab173ecc58e558994aa4ca475c55879f663b8a80ecf1720394d366018c05269a1ccc4655051989a313c9429050ab0b2f8c5fb50518f1e4142ac1cc412b033034a9c8c30aaff300c13c8c04a5ff4bfca9c557daa8a39649d35525963a2c9c9e88b2f2a4955ee6208f8ea03b0b941708211203955e65ac8ee4aaef3ecc58e8b2eaaeb0194875535785ca357c9ab5573947e22c452a932922c13abe9aa8eaeaae3357c775556f86fe0e04723556d88b61bdaab5c8b50ce24ad2ab4c6a510da49baa96ccab2a5a32b2ab3c5c90ae6431aab2c29f275d525ea4b88b49f0f30cc62091b11f0e314287cc16502ce43e2ab1c4711ccd40ce8198e42a94b074418194a4a35f21f443d88caa35b46b482791af2ac3421c5ec5077a0ee22f270fd1ab235d388e7118e1f1f55557e0e58303223955762f685ef1c894b267ab92c8a26f4cc489b555ba4d24372aacc6ab253d44f622c85432279434e2be90d2a1bb437445e52cd95b24b3445a55578fae437a88cc7b922314b368af92ccaaab11cc73351c18d3a470290cc4a72431554e9428e472aa331341798c4ea59b3ecc97b90daa5ff2fbc45b8be317ee4bfa965d2cb2599553e7e387aeaa9b49bc786537d989a313c942937d1fa5552e24e92c8aa931a748e15547881a100485755459676540c59e55439caa3922939ce2924e63922aa0d1ad235d54fe62682f1189d54f645a8475203d54ee272845322313afe2f792c89d2f22ec39d87d121bd3e1e7cb8c28a0673bc48195091a1223e1aa82c7b90e764ffe26f8e7b8fa6437a86dd0db1cf64ffa805d00b2a0a3a5a8abd00b2a0a455a8cbd5052016465a98bd0db1cf64c5a931d50524c546be80591aea2d7436c73d916b1d7d457673d90db22b9460680591809f23402c7c84e6f9cf639ba8d6ce7b21b646b28b0ce7b21b645828adce7b21b6456a8afce7b22bd4d4673d90db26a13b2673d90db1d913b4673d8ed09d9f39ec7674fb3a1b63eca75cd0db1cf63ae28b7d0db22dd45b686d916d16222c928b1d00b21b639ec8b591629cc354147304f87aa0a3e1aa9cd00b184554de86d8b0eaa6b436c5865533a0163092a98d01707c242aa90cc7c5243148ce31e9232a0ef03f41f090f8a09f436c8058e7b209e46bca839076aa5f3ec4593552da9523954978552ba02e547c82a55299cee4bd26fccdf91bfe3f72a93c8bf1efe055c7785525968e2c4c77154abaa3e52aaa91cd4304d1548678b88b8aa3f21b403a88b8aa3b11d46f38e00aa3706a4464505ba0b63b927e8c7d71fa154667c287d305b9545e07b94aca3c342b44be91e0aa2b086c16f5513a03e53f2a88c7d726b9543e6cd8d811c8d428e18590a2aa1b12eca7e550b8d4a539aa0ec8bf0e865072a84c0fd2959541e5f693e717dd5416674840b19d541d659a90749df747dc33a86549e0f3c1c49f8efaaa0706b40d58e46a2e3054c8b850db9606055458250dda1ba) (q (ReplayFast.packedGroup 6 0x208485e5665acca22e2b1dc6512c7551666db9458a08f411ca2d56db9a6a34c482056d99a7634dc82056d788120b72878c8b903fe0ba487855d9917a324caec4d71a11e43926a0c5251e0d363e6c78d411ae1351e85d8d4721715b564838390ada70e649a24fe99c0e07e47f488b8ab6b56d445c56d182aa102c424912e9b9b46c46e65571aae222dab67c5731d1d55c6ab8821d21754b36966959aad9b4a9475056cb80763cc2b64cf2d0ade05ca7fbc8bd07e222f40fe8ff6ad8f0da44828364a8830e84a2056c58e3a4422b61d2a5218d473645c8205239956d60fc9124a46b48d4ada80e31fe95b06459856b2639540ea8180f902d55afe0fe90d8ad7b1f5c73956bb80e60bac87956b980d64e7a8a4c21b22913a5645b83b700823a54a3c56b78a66038429f532d9f0a427a715c8bd0aee21bc715541b917e224c3a7941b12fa4cb2b5ad1c7117d5ace43790b6ad6321b4a9756af912622ea7a0c8bb1fce08bcaab88b6a78b4f147a090bea1df22e414a81f921dd5ab680b83e521693ffe0a581c51ffd5aae6df8dc11fd9566e56c88b511662b1484e959aa91352241af56a99b6e36cc6da94a311755a9e30192faa43b22c43df921ca343468475a56a5916e0ec410c90b8ad035a0472356a3843a522a792c8bd1c8e080479256a1916200c406d90e2ad3f5754abc4e2d91721ed445e886d1036542cab48e2cad3b4ccc820569b917653f48b45699a5123c5ab4bc8b105fa00b4836559d83360674ace8287051a391ab4ac74328455a4e465880d1ff95a462bb943ca5a322e43a192d0ad1f21bc8e38860a9f71f3487d4ec79d8e53ea7fbc8bd01fa3fda765c6d31d953a5649190cca05b1b4c8165685ad0a1cac74a568d96362cd493d54eb854653aa8f5ce4525ba47aab45d35508ea3a72a10c41d2841593eb2788baa0b708746af55d59db24a5457195af163a3ae4aea8fb2aa5f22fc4498743215545762f990a6a3834bf48e0560da2b65832a92c7d9096e1dda938c8bd06323fd493856578c8e4712b14cbd92c513cc645b90cd124e3cc294dcfe70da648fc45b51e591721d148f2504195da2bbc82088b3213a22d494d9656a70b3c5c9c2536182a24caaa5ec8bb297a4d8298cc1c702964c627d9ced9252a2b8cad791651f665494589915b22ba54bc82d568988ba4cdab43d4432b7d5a16924872d1d295a0e40d962ead033fd41098368a22f22c43e2845f222d59fe07d837321b159f61868e9cacef22fc4369676acf73ef4a6750118e664042906c67524194dc607e9370acf3546c13a9048acef471c85556758f6a3ef489d567381f606ac0b551bb80de46eab38c6730bfe515ab37d205228d39e61358e78acdb3e448c1566b90364c02a52c417294959a67de90fca6db04cc721504996762cf48249545035209ec9b650bd8cbe42f27e8cfd1117539e610890baaaff22ec39d87d32c7d57f6ad295fd2afe39e4aa291a8accf3fb437b56658e7621e43be950aacc729ac2ab8a68acc31734863565f97de402a77fc8731dfd38b6352886d2c5e38b422a91c727893efe3be8fbea8071f14a01565da58a0e42a31cfd928c6391ab2dc7c508be3d8ab0dc8bf10da586aa2bc65d28ad596645e881b0ada1f9c79e541b917e17fca0d547f9fb203aca3f54bb9f9e05bc73694baacaf050c72356559fe6439285ec7c321793efe3bc8efd08ba3efa85ec88f10d242f273ac6d91ce9594e6be816aaca31cec914564f8fae53f4739564dab923922b25cfbd1c5959269628390ac8f092c128930aac8b17847634ead996e39c2808c73711953efe7df9010a7f74fec6555159a2b23ab2b21c06f21cd38367de9216a8c701bca315309a6123912702ce051c1a18bab20c3ff25e958fe3da8fbd21bd52961cf94a4a08f3b74ad790472a69435680190d4a33346641d3563d968a535ab1dc64d292a540aaf7d4372bdd58e61a58c92ac633b64b18561d98822f8cb0e5637898218cab1acc112a6555ce51f88b114aa55cc9949633a35242149a85161a6a2458484291a8a0ef1a9483b56319dba56ba9a6d34d1cb64faab17c6a50de958b635286feac571b4c38286fcac5322dc5f690731c3d41e693a933320f1589e9558e5528f5517664988bd230a311ca2e5625916e2fbc84395b6a8bb5004a2e56039032580ab11c12f116558868f88e44ac3f11d49ed4ecd9d9a22eab0ecbf72b01586e8e38ed4ac3346a4931d3a71ca655128a0c08322813ba625a86369cc3398477451bd8d3246f2a2ed45d24c5585e2018ef107ad3ebe4498faeac2b1ee4aab561389ea029c91256118ce217acafc560faa3646a2b06d08520b5582e23a8de6a67b408494e933cac1349bc7168faa9f5f13cc7d7560798a23732b02d43917f55706ae0947aac07204c7ac55f98af618f4afc50339fe240cab00c4c3246d3bbe120823f20d948a63bf9228a20b22dc786910508da3bba926d1f7249957fe4a78636abfb2fbc45b8be326ea2fdc5ec90872b493b3627a8eccaaaf137caab50a9a02e21b48544ecd8fae437a76fcedf1d9953b620194ecabf712747f0552787fe549c77955f98c6e253c91153d1a7a255e2afbc57b1c9157d6535946d14d157ce2e985d5119557c67679164abdf2fecaf6cc112a6d575eaeb8c30abd70f9403a8170a89711d433b944aabd32f649ba55e7a36651526cdcd9b0422) (ReplayFast.packedGroup 6 0xc648be578d8e8622eab19d15b2c6554367f6950c9bdf29ac2ac8a68abb3324c8c2940127de5762893d1271165446e45891cb223537966f28def0c655306962839b29823d8abc5cf0d24ad46c68d991b09ee7107480b886d1ee60f5ab5fd6bf11795e2669c8d31038e3f64037814b21155e1e45d87bd111a43eabc2c4f311265b929c2c8b9052e4e12809c3ff20254f3e07d8fd9279d5bb661588b923665bb2882c8b70da644126f6c8b108be37b2bc1ccab195a203c1bd8aed15de5b6caa1952d11661774943d28711694f9eb1293e72b493f7e20e8fdeaf033824b04577f88160ffc85b54ad80ea52b29efd3df2efb514445f577b9c8a15ac869577987ca46ae20e832707ad54e6ad295392a0e46aabbbd1a92eeb5b6ca53957ca39b22e417e91ccaee719dc2be8e84aee339449a3576f89da12ecb0f4e818fa63a02aa5c6032a955db645e856d26fe5dae34d8e44aed301f416f4f9991761f5c7cc5767a31e39f476d8ad9024e2b1299ac8b100ea0bf40e39334aecb0c9c20e93c6aec739dcb20c3272c815d86082837306c5515e302867528ad4f1e0a993c6a003506497a4ff980ea3fe296ad2d5200144aea4b895d22555d7e76f84211cc13c862be8f20aebb31343c38c4ea78f0a5c9e3575b83b20ec41898407212d5d665f788b722f645fcab09436aeaf036c01d80d6aeab49948a6555788d24422b1bc8892c6d51c636c94709fd307ec7f488bca3f719dc8fd4d579aae1d0c17182eb11715d4645b82172ea13d3e45d8f4f2aad5d4e171913f0986102c3165751846e42e28fdc4750fae47eaba7c8b515b24274b7d574dad1a56ca889c54d22255d2e28590a6aa4b1dfca9253a39fce4e8aba4c7d726955b863ab96e0a8cb34c469c9464ae8f3d7490652cda59a3b8a8f0d1e1246d5d1680b886f10da22e47ec94651ae605caba1c2a9054e05b28e2cd2f1a5222fc1978ef29f6f351c7235367a6ae0da26c6cd8d1b124d9a8bec21306e25b1a99fcf851176462479f933ea2f745ec8be950717f5543670386f2a2cb3b648b2501f916e22d423a901f0fae543445b88b508ea19dc8fd8e00aa1b543429f4e3b8e361c6471d8fb723894a663df86d3253249d4ab6cf0d2ada4ac283fcd3b1a6a4e1445c570bae1641fab7dcae32b5d36466c896faae83137c52054cd80ea05c4af594cca40319c4900510f91723eac755910ea3c3102ca2883c723c15cfe45896b722354e567369394a23344644584f83916240147c1573d83aa076c464573b9f122902b9cc2fd2a553ebe3698faeae6f052c0e381be9f9b0ed41d88fcd116d5cd645c873b1f554f0e356869727855cce2e69108ae6319dc260905cae5f2ccc5a4572d9a8e4d5ab95c8051016232ab94c66f0cfa232a876c57b21d956de45b8bed20e656da7c0c8bf052e3e02b8ac8bf02be5c52b93c24717b13a0633b8e80ace322ec44993a2ad9348dc45c50cba19622f2a95c86d2a55511e79694472d9147b68f69670aa87529caa157258f72129c28e5695ad2a22eab91c30b11914f1e1ff93c69f1b3e3445f50cb9e5a4e244be90ca9f1722fc1ff8f8aa3ab085c8ea57218e8a552ab8fc8bb11265112b8ec6d925c95c6e24e8fbcae3322ec3df9480ae2f392491984b90c715c5645f84011f1544360fb910cae2722dc5f792ab22fd350619b833902d94576458865b1176224c3ab849b22ba350484f4f2b8f8a3caa7e6cfcd11694c7640d8577263959161ef8f089e9b22ec3698f4c9e373c6cb22571180ea545c9d9570f903642c2b86c67509e6587ab85c96b0ded434e91890d2ae130c3452a5707845e22dc7f39168ae0b0eac1b696c6a8830bfca20550385d2540c78b570381ee34bcacc83e11ac55386a7088b89ffb0ec41938ffc9e130ffc7844eeb9a7234ec45b822f1dd6084c1d88ec29f1b0ffc7c64de98c6a37a4316502188ea4082b68c6372da218ba88bc8b1242619942538951222d5c0622a9682adff22cc22f92c6aa874a44aa19040a9e339b403a94f1214d4fd62ff93f4a23b072c88e56fd842a5bee17482dea99f1f5c36994cea16b42d445f56f9881622247c556f7a9063912b7ac29721555bce45f87492ced42d68e3886f21695a4640d9690ade30c4484b56ef8dee25ac37d5699ad3243ca935c8bf0e8659daa3cc8b7061a0874a3c54d3843e534a95dc31925754b3e45b87d91ec9443e88792cf1cda439297ed2fd24d55a46b4888bcaddb3e5c62850af80ea05b4a5583e5215d5bae4859318add31f1422f881b2c595b9e45f8321083a45c283bce0720ed5b963eb8ecaadc73cd445f5279839a49e2b70c4970962429a86dc21d23694b3676c92cca62f4c5c86d88b2adaf0874b6b55219a6e34c4a2887432a424e1ab3fc8bd29662464b3f56df9b8e3714afa56dd89be1f4c7bc52099c8a11bc9044e7d9cfa2bb48c78edb158e2b144868aeeacaf22e47558304abab4b141d25159a2b222ca763cec711713efe7df88b2a3d73ef48f5560dac1a3eca954c14d25513b2676495d4ad3f3b24b4f5675acea22eaafed5fd116d58feb1f88baaa4f549c45f56bbad7622e271dce3b2cad516e45d8893261939e673c88b6acfb59f445b567facfe22f2906c4dd2419555eaab88baa11b0f94846550baa1622e2897c3b510513e2e45f8f8b225d42d645f90b512f242aab53c7572d4d57feaff8634a17b))))) (q (q (q (ReplayFast.packedGroup 6 0x19ec0ed818b02f2061cb9e81b5225241f492992351faa3f3c72e90e30b9646bc833910aae3f3b34b9b521191763fcc09e92671216484427988932659496ea1491a7268d5d5e18c8409043a0ec478a90db25ea5c147f382370472428493380851176454cbab8f85061252fc45891a71fe63a4492d88b92e3e1ed489d8895031a06fababc3b10632436c10e8237214208e4933915311763f9c20497570156354c458874f29755d5e204831925ea0634204946115b245b410e83b10632436cbd48d571fea08dc11790a1010a08e493391532eae2954b068e3922ea22ec5ec8fe72ec24aac45a8f152e0a425cb648bef1eea102410e88bb010a08dc11c92671fce469c74888b92e3e1ed489d889528613dd64588a3f2652137c3df915f2f8241d48bc97131eea22e461496711f222d449ba88bb1162137c62e80851fce087420493a32a0a225461e923729da32dc09781bf1852335c45995ed2806502ca9f95d8a97f22ec26f87bf297d52ee3df93fea6eb56cca774f75917648dc7ba93fead9322ec04282370472499c7f38f891162469c74888b92e3e1ed489d889528615d5e186803b03b2501406b97571a9e22c47c48f30aa47352ca91571f9176224c2798fe72e3e5b226abc8bb01021024a3088b5043a0c64bd497610762355c9ba88b90f6a52ec45d84f30cea0c641d8952111264e5c83d909f268a1684a8c839b06760cfc74f8d651ad622cca19920302d552ee45f815f027a454a6abcd310812087418c97a92ec2355ca5d94291e2e052c1cd88b3067a0cec6989347234e019c14c90f52296445c0db93d2a97710246ab839b116622ec10e83192f520cfc19d8d3125ea0ec48be94bb0302062403781c702ed4dd645d84f3010234c410e84091e2e5c54a8c95211126427a7efc15f1fbd52ee45884df029652ea6abd6d317b22d44204946115b245b46ab8a552c1a38e48ba8ed718ba22ec65b808127e24a1445a821d06325ea41d890db25ea5c149a28fe7046e08e4850926722a654849ba8409010222eca9093451fce436c7f98063234e22e43da913b112a499c89b81cb031a06fa89bd26724220204a1881db02f248d489b5375916228fc26f8f890f7e4ffc8af97c121be41ec5f790751f0a2254ad9923729da04bca1b94ef117230a466b88b3158a3e4488b909d28063ecc9a88be117b24dd482b8c312a6e5172b69c319076208bcb694d579aae5bac4584d57843a0ec46ab96eb2f7d355e45f815f027a454abdfc14b1176137c0408d31043a0c64bd483b121b645f420497612f7e020445d830d043a355c20483b12de2076418c8f1521b65c147f38237280a1efc89d93ff112a5b5c0df82ef28155efe9a2839b06760cfc4598f89297650a478b97bea97722e488b8fd9297605ca82ac07120a952eea1994baaf83562c97b8edca4b7072c92d973d0616425a7bac74f117e3a0c7ba57bf861a0b9c14c900caf7b3e1487f57bb861242ea8a9c8bf064e10748da9152af735e349ef8f8ca8e704dc45a5535917a0c6486e4ed99db256bca9a947322c95ede8d490412b0d5ed6aee94db2af25ece7d89766af633b6c0938ac4af5f2954994915eaf5b56bc9308eceaf57561c9308ee2a5e70ca410c92f2af530ec4b63559187fe0874ac856c9a7f24cb4b645599852e0ffcacc9778af4f0874186900caf4b56ccbac57a3a1264a92806c8b7214240347215715917e1074b8a56ff8cca5bfabd0d1652b0d49ee35287b50df95e3e3e887510eed441645b87d122095d9e5939586ab37117c3df86f6af37435c48c90d8a08f2cbcb1e51c1a3823912767cecf2b5e54d4a3995f0ac1b5e7c57195352e9e2b1caf8563191662b1484e9630a50f3b74ac58ac7213a4a1c562574da2de5d3280fc4df203d39bebcf8e6eaa6f304ca9b539398264e4aa99cc132a6545ee6089392a87350e48bd5209a8722ff2a1bd43722f53906a1b8bfca9af2d1ca6b5579968e55e273ece7d163d38e673e8b20a2db39f48b6518fa31e2c7aba9d18f16413b868c7916ca62f4c5c7704ee3a62e3b8a76ed31716393b6676c8edca52b3b6494a4ecf9d9e3b72a7ad4f52ea54f0e9e18e44a9e336cca784e3d9c7a38e47208f490da6495aa2bc59928ad5deeaae977aaedb5db4890515d89d6457297ecdbd25f9519ea3392089d933b24b0654139126504ab81c5930cd6195c32a54c187325302790c5911e4147ee26f91fa9aaf1d3c6ab512ba25622d2a23c56f288d519669b9464adc313b4b705749ae9222ea7e6c3b31f995ac6b5888beac8b0a5cb2256f183be5bc2a74d4e9117d5a46b4888bcade736ecb79544183a25102b5cc2992d714aa618d92a8aa431d3ca9050e1a1c222c2a68d4d1117d552e3a5954aa5ab4b544584d279a4e5c0a90fc469243d46f645c92f91cd246f47225341a68204dc45a574da2ea5d329a0c8bb268229547679047240604bc459579389ea1b4c766897b1e99411e0978b51252a463c56290472f265354ad9979b026e566aba6d74d29a94d069a09767240622eabb3d34116a25bac0978137164e2b14bb38edb2f1e5d3ca6a927b2b655e7e7679294af3b22e417e81ff20a95e6e5908b1d20e951860859460af332c9c842972eaf2f036403880c0af2b463cbc9d16d164245d293dcb21166649ea8eac29523a95e4677b80c0af1f2c9c8b6917322ea42145898b1ea2fb) (ReplayFast.packedGroup 6 0x491cbeb4f9d9f3a3da49cc57cd992a5f32bedcbed116e41cc8bf57d997b256dabebd191281a414ca7f97d59cc232bc8c957d3a80250348c894ff2fa3414c6578edf232739c4848525da4ba464abe7d25d19494e669cc9192af9b4e6465257cb988e315a8c3cc45230d45ce6228c569dc33b848b9516da2da45ca8b7d16f22e545d67709174af9345b48ba56f3a2de45d2829ccd720a5459e66b9166a123335c84850d399b2414a71eccd9212153c644988bead335a6445c53cf9a664f3a6dccdb929e1425e1d79096af875f0c45e4e3f9c7e38f26decdb91b7a434a97ecdbb25f93ae676e8eb8aad755ac45a579baf3622f298bcedd262d5b862fc96e0a3ab08b48ea4db79b6e5bca6a9cd5322ad3b7676c8edcaf8f490c72155af843e0d8a737ce6f2b5d5f167c89184a2071ac488157bf97b25efabe1c6a3101e42c2881c8b70fb2440aadbcbe12b6e30c2ab6c7bf2ad95bc66be8f38a12f101484b53979d065912b0bc399258a40b295ecd6b2b7d3d363e08f4caebb406cbae905108ba1c7495e53fba7f6585c74c9396abdf2f6445b8bed20e657ba910d22121614d9e723821526cd40b63da902c9f833f048d457bf97c256daa2eccab195a4a2c1be95bea92b3934ad354a79482458290cc1f920655daebb58e0ca7bf4f7c90c5291a522529ca4a5137958a45928a5c8bb0f9e1ecc87d51bf987a46fc8bd8c44a8c330f48c39183188a3e5c614925aa2f745eca309392abe7406cbae95f2a86b1e24ad09632abe757cca1a515797da22dcb029156adeb02041759386a0fb41f4b7a53e797c62fdc9f35541a0e6550287ad6332c5135ae59e864d1675359669d8d392555373e6df8dc128f537266e38dc928f54d3e6988d332555455e83995ec9cbf397c4029156a92b5254820505797b257a482b93929f0f3e1c9a74dd39ba6373c3795397995632b49fd931b101a4ae2774c63f1dd154868f88e48adb35b64adf55d9a6b2390aa9fc4f3265956264598ac525225622a76c4b31c894e8eaee8fd4ace354e461857ad95c65eb2813d233204d3dd6842963ca04f409c72456c9ab4a4e4a77fc8b90e7e3bfa6a9d6052a6d41169489044a4b72f8492d510bab165772823cb1b208d496e904925a9d2b22dc10e830d1d29419e0de8b50a35f1f0487f51c38da2470a8fad1f51165507e3a4886d283d54d645e8ff52a695f0656c88b52c1a457cbe050e398ba5032a9bd5ed260a54da7eacfb129b546c68d8934ead1322cc40d9453254a5a24724564391620364b215253a10630f4620548f916e08bc123948ea0fb4f7c45d4eff9dfe22e2b8fc3b3257558be4588e8b21ce446c847962eaf4f22dc1d897a6ae6f3f9c7c290ceacbf5e64589968c9c832f8472053f9a7f222ea87ed0fd1d523f9ca5088b6ae1f5c3c45e579385ba24bc171500b9176137c9da556b8b2655aaab2c163268d484640d92de9f5f2f8c82b56ed9de23c228d8d1b12dd9536614c94d89aa30fec1ed91aaa7c33f9c87d56539b02594a8ecd1d9117d55d605781512ae9502e48581bea3871a6c8e1515790063922b0bccab101a32b27c3cc3d1f0d416e1ff905aa7d30ec49a252aba5564fa27b7d63528c254ca8cbc137116a483409788b29f673b64ba78ac6a8af034c85c54dd843a102418694dc9b9722f472191e901ee372a86dd09d2b1357c4ac3560d95b258327e0d5432b0d496eaf6953728c3541c5fb517d98521d8461555fb91721d2cafd4d5788be4be4795cfbd1e5639128a9c10506d55d5ebab821d076222fc0af813d22a55d5e62e88bb2eae0c64204821d2ec2355c95583b122fa4104bd48ff528c22b648b688b52e0a496c4588a3f26523e2494a8bef1a8e2b8c7c2830906160c34ad794bf14aa38e436c86d7196e5b4c9a2915f22ea2f641cd92c5072e0d04ac588b3158a3f0464990752b1245e4b1e971329de58d486d87430e9e25ec3ab8f35117230ac61e923128ae5b047cb8fdf23062d447d9935119ae465a86dc31908120874bb08d572556496c4588f8928c22b648b683b122fa410451f929515c656bc71c91751176137c3df97572f523fd46a38f852da62f64994830d14aa457cac5907522f25c4c5f7830b2e0a0c249a283971f820e6c56295892c7a53bcb1a834119263c54b9e833d067e0cec9628cb7297e317486d8f69193e3dbc9908b511cd65a7c09e8be117ee052cb0b8cd722ae502c9f081b72582390c7268d511f7a5b040b6540ba81606fa92dc8bb2eae087418c97a91aae3fd472983b108124bd473b9461116a3c54b82925b11721ed43a18faf0812518456c830d14aa583471c83b106320874b828f1506120c2c7c288bb24b622e43da8c2918ba5d5cbb08d57255645f482097a922da436c7b48c9f196e5b4c9a28bd907360e5c19e8341254e2b147e08c932be2562c9089565275e335c16593e1189a402c0de84f52f262d44990965ea017087418c97a92eae0ec47c2925b268a0cf4204976122fa436c6ab97051e2a0c2418592a7072e5cf490893af059631349f0956519ae518456c830d14aa5834820839b158a57c4ac5834119263f04b698bd9196e38e445d92ab22da3da464f890b2016224cb9b500b917622e43da8c2918ba44ec84f86d309e62fbc5a8900a9f5f5b4c9a28d472a465a2c1cd92c5072e0cec19f8f890da63ebc76688b3227622544488e6b2e3e)) (q (ReplayFast.packedGroup 6 0x117c73596492d823caac19c41d30664eccc1a9213116622ec45887c52f7243f2c1ac8bb09be22c28aec5f51162196c45d87bf1f76457477d5833aeca22e2c18d7b528194a461d6839326895bfeb7f88b29eab22c424d8f54a63b4c7445950459ed232429dfd3a70e564efabdacf971da549fe326927ea76704bc9d9521b8fa6486a9d9c41d27653e769998f9ca2f72fbc8bf97591aca3724aa195dca7674ecc193813b027a549a82bcbd920ae45ec8d492992bf95dde5898ac5164e3b8c459977726a13e0e4598f830ae63d0a9d9c8b1305622cc9d988bb2eca5dae45c96592e354ece09b88b3116a22c4bef982b290622ec3df92f92e3604f409d93b31c9a5daab8dc8b91fd65c6ca015353917a0c649a953f1947e4b249f88b13147e2b1476c8b1b11665ed48228dc7252141165898a3f158a3b6458d88b311624b2482297b4ad8b11acb62582b826e60aa7bdc8bd073254d2964cb13158a3b6458d88b3262e3b44a6d933316265ed4a6d8f9da4ea4a42b3dc7d30e9e59eaafecbef2af24a4cafe513da27a3922791cc41269e5602adecc3d17b22fbc45b8f871dce387ca2695c0a5432cec59e9081274e194c74955dd96265774bd955578a861734aab582da31e45d2bf0d7e128193e066b08e46b057242c45d97df117a60ac7c0975730593e067c088bcb05b22f4bef96d3162628fc7d98b1b116a60acc16909d1162504c5a88ad925425ebcbda8bd917c22c9c18c812f158a55ccaf49295231e5a34ad9974d287248247b78cb714aa117c1d88c5d1f122fbcade8c331e4631745f09209117a3f9c11c8237297e1f4c9cb8f9c9e47592409e8f231f3a50a49cb4f238cee137c3a784c120363a04b6e8f23259214047bd52a1afbe60ac95088bcb05b04bc45952a1a852410c9a3501b91761efc3a798251f7a4ffa893d04327653e9e84e97b528262d426abc4b71ef160ae45e96e7117a60ac1f081531e120a8414f9346b05722f418c8f692fbe0ec445a982b213a30a445c8c93162628fc7d98b1b252a463cb468ad9116222ec62e87430f72504c5a8974d2b6604bcaa584df158a51348b297b528723e446ab908327fe32dcb698fe717b2592422f8f892afe2f8492d8bef1f4e2fdca3d95a51862327c8934d579cd62c4c51f8fb3163622c4c1588b51176504c5a8909d15b25f7c45e88b9025e2b148b297b523722f645f08f8917de2fdc94a918f2d1a56cc9048cb71852496c22f974d28723e443dc84df289a552c62e8f691926355c5898a3f1f662c6c458982b116a22eca098b51213a2b64bef88bd117204bc56291652f6a46e45ec8be11f122fbc5fb8cb7252a463cb4695b31852496c61e974d28723e443dc84df289a19dc994874318ba0c641d88817104259247f393f9297e224480d92472542310461895e92b4a58cca3d982d14a9355e6ab8fa728f6569464f9810b05f5e848d455bd962628fc4588e1f3042372472b94432b7960b629892b6ad975b2c723582b825e22cac14d1a91f5d609e5f794eeb04b1804bb958219626387c6b2934f25565514c105823abda54dc6b2934f2a8a536abd0cad92f4222d2c0aca3f302a22c2c10d3f1209d5ebe51f97af1161607e5358a6927e2156cae0581d820a4052c0dcf97303622e2bdbcb13250a5544c0d97b6a60758d47b790872605606e6b5944326f95f7ebef88bf083a5f7c45f8153238a3e341509346b0330e64a16581796265e0cac395e324ea4ccca5b4e699cd2453ac0aca5526524b32c09c73d30255eceb1e97b329ad5e864598ac5213a5e82c09c6b125f94f9e9f38c30b02330f48df91872fa55f7ebef88b7116222ec3a186d32c294bde45d874325ee5852c07c29f274b0a849a3501b9162137c80d93a520e14a86a068c93230a3e3c8c692a0a63f3254be7980b20a63b7c98f9090b01b223444888caa5ef552ca7e53a3adee53f4aa44e718d4a206cb2d4e65910e3992beacf6b1d415f7e45c97df2eca22fabefc8b11f1222dac01d40d1d76600cbef91929f531f448e187bf0da63ea4b7b525da4ba5f5283cd0791ce24e8c97b9316aa832fb4aa088b6aa3b22d4a8e88b6b017327c8ca5193992a5f3c8c956f7a75a5bda8c9cc9f2eca465465090531962464a783c5411e0d3e8ea418fa2b013193c9ec4df79bee4f62c03cc311f3b2f846498c3d28c246fc7cb8c41280250347c792a09ce33f5483c52a1992622f464a97cf254239c48488f9d2ebd3e8e7d18e44b00b3e5c8935079964e2cbca6d90792f693ece94a8fb2b007503475d925d2b72414c6579193a3265d7a8a1c8bf0eaa450ac00c8bf11126002a5cc8bf111252e2a8ace4329b25452c00c73f21595ffe92d97d6affb32847308cb123255fee93294d900fa4532bfcd73b1db15fde61495eeafeb5cec8b257d7987a3e5cbeb57f3ae764a52bf8c203265d5efe848975ea7cf4f9cbdf57ef97c251848df97d2afaf460cbeb561f8cee587a965c7d709be4b2aa34c7d328d15fb6336912ca6d34c2c9fe9368afd7169456257e990a621343f387e525ba433abf3ce991c9149869308ed8a6d720041ba936aafcb4b7484f57e3a11e4382984d2dd26115f868289246afbf3da464857d7a8025f5abeed68524ad5f5682997d4a24f461476997d2a4c34984b7d4f1b9882373cac04e6f9d9e498473757d1a32a5f427dfc8b31f7e15c478d9126afaf) (ReplayFast.packedGroup 6 0x4284a3988b109be19dc7408e851cee5a2c16a92f3268d51ce09b88b4a0af22dc7c488bea0373e5cb0354c3855a0aaca6157cfa81a5f4475d8f6919225f3a806ce51201a4dca862c12f21893d7e44985ff232d407620483b1043a351c80e50c59162431445f8f5f203622eca0988b2a03704dc45a5071a0e2491abfed37d248d5f3e64a97cf3016414c64f97fca01b087c8064f5fa18a22fc4588f5f203604bc45890c5117e22ccc15881b1176415c81a947329065784acd8f3b084222c43df845f25f23cd4990907b0a5259f488a80d3019a50cca054f5f9f1222da79dc12f116651cc84e905718ba431445f84211e7630f445d8b5117b228fc94a901b162660b476b918f158a3b64b4695b3286e60ac4588a5521ee4ca47af93f1262e2fbc5f094ef1ede5184b8d8f3b218a22fc80d982b025e22eca39976b16a228fc56288b121ee29549f8905709be22cc210821d29965ffab8dcb2729064c3cac38c9f2e3657f465b91bf1dce600aa65c40901020baca6594bdaa3250eabffca3f252a2c4c8c78ed92d1a56cc5ec88b11ebe2fbca77982d1dae50dc5f08f6f25f2317445f8421305640d464f9757192232dc9878fa3185652dcbff559b8f7e1b4cacd87072979415e86288bf1162415c45d812f11665b0c97c8f3b187a22c480d982b206a2d445ec8a3f252a2c4cc168ed7231e2b1476c968d2b6650dc58d90c5117e31747c48bef29de57a480d812f218a22fc45d95bd1e7660aca6e976aabd32c9ca418b2f193e5c6c72281372a9632dcbd08c2b2af257f47c88be1237e3b9ca309802a0af3e2445b56c3826e22d2adec8b1218a22fcade88bb025e22ccb6192f91e762d4451f929520362c4c8c78ac51db25a34ad98a55116243dc9f88bd917c24824c168ed7286e3dbca309329262e30f4c1590351036431445f9057025e406c45d982b218a22fcaf4976aa0af2c9ca4186771dc6327cb8d8e4520ae3e5cbb7954b248e57f462e8f86ab7b3e2445b4f879dce32dcc01576b916222ccbab976aabd32f6480d812f16a229544588ac5147e43dc9f88be11e764a54589918f1db25a34ad9920911665b0c84e9329026e2b649a8982d1dae50dc7b78c5d218a22fc7c488bb09be60ac3df8cb717de2f645f092092bd246fca308c9f2eae600c6488f872b7a5fbc70f8d31300d5b0e09b88b49e77431445f88b1203660ac09788bb1e765b0ca5d93ff116e410cab38237268d559e45b821d061a22fcb6183b1116640d43df881b08be59f485d900f26aa506409d8e6b201a559c8fc906b1f46543279dc137116952ee9ff88b70762431445f88bb0e9e22c480d982b025e22cc81a87bf1036117c26f94bb0fa608747f38137116a130474094832dba3a24a4f8f3b0a023e0c350872f0de540d640d869b20695b0e3a787bf1166206c22f88b92e3655a4844856d0b221decb61573392fa42b29ffc8bb0da6431445f874f11621efc9ff5089917221b484456ab8a865aacb99530f89be22fc3a1930f2a96586aa74d34f300f373ca96525d843a351abe8d40d1d7656e4be8842124b9406e45888bb203622dc86288bf300e1d3cb8c88b109be22ea80dd01b2eae53a290ec8bf111217c445893c10f7e137c90e84c1025e04dc45988b50cca117c73193b11bda5dcc9ec92f91e8a59ec320881711224b4a80dd0c5117e601c45d88b1278204dc80d88b4b00f601c45b88b1218a3e2445f5807b00e5d5ca745807a18a22fcc0388b71f1222c2c03d0c5117e22ecc03812f116653a496894291f2e3c1c2108cb716a22f645938a3f252a42147708ed72c625d4cbcc95b3286e22c4b7f8c93213a2b1461e8c9f1ed20c6462e95731bf60c3445983b111621efc332845f1eaa129ca9d96c1047204ec9a394d922820ad49cf4dfb98563e448c197d3248e496c9e8958b22ca04dc56c5573996e2d445ec8b27147e4a548428ee11dae58c4ba997992b6650dc45888b3213a5bfc56290f7222e562c61593d11f2204dc56c9572a5a322c43df88b30cca117c7aa85f111724b4425388730d3e1a64a9d934924625dec6fd8e9b204d3c1e78388b7116243147c488be9e0f431445d9807025e53a46efc8bf196e2d4445896ff192622cc5628ddf11621efc459866508be3d5473185f109be487433b92f91e0e3eec9d88f451c8a5dec2a285270a8e205c6fe8e369bbf317445f88b114aa3e2488b8bef1bbd409e81890269bbf30ac45c8bd9164e28fc94a90851dc23b5c4588ed92ea65e64ad9943729de3e446ef981f1d4d601e09b88b4aae72f645f0920916a255cc88b95e9117230acc034ddf917230acaf68ea7993e3da4beb581fa4b6607c76e93d0ac8b102411c90a102124002a74c8b1117a53a409796fea9d322f4458931d11694ece45f8f1120fa4b5a8a0c29922814c7609c8127263960ce10e83b706c13c1e78388b0a18b4314c1988b1276653a4b22863d10a219942b88ea72eca22e2862c12f11655a46a5d88baac8b4eccc1994e9109e22c475f812f11665914c1994e9109a4ecc45d81370db21b5cbbd88b4ac8b60cc20f93b3025e22cc88b88b92c8a4ecc09788b31162117c332983329d22134428883b117a5a4440d85770d4243148138ddf2b3622ea783c4a11e0d53a6c19841f29d222f445893b33066107c45d83271f1a3e2c9ef5835897218fc9ec4f2b87b20fec8d556c19166))) (q (q (ReplayFast.packedGroup 6 0x5f42b59c8bf0be25acab18c8bf10e617c4c0055498db655228dfc12f1165487645888bf20165aba9e5c8bb29fa4f2abe0c8bf111217c4b9957a38b96173cbd14e6f9cde3ecab57d7df12164314b698c91117a08bc1d896af061a0874be088b1243a46fc45d87b9117e1d0c62e8cb71852327c51f9295025e04ec4598ac52c624a34a09975316262d4458d968d2e9a56cc74a88b12f82487445f90c52da622f409788b329064bda74acbef1d2a3bac8078d472eb22b64aa28f9122ca3e9c6a99605291e3a941949419010639e41d8822f043a403c9328ec304de0c346a38eeb08120764bad94f92dae3f640e081c9266260740cb4e79964e5e848d48e7917c64bfc6df98109cf346fc614921d147e4314117812f2c624a54ba9974d2d1a56ccbac8f91187a2fbc45888b32d5e22ec58d88bf158a3a5456c9165061a3e9c6a991872c0a5b4c64888bd18ba32dc73c528d90da22cc45884a70be219942bb928d0c7a49cc7359030ad5f5f0445f88b111761d0cb5797c1223260b421088b111764c3cc15582d947e4a5488c8b13231e4874be088bf11761d0c09796312d1a60b4458932914aa2b1476e88b3213a43dcaee91770f72137ca2690c51e8260ac8df8c29187a552ca41941325ee2d445f7917b2592354c7c8918722b55abe45b86d32c29446645897c1117e431488c88bd2da622dc45d87430da6585288cd7c1243a446445d51bfa37e5abc8625119a23204bc45951bf917646fc45e97c1243a431445888bf0e861ee47a083190732552c33b96d3268a22dc1da83b308ea47ec7359513298946fe45d97c1025e22cc45888bf243a520c8df8a3f252a4fdc589918f243a5f0409796312d1a22c49948a55158a3b74459909d21ee5774c169177117e504c5a892c92872520caa584df0f72513486287431e823e5c61e92f717de5814981918322b6108498751bfa5ee22da8adcbef2c0a317486296d319222d4490e909d196e22c49948a552f8228fcb1f8f851cf2456c09b8ad89cf30ec410e921d193e4314458968b1a8e39e485d954523522f8c97f91bf2fa64c6c22c96aaa7ef4874be0812f116622ec88cc577117e17c4458928d0c7a520c332954b094e1ee426f911927ee11442a3900524d6471cbbd888d1122507c9248e31102a4c8ab57d35920864d1ab8fcd371a66040cb8f57c191725f04862935920864d1abe0d7c1117e5abc45885ff232d5f0645888bf2f823e2445b57c1af8222f4b6990c4af8328fc94a81371f665d4c52a88b126525f0483a917516a256cc8bb8ad92f5e22e47cb8c2b243a30f464f88bf196e3174beb8421222e22c490e812f2dfd445e88b94391f5204bc7c892d511662b148c1931f213a4d44b128ee6afaf22c4beb88bf1f1222dabebcc5d196e28fc94a81371f665d4c52a88b126525f0483a917516a256cc8bb8ad92f5e22e47cb8c2b243a30f464f88bf218a0874b698c912fae22ec75f812f11655f5e88b94391f523e4496a97d723065f3c7738cab195a0dec407928b2f0629544589329147e5f0456c97af222e2c4c45d84df0cee4b2c93192ff0f7e3eec9a891a9158e605497c8b271f46532ca5b562597c6589275fc8bf0be2450c43790c5045e0ec490e88b10cca520c75f88bf25f23cd275fced51d7e476c8e39231268a11448605117962622c49948a55147e41e49f84fa99aa63e245f75625a18a22c47c49624a43b04dc45a50c5a18a054c90e531fa81a3aec98f5811aa5a6042be8c8bf10de471c788531fa63e4114be8521da43a22dc45f8f89116155b6369956ca43b48747d4812f222e22ca90ed21d02a6431298ed1df2ef5487690e814b2189487645d8fa9243a4c7445d88b9262e4f74186942911621efc862815b24ce501496153dd917e3ea445888bb27ba2c9c51f9295210a3b8445c931d1f2e30f462e8c2b17b2327c7b4812f11662b14b7f96312826427464997532cbe32dc5a88ddf22f256cc21094371f22460cbe992d524b64f44ac59165026e2b6298bd3170296431298bd317117e45747d48c5d025e55ca98bc13711694b0e26f92c2a63b22c47d488bd263a04bcb7f515d916222ec26f8fa91126457298ec8b511623ea498e88bca5ab30f47cb9246a58743144898fa91162021c01e80d72586152496a4fa99f5222fc0a990c49f533ea445b8f8911613ea6c1588bb1f524c5c86281550d4a22c4b909057025e22ca82bc7bf2906383298bd3170376431298bd31717de3174c1588bb1f5243140a781512142052c5938a3f252a2c4cc168bd916a23b5c82b8f5f061a22e47cb8c2b187a463c458821d076251e4bd3900d1a8e2b647d9829528520ca458d968d29be503c648910d165e56cc8208e072a8a536ca1b8be124b63e445fb9187248e5004a068cb7268a464c9628ee7207a57f4ad295872b8245947d18ac6a62f3e244584f5f916222ec7af8b5111623e247d48cb718ba04bc862814b164e28fc94a8b13305a2f6476b815311624ca452a905711723e5c61e918f11662b14b1892c9213a43dc76e93172b365a345f08c9f2bba45ecafe92091ede46fc773918330053ea609b88b4ab3728fc4588a5526523b8aa39c57d1f41415e86288b102a6415c45890c5305605440a988bf28e622ec0a790a12b363ea40979566ae6722fcb9990b29f533ea409788b2ab3743140aa8153117e052c45d814f02a2) (ReplayFast.packedGroup 6 0x327c7b4812f2b1d45668ac9272ab1f22dc8398bd915b22c9c8b68ed717da45fcbf98c2b1172317445a88b3158a4274ba797f52ea6597cabb95b329b6563a987d60d15b222d44598ac5213a57c4abb4e79917a22e4a14813715b2421459388bb11262d44448888d116a04bc18c8f6911662b1484e813d02764d1ca6c8e4d00d639e476d96fb2aee57c48938a549cf3536c45c8c9f158a3b6c56c88b511664274b7d97532cbe56cc6498c2b18ba2f648428b2722da3b5ca1b8f971cd222242f888bd117619dc97c98252e6258dc7de8e451cee5a14c1692f51e220b3c70a8e791ed960b645a867717b22b648428b2722da3b5c5628edb11664274b7d97532cbe56cca1b85f1185622e462e8e690c1e58da88cd6eb14a95d7ea06975ea0635034939d401273138b645c87432cb23ef471656bd917613d4b5e52539da6494cbe54e7b917613d473d5811917e21bc9da84f109da42d42fb92deaed30bacbb4581d8cee5dbcb6c5331acbe4dd27ecd4832e915b5e3a196592b5259d2b6cc8bd1036520c97c92deaf8322fc3a797c0ab13295456295f12b125b62734cc3d2cda496c7345529881654a2a7ccfaf2a7156563a19594aeb71b5c96e58299c8260a4bdf57aba8f65efab6cca552b0e5b64bd5558fabde563a73cc7c124ad523e5f688b71fd239f462e8f97187a22fc5ec90732fe63b5c8bf96fb2cda5a34a0095b3273257bc8ac51d9917e21bc2bb92f910363cd48ec92de9f4f4a9422e91089d2b1bc437290fead6722fc44496b2ab1f4a4ca779166ae931b4cba492f91c895fe662e8bed116e22fc5ec90732ff253bc917958f2f7d593e96e964ea6a34b747cc5499a52652628b3d39328025604c189398a18716e486157dfa3525f7abdbcc292f6e22e29ccd4ff2732459abdfcf97187a5b2496a940d1d765604bdf55d797da575aa27cbed2c0a513a6b7d25b1f2250048c890531dbe4244b2b8d6f29fd47662fc91d89f8335946e495751f816016a06958130095d1e4499746aebf3e3c9e04e69a802464496a9053281a39a4baf57bf98823e3c9f884212781459eb2b91672f7d4bfea06957b27e14f06adc919520a64f04730580598823e3c75d93f09f53595c84853f1ab7246548298edf27834244a25d6571d5a41149404e69ac3a4242bbad4db2eea5d9a9f9d3f31cd23912946d40d2c3b53fcb2b56019f0a5802bdbd24722e65edcb0e57c9aa4e5f227f4ce7d2f91473e71c97c8aa4f498471c5591af5a38e2bb3d10b1faa5d9cabc55759aca4d3caa24f29987a3e5ca2790872305406e8d997b52035487692397b521064872aabc4592aad35bea06924722e65edcbef5499ad924562a27c8b720e6460aae6cbed116e561489e500789be19dc80395cd2ba154ce15d8c2aace33ebcb385185a30a52c4a9956cf98824f9e5f693e6aba3150cae857df9f5e59c4620513da0e65b22a26d0732b4960ae8399580a43b30acac053939f2e4612b57d6af2eca4e4c45888b92f1a4874c1588bb09be1ee409788b3289a22c445c84a710e6137c3dc8e29227948769c988b1243a22e4bc690c510da22ec26f87b91e8204dc45a86772fbe04bc45994831036513497b96d3027a39ac09d96cf289e3dfab67d6af064e22cc40d83b110da5e3490e90c511620ffc10e8ffd1de255c47c2942f200e2134b6792f129313dfe33b84df28d2486cb67c8b3254a5b3c724513d91621994947913ca30f503475d919121a6461cbaf5393ad5e0ffc9c9832702a63dfc8e282a1268d405688597b2a8e74fcca395393883a5aba8c3d4ff2cae38f27b3cf671d654a1e58992872591452614f9148a2b34b54a06516b9d9258cc5f1916aa4c34a549308fb2af5b5834bcf97ac9d5b32c47565167995e459ab2bccaf1d59406680c9656a33f467c8ac520997c64822869ccb721a5414e65b9052ac6b58d48c35533aa66461a7c8cf91230d460eb1a9182a0eb54cc8c15185aa664612ac5d58b20e954e6a9c9392a0f354e461955a5ab4a30ca6b8cd71116146b68d69540a50f4a1c83c57e9afd222ea9e7cd3b279d5856b0a88baaf575eac96652879cde4a1a775d74d2fb54876b579765243955fe431888110c14ea627293a89d274204749957ca43b487486288b7043a0c34b5783ff2afe0c9c9dc8eeb076208bcb20948b1d4a00f480a8ec3048635bc7948ef12ae955fe20e96aeaae35224ab8521da43a55fcb57812f116604dc45a88b11176487419388b92fbe590409e95911ade4e8ca935591a43a22ec45c96af02a65ee445887b9025e22cc09b88b5218a564411793471ca2471414f91cf2dee12747f4557f917a5abc1f081531e120a7c1509346a43b1074b575473a8e63912994c41d1f195abe45d88bf2d5e22c409b812f116a504c459528f8be218f494756af91625abc45b8f89117d5b162e696c4ad5f4314b57932911755abeb6988bca747520ca1293a2a65322fc09788b32652520cb5788b1243a509426f957ea65304dc45a521da18a4874b6988bca43b22e4862921d21ef410c9ac9346a43b28fc94a90c5117e487421088bb025e2b1476c975322ea22ccb698c91196e22444468c5d185622e45a896af193e22c452a90f72652130426f928720ea56cc8bb928d2896427474096dd2eb211bc9fd8f9127824fc47d4980518624bfc9a8813715b14a3609b88b4a78322fc44485f12782)) (q (ReplayFast.packedGroup 6 0x5d3ca9391652cbe55dcad994db286e39048c18ef50f6a39d440d85772b524c8c7de8e2f24f53bd6a148e490d4251ec5ec8c5d117630acbdf929317de1b4c78681c728d602ac9a34e79916e2fb4bf9902d22fe5d3c6158e392cbe59b4ad994ef2f7e4a4ca6d95772fea04bc562543da87a42c441e8f7d08aa4b7c33b9593097618343194df98f6a127c3b74e878cee3a1ab68c151268d4ac672486a108422134ac78801116e38bc71286d325621e4c7b25245903615dc0978e6b218d594643f87b50d4a5942aaec8bf2aba5d9445c555dadce04dcbe9842111764b863da881b0d4a39d42bb887f216222fc45a86772b524b8436b86d31f7a48c4aae88b70afa3ff477497c325e24a9422e84691baa491488452e1ab52206c43f85770d4a3f7419687b5117e4b847ca8e4924661294b68857d2eca46f2b68c4b50cee3ba4b688df9052e46f29fbc8b50cee4ad2be9d7d3084222f49fb8e79026e22d4bab88b70cee39ac95a57d3825e22cabf0d185187a560c939934f2fc139e673c812f116539e673c97d327ee3bd4ae388bd063204dc45d86d30f6a3a5c20487d1255e04dc45d86d30f6a3a5c276873b2d521f4443988b524b2371c91486992aba527c44486770afa5c5ac18d83124e54abe45a84750e3a11742e6910929a64ab4290835f1cd64abaae3d3f7117a5d5c45b4ef59dea22f29a8d3511175603e64f97571ed2560c5f692929deb22fc1908ef505420a7c9a357d3afa622ecc0786d31cf222f4ae3895728b65b9aae3d5c7185204dc45a909d301e30f49fb8e79192622f45ec8ad916a25b9cbf9974f025e38e4bca8ac51dae5fd4ac595b3286e5d5c18c95ef1f2210247b48c9f11761b4c61e8c5d0fae5dec4269273281a491c7e9937d0e3a5d82be9c12f11655d86a699760aef74be4ad486d30f6a3c84bbd97d30d325e2aae3c137116a427484288bb301e41cc9fb8c93117a2f6462e8ad91fbe22fc44997f32eae2d44ba78bed1c725e5476b917f193e3da40978ac52fea562cad994ef2b064a4ca6d81c72dd6052c9e78a552b7e3e245208eb8b01f22f49fb9757116d5f4e43984a52dc246f2ba9c7b50dae1a64b0455ddabba3ecabeecd472d014fde09793f6ab0730f4b64963524e6503496a91731852560a9fbc137117639e445a88b327ee25ec44688912fba22f418c8c9f17b204dc56c9085164e45b45628edb116a22cc84e96fb2ea6597c8bc88bb27ee224c5a895b3286e39e4439897b2fa630a421087b518ba30f49f790732fea55dca6d925b1f22603c6269551245a539cae3940d22e63104ac0967125262fb41d8821d1e720da473b840b2b42295433b8f990a5a4172ad0cb271f125684a53580f917a3da46498c5d06321084923940d24e60ffcc0755c7917a3da464f8c9318ba0c64210927307fe603e0a9980f24ed4fbe61e88bd1ed2327c5ec813715b24214593916d158a3b6c45a88b3213a5becba9965f22f22d44ad994370be221cc6148c9318ba22ec45b8bef043a53bcb558f9127de313494294e72b8e57049168ffd24e650348b98c412b024a4ca6d957722ca290426f928f08be199480253ef987a4fbc5ec813715b24214593916d158a3b6c45a88b3213a5becba9965f22f22d44ad99437187a59b445e8319193e5262802d0052e495aae18c88b51166544caf65499992622f47b4927307fe054c93b813d02763bc29fbd6e7117948b61ba90ed24595f4ebe996e711795f4e21097d3117a3da464f8bd9026e2b648428b2722da2b1476d88b511664274b7d97532cbe45e445d889316a256cca1b8c9318ba3e5c9fb8c3d29324fdc61e8f97117a3da464f8e7911760c645ec813715b24214593916d158a3b6c45a88b3213a5becba9965f22f2224c5a895b3286e17c44bd87b51926317410e96ab014e13d452a8f992a264c3c5f794db29de4a4c8c196c922b15aae10e88bd28524fdc61e8f971ed2327c45d831917b204dc56c9085164e45b45628edb116a22cc84e96fb2ea6597c8bc889316a256cca1b85f119263174b5588bd1cf222ec18c88b3043a17c44bd8137116a56a433b8475296617c445a857b256a488c7a59231107a1c2c97e54b3a96648ac774840b290952ce45e83f10da650a43da961724b2412ca598e53027a04ec9a397fb1c8d5aae5f794ef2d564c3c8ad8a54ad57536c949907524e6503496a95132d91526645b8bed20e65fd4a7795772306536ca4c9272afa70c9c9e35513876219dca89947b2c4e48ac205948aaa27488c876840b06ea0da29fbc137116a22cc45d8891111a25ec73c97dd917656a444485f111761ed4c1287d309823ef4a4f97dd27b1456e8219346afbb1a64bee5303948260ba73cc8b9117a22ec73c930311263f7c45f5303917a22e473c9303026e39e48ad93f7116a22dc7c48a411f662b64a89909d025e22caa89c4091172469c45e8f690632327c45b907317da2f645a897c91dae45fca938c2b192631740979347158a474410d9165071a5b1cbb0958b06e256cc92895ef29de544c8b353039fbe22faabdcc3d1f2e55ea9fbc8bd1fbe22e2a89d29322334464b4f515b9cf222f445c9429234e4d1a8bdd429234e4d1a73cc8bd1cf25b9aaeed691148139e62108e79117a0c849e388b89dbb2b6445a88b3158a4274bfa9586ab1f50a409e93969cf304dc84288bb11262d4464988bd1cf2) (q (ReplayFast.packedGroup 6 0x5a147ec8c2b1e6a2fbcb3690a525265eaaa89c3190be222ec8a19483193e3e5c61e8c5d25f23f6472288b717de56a410e92931856544c83a97beaeff2f6409b8ad9210a2c9c8b68ac51db622d4459909d2df638e4b2f917916a256cca1b97df2ad622f464997652efe2b645628edb116a22cc84e96fb261e55dc52a97f5208622dca149346aeff536c18c8f69193e17c47cb8c5d117639047348c2b2b2a1b4c45b8bef043a4a4ca899582afbf5d9445f560b8fae582aab5d56b025e22ca903d2071ff95e0ea009247281a49cc9f897831f1e561cbef543da526560abe9ce81304a4b72a53cb2715b222d456296ff294d60c67d79671272660c2782c8bf02be3c148e282a1268d55aeab597d3287a206c2bb88bb026e22d4bbf889310de564ca1e956b026e5d5c45b8e6b27ed564e6fc95930812469c6e2813d2831564e45b88bb2dd660726e2d069240e4d1c703906aaeff55ac21088bf02be3c1415091c5268d55ae09b943d117655acbe9886f12f622d42bb90a5026e21bc2f888b521da22ec18c87e92efe3712852c57b0cee5b648528de12b2541a61d890689b8b22d4a418dc11b8a43b4978857b25f219dc85284bb1f7a4c7410f8369076a0ec48808f4b0e0622daab5c137116a50f4be98c9f1b82371487692f115b235ac593916d2516206c84e8bd918ba22ec45f956b2c222d4476b812f158a5bfc76d8a412e9e549c8b2965f2aee3dd4a6d94371cea04dc210943d117e55ac45a83272df139d645c8c2923ca21fc3da86a50e76420c92d97351cea478cbe28ed30af618f43ba87730c621824a294ed3a63a1fa464891871da63ff4adb54539cd6514ab7cc57b2e62054cb7c556b826e22d4a1e97d3117e0c9c64f8dc11b8a43b49788ad91ad62c9c8b6928b213a10845ec8c5d187a3ff445b8bed20e655ac5a88ed722fe45c4bb288bea2e322e46148e7114823ecca93965f2b6653bcaf7963522e232448c391731882560494994db025e44dcabb543d917650f409b88b52fa615dc437955d2d0a55b2aaec8bb2fa65574a1e956d2d3e25ec437920b026e22d497c96e1238e3f7cb59569fad3e22eca1e97d310de55b42bb81372d0a22d2b4fc8bb287a25ecbe9886f2ada482c449888d2aba108409b8fdf193e5d5c45b8bed025e41cc5ec8b5115b25fccba791cf1dae45fc71c88bb10de482c7cb8c3d2dbe22d484e8ac52dfe5fd4520958b2b6653bc8c1931911761b4c839920b103622d484e8bd918ba2b6452a87d72d3e4a4cbdf8c2b0f6a1a94252927b1c7e1dbc719878b2e524082ab6d7d32ada370c922556d91765f4caae943d2ada37e49e3886f103615dc72486a11c5640bc858832d107a1f9c9788e311efa115496f84bd2f1e22dc10e97a89bf3479471653c7a78e04bc09b88b52fa6173422e881b0aee39ac86353c7a78e327cab68c91117650f444997d310de2244446897b2aba206c2bb8bd918ba392498d86a11c5642c47188f7d1012200c22f84551482471c6fc8c2b2f9204bc56257c996a204dc56c97c91dae549c7d98f97116a42748b2958b2b6650dc73494f322314f1e2108327278d55b6be9943d10de22ec448888d12f6206c09b88b52ada04bcb3288bb026e22d4ab697d322f65572b32c8b923ca5994ba9950b0f6a1a9491887791dfa374c6ea8fbf1e263dac22e8735221145ee18c881b22f622dc88286d30fa240b478683b5128a3d94a698f2720565b1c72987c1068e0d0c82a8ff4aadb5f4c45d955d103655b445c902d2eae22daab6cf972aba3f7c61e947b117650f44498b512fa6206c09b88b5213a2f6462e8ad9193e5d5c45b8bed2fe640b4097956d2e9e30ac5628a411c72473cbfa8ed72b1645fcad9966d29de5efc9498fd5038e5bac0a593cf14aa56fc75c543daaba1084a1e566188ba5982a1ec8bf02be3c148e282a1268d491609b88b51c924a9422e9244aabb5574a1e88bb026e22d4be9857710de5a14be988bb026e22d418c8f0aa87b04dc45d955d116a5f4ca41886f12f6206cb25943d1cf25f4422e8137116a17c4437857711765b6433b92152c6e182c09792c6ad0b5b84b6c4f0ba90617c4437881b0aee4be433b96e11c8a3ba491591c726e61a6c205821f10020dd49af57d1826e22d42e6845d111217c4448888d12f6206c2bb812f218e1654be88137116a206c4bd886f2906592c09b8f0b11695f46b5997d10fe212fc9ec96851cfe1bca73cd55d11765f4c40d897b10de04dc45a94832c9650f444485f1112222342bb8e490d4239e4be9955d1176206c4bd886f026e22d4a41964b287a15dc77a881b25613bd6b5987e5117625ec2f897d3026e22d4a4192f90cee130496e8e452c6e18348534e79a05e42c47be88031c62115496f84bf27b21ddc3e59248ac9722e48f2950b0f6a1a94b25543d826e22d4a1e97d30b9a117440d8577025e39ac8635385876208747614f0b86321174729842107fe0f7cac788b70da640b47868f0b08da1bdc7038793270a534c9569488a87b22ecbe9955d026e22d4a4185f110de25ec40d85771c921a84a1e88bb2fa6557464f8f97187a51ec5ec813715b24214593916d11262d4476b886f103615dc45a909d18ba4ac473c8137116a22ecbe985771036557443792b11c921a8464f8f97187a51ec5ec8ad9210a2c9c8b6889316a23b5ca41909d025e2b14b7f8edb1482) (ReplayFast.packedGroup 6 0x55de61488b9187a38e4bcc95b3116e421459388bb0e8631743da8e630da65654bfa8f99112255dc29194db22ae3e44a94940d248e4df4699975ca4230e6445d8743116a1ee497b8f41285a54f28f2c577117221cc8f29210ac63327ca945281992622f47b48bed1172561464f97e0a1d752d49a350db91662b1486d506fa0de43aa8fec8b50b9a47f2ad8d60b0f3e56c2791cb272aed45ce61e8c291172491c8b98f2320a13ab67568c9f2501374652097a09f1b22fc20e8f8d02a622fa7c6cf8d238a0a849a3514984664522befc45d2c5955aeab596ff026e22d4bef9203117555ae09788b2adcf39dc95d57df917e1074b7f97df117604dc45a96e7117a4794ab586d71f7a47dc7278dd1065a04f40dd8ef2aad722fcbef88b911765bfcab5841d03765ee2ab5d7df117222ec3da956b22755bfebef88b92ad622ecb7f88bf0e8658c445e91e51e061b5c36c947d2ced3c0eab597df11725bfc45d88bf0e861ed489d5631ac625d5cab588bb2fbe22e43da96ff117e1d0c45b86d322755bfe45d97df2dfe3c0c6fc812f11653c0eb18815f083a0c9c78191c505424d1ab7fd6312dce5bfc45d97df117255ac3699594adff5d5c45b5631ac625f7c45c96ff2ad622fcb6b88bcafc35f846e79582ac635f7c45c96ff2ad622ec45f85f10e8621cc76a832d2c62507420593ef116e41a41ba821d29162fbc64f8bd916a204dc56c9085164e45b476b8c3d0f6a30a462e88b5025e22cc562909d245a43b476d96fb2c4e38e4b2f917f2b6659b4a7796ab248e5034a9495690fda1f9cb2553ef917655acbef96ff117e22e43699594a5c330a492d92931e3730a445c924722e63c6c7e956ffafbe22e445d96ff0e8621cc20e96310f6a55ac09b88b5025e22cc97093ef11761b4c89d53efa7de520c40d95692c954b8609b812f116622ecbef96ff1bf222d445c87430f6a55ac87683751ffa22dc369913aadff04bc5a881372c625f7cb738c9f17b22b648428b2722da3b5c4598ac51db65d3c71c965f2b6650dc45a909d187a22ec45c8c2918ba22f4b7f887f0d4a206c52091652aee536c92d8f9125c2324445e8c3d2516481c8c388b722e641ccaeb8c40a5c322e445e841d25c158c6ab597df117258c409790ff2ad65f7c45c91d9116e3c1445d88b32eae37e287fc12f2ad65f7c45c8f050be2476445b83b1064e107445d87b5026e22d487f8fe71cd6592491d8eff0cee57e287fc8bb2fbe55acaca88b8a47722cc22e85cd247659826fccdf911793c160978f050bde17b4b73956b2fbe22e445d873b0f6a3ef487f88bd10fe1dc4a8551a5abe25d9a782cf052ad65f7c45c91d9116e04dc45a88b3234a5b9c45988b911761cec3da88bd10fe1a942bb881b1fba42c4b9a92072c113c1620e8f04ae6b22e435287b510fe5cd43bc877b1166206c2bb873b23c659448f28fbd1cd637f4b4496610cc2182c90795ff0cf25caabefd7df1f164eec7ef581189ea4ed27efc12f11765f7c7c5874f2ad604dc45a88b31cc64ed480584f51fbe60443698f5308ea4bb43d9925f2fbe55ac45d8f8b026e22d4be088b31fbe4be485a97571179497e92f8e6524923c3caa385f120c5551e33085cb0aae5fb2c08c137116a55acbef8f8b2f8222cc7ef88bb25f242d445e9757116d42d645d93b509da1d3c43785771036471c85a98112a8e51f418c93730d36385c9b54fdf9f1655acbef8137116a5f047ef88bb276a13b445992f90e9e22f443785771036471c96f8fdd0bee5a3cabf88851f4222dc3698f5308ea1ecc375925f1e264b1a7d0c5f70b223e8473b9640af8304bcbe08f691f1617c409b88b52fbe222445d874f2ad642145938c9f16a22b644598ac5213a3b6cb7d93b520166094bf2867724724be42768a411f7a5a3cb3a9165192655dca6d9029305a1074ac7582da15a3e5cc1650298cee22dc23a902922055c56a1497a6af835f7cab588bd11765d94be05661acc222ca7c5c8bf083a0c9c0a98f8aafcb22ec3e997e4a3b322ec3e886d30f6a1cec87f5387832a064c9c357df825e04dc45a88b317b25f7c8ec8bed116e41ccbb2909d2e2a5fccba78ad9158a5fd4b9d958b22ea45e48bf956b193e22ec45b86d31f2e30f462e9595240630ac5a8966d2b6657bc96a940d2a524ca48a18fd8a3b304bc8ec5155a13e4cb47f791b59b323eda8ecc1372fbe5c548d3956b117622d445992f923b25d5c45e83b1043a5c5420488bb02be0a5c1939641235604f47359347236a39dc8198e5122aa0abc96e8f3525ce427aa74cc3d29de3e5c9499075192222f473494e92f7d4766bab88bd0aee4be4437821d0812520cb6c91d91e6a13b4196932d25ea064c91b5715917e0c9cb8a532982aa17c445f82972651549ea069528ae775ceca935529917a324c7b49272a3c301fc8f094de9dd33ba4a94922aa463520c91891eaadaf22ecaca87432b521b64b0d57df825e5f7abbfcc03269e09649ab57df826e22d445d88b32fbe480cbef8bd9026e2b648428b2722da2b1476d88b511664274b7d8e392cbe45e4ab58b512b6650dc64f977f2dfe29048b2957729b63904bb296d72eca04dc56c8ac51db622d4459909d2df638e4b2f8b512b662f648428b272efe5bfc52091652aee536c720916d22f250dcbef956b2a255b5e2f888bb2286520c43785771f2e30f462e96d725f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22dc839966d2bde491cc025577aaee4d12880c8b70da6208c38d9100a4070e541d58390a03722e4615958120353e360978f8d117604dc45a9241240622cabf3d2b92fcd3c3ea368f0e9e473c8ca6d52e1a5c237048b95241a48204bc45995b11c725d8c91f8e392ad656c492091a7243148fe7c685f1052e1074ab5822f05fa22ec09b88b52c823ff4b69923f277a0c9c09e821d07fe35e445e813b072a486474197691d6601ac79581112cd619dc75e8d931dd24e041c15219827a04ec90c9346aec73e34ab592411c7256c409b88b5277a4d1c8d388892ec65cc271cd56b248243dc7c685f1210a04bc459956b2b625b4c45e857710de324464f9087026e2b645628edb116a4274b7d8e3924822d449a08c5d11762954af8958b2b6660749208f652ad56076593930f29b650e440d981d2db22fbc6dd875725f656a4b028c2b2bda3ca433b85f1116615dc74296372fa6182c73590c29e533ca4bdf92d52b0a503478f94a69aaf4fec6ab931aab6356c405592412ad64d649a34f1fa8ba49caad8d5b12eca4902ad8d5b1025e490445d8f8d117a21bc4598577026e22d4ab59359268e3934b6c55b1916e04dc09788b3116a19dc45d87d708ea3e342f895b12ad60e6418c9345076a3d2c2be8f1f026e22d445b84752ad60e64ad88319268a22ec92087d7272e4d648d3813b1c853c7ea7095a91e3e53f44468891255a47fc7358e212546525c89a91ef298a48ccbd1922b096a12948898f589e3f22ec3eb95a91e3e593ca7e8e1b23fd4e5e1cc820505fa00b412b86d30e3e4ab27b2d1a726b24d1ab5cd6b9268d56c67c688bb2b62224444684212ad608cc11a8fe7116e04bc459924116a204dc45a84751cd64d1c726867727ee47bc7b29397234e60949244f65916e04dc45988b51cd619dc9fb8f8d268e22ec4bd956b05fa520c9328e4d0fae11d4b5c91472cde130c26f84f125ba14d48e391f128da3c3a924c6770be222dc3eb88892c6e48ac92490251eca1abc35893092465513e5f688b718ba536cb02944f2a52503492395cd1dba46a27a7cd710a1e3d3aad7d5af23fd56c6ab58f8d026e22d409788b32b6222dc2f888bb2482450c11982352b31450e8a18fd8ab6304dcab58f8d248204bc45e95b1117622dc3eb89251fce22d42f883192f321d3c4448f37215a419479686111d295e6645e812f2ad64904ad88233046a24945a89799234e372a9cbc8bd2ad608cc11a9397234e5e667cb8c3d116e04dc4598c9f210a22f4ab589251fce2fb456c8ac51db622d484e96fb1c723e349a08c5d11762c9cbcc95b32fb64d4c1198235124a388a9a9ca55261e536cb02944f2a52503496a91572b9a30ac3a19615148245849a9904b01f64942ad8c233046a10749cb4e959d2a1bbc7a14e23a086372abafd75f117547963da8f98aaef0ed4895575f8da65652920d241025e22cabe5cc291f22500445c95812106310494597cb26fa5d7a920c137116a22ec7c692412ad655dcb6988b925f259648f25083985257b484188b8a8ab30a445c91b32f9650348c5945527e14906ab595772da622f2841d1852b02560c939908324814aa61968ea4aaef242cabb520b916a19dc3148f4aaaef04dc45d88b5116e3e3445c95a92aee520c73593f7025e482aabbc8b7026e22d433b88bb11723e342f887d708ea55dc3a18873117a4aa473591ef1c4612d4b7595b124aa14d4a0e8e650f6e4522711c1372ad63e3445c88bd116e22ec4399577116a11d43eb85f12b5219dc73592a90732388c8fe85cd285a44cc7f386270c5215f49848f111c363d94b758ddc9c473e3409b88b727ee22e445d88b508ea1d0c4398e490f6a3c34711909aa293220c95c52a9aad655dc9549149274955de7c688b92ad604dcabb9613116a15dc45d95a910e65b4cb6c566b90e656a42bb966b045e22d4a4186772da604bc91f8327258a4c0423792b72f86521c2f88ee91c915f0ebe18ffcacd722d4a4196d32cd5492e2608889249559ae2ca966aac2704dc45a88bb1f1a22e4abb88b72b52520c73593f7025e482a8f5c1c7073250b411a8233268e50c403480cb1d15482ea7e84750aee22e43a1887310364be490591eb2cc2471ca905577aad622f4b69956b117a04dc45a86771f1a421459388b916a24d0445d8ad9116e11d464f812f158a3b6cba78e392f3256ccbed890b2aee029cb098a55261e536c7318e6b23de48445209280aaef04dc56c8f8d16a222e445a8b27210a17c4ab588bd0cee22dc23a8c9f025e2b1476d974f1c725e64ad993412fb6242c45d87d70e8655dc52a930f29b660d409b8f8d2ad6242cabb8e6b267a22f2c1ace6b27ee47bc9088a41306a4a02731c0ab2ad645249a3528197da58146149157116e2c9c84e88b918ba22ec61e92811f224584a948e630da65654b31940d112241c2c1ad7d309822224c1a86b10db6492c6ee92cea67b22d433b88b708ea45241ff93f7063222ec3eb8399117256a42f8874310e64cf43da929b2b2a531478693d510820ed4a1694d31e4208d41af91bd02764d1cab28e771cda3bc483755779f1a4d045a8813715b204bc5628edb2e9e5f6c45a8677116e11d464f88bb0fae22e4ad485f1213a1d0c43995772ad622f48a490eaaaef39ac9fb91ef2aee609426088892c6e60d4a5c980129fa492c31d8641111a22449848e151d8d) (ReplayFast.packedGroup 6 0x3e3c6209581185201d487b87d70cee11d49fd976f2a2214d4a7e84f525ba189425a8f4f0d3a448c7a5931b254a1c048845047afc23244b6990471f1a2c4c96a940d1d764fc4abd944d2a8204bc562504798524f9ca2a90472a813f1e3dc93109e035abc441888711761d0cbb188b5290636dc446883d1ad62cf430c861b0c2e37bc053908124ea3ec4bea81c712ca3d2c4118e371e023f1c8129107116a1e0c9528e6b1d41441e88394f71cd6376aa7bd57d274e5a84351850329ed37be45a961f2b621f5c23a87a123e23d2c6f78534a9e722d45358a692dbe19dc23a94f30aaa208c2e78e5f0e4657dc7a552ff9cda5cfa92ad70716a25abc7c68b1315b239f47d9968d2b665d34a1c8db708425d8c45a9483213a5f5462e9641111230f464f82fd185249546558cad208a4a2c407837b06fa4944931903926fa59b4a009529259a46a4904916b2a0e560478d92fea4ab5abc17e8c292e0e2d447c68b1315b239f47d9968d2b665d34a1c8db708423174b208889187a327c92a812f2f424144755976311761b4cbef5051aafa41448d4966d2412541c923940d1d7649cc9f88c911f1e5b4cb67552994aa11d483057df90361c74bef5061ad5e029c46f88bb0e86071c4b287d70cee4bdca2f92dd262a53f497d84bb1cda5adc873545f814e071c728869d28be032c09e9430a4ab5abc17e8eab1b6e20f4bb188b529065f5445d87431ca64954b579763116a520c45d80a701b64bdcb5781c7272a3a2a92ac7d70cee11d492a976f29fa437c96e91f11c9239ac9fb4db7aec622d4a4188bb2c8225946db92dd20c145ae8b5812f1589418645d87430f6a3aa272fc823102a397ab83c8bb0e86224cbb1964112ca5ac43f387e52b3d5d8e45d8743110e220c4b288bd2ec6224cb8388b50ce2164c23a87d709e647bcb819060ae0f0e6418c83b32e0e4d12bb1c8bb0e8604dcbb18fb314821b4cb0a5763917604dc45a909d2ec622345a896af1f1a2c4c45d8743026e2b6473e88bd2da65a3477595b30732071cb208889187a327c3da86d31d9a04bc56297f52ece442ca948f9700ea0bf48258f65164e513caa28f89251154a6b578b511f1a2c4c56c8e7d2d1a3bacad988b518ba59044448c3d193e221c61491571f2254a4a069527248e2c9caf986290c4639ac750552798522b6456297f520e62c4c73e968d1dd656cc5f68c5d1dba55e48ab8f912f6e549abb1c8bb0da65652823c12f15895f5645d88310da656527cecb132c7a3e74bd9554daa9a495abc0c8bd0d4a5e0285ec8b5217a164cbea501596265e7c8c7960d2d1a2b6445a88b3158a4274af89014ae1b2954bcf918f116a5834b4695b316a25c34315861b164e2cf4823580597da6012842d57b27e13ea6828952d1f513b867709175210a2c4c8c75523843a0ec4a919763261537be41197e6b00b2f648bf9804acc7598c6f794f32e56200cafa5657917a3da46498c9f17b250dcb3694012322414c76f90912cae53fca0692472bde496cbab8f229f273e4c40d946aaaa3455c92d822f17b14b867208c29117230f494996c92c6a4b84ac0940d1882515475d93f11c3e3e3c6268c4f2aa257cc5779434ac83590445b8d690da622eabbcc67b0ce2502a6b4c8412eca22e4aca88baac830ec4b5788bb1f1a590445981cd111208744208847081635a47f397792bd63e14b9b97bd23123cfc27a87b5117201d414b83e527163522af5c40b043a5abc45d8f8d2c8235a4bbc8841106e211caf583272d5e22cc0178fe7039a4e346c794cf09ea4dbc87493a11a8a433445d86d30fae433aa67d6af005e07346c794ceabd722ecb2088b32bd6222441b884508160c9c72396af1f1a073410e83692d024d9c1bd83cb078a44829c6c8b300ea4e549c688b9117a0e6c83b4d8f9fce1f0489d54cf818243946a78d45299e4332bbcd6af11660734a4497791b1d448645e9121272a3b926b4d641217e22cabb1cd4f2ec542fe20e94a0aef30564b57806929120f0c6bd5641ac820a8414f9346ac83102c4228837117659040a995eb108e5de420e8ffd064e49dc45e881b0f6a1a94ab490bea50735dc941577982a65de2b20c1532ef222e285fd381217d57ae45d8889043a210442396af08163e3403795eb2d5e071cb578f8d111208744208847081659046b484f51abe0f2c1e28d631ada34fc7784d5fa65a357a6b4cffd2d5e3e34422840b1ad20a5c1e583c51172358c6938f2d10360d2479e4d27917a349c8d5813d1de146ae0a991aa9ad35abc7c6806f1a7234dc444821d1082211c20595971abe35a47c28153280e5d94730908b27fa352488d8e2d211a378c7ed55eb91660734af583cb07920f146b08d671ab25e4c99f94a0abd701bc10e8d5f1ad24cfc20e94a0a67f3f9cb9b84f5267d398673095971abe57aca1788b89cc30a5c1e288b91ace3564a179792a7fb4ff4a4883c51ad14e4eaf6958127265ed47305561ab0a5582a83cd532a0e57b2ab0d6c92ac254e2982d183260a41d286dcad921b622d284ac4f9212953ee36987b329f5486696a92e09cc35004a06919129fe434c7304fa9a48e4644a06905329fe3ea476f4e61acae38f476fcedf08423982970d293187a4b8291fceab1d5143460eb90d0aec735141344e39ab0a59c4ab09580ab634b74b0f54c5916e22d423a94c49a7b34f40605805a526)) (q (ReplayFast.packedGroup 6 0x1d40e38ff329b23baa866cf8d038e22dc1d8821d1d3a4334ba88fe70472499489d95950f7e472c45c923700ea4e8472393571aba53649b3cd6d289134ee93288b9265e0d14a564fc9865a495445b840b20d23f244448843107a0cb492a840b06e222f43f387e51a764cb496e88ba9a7722dc97a83b11b3234e469d8d35043a3cc485d93671b36033c11c8d5503263ac4a468eae9f93210c41e832d24aa22dc10e96af08160edc7e48ec51f96366408388bd0fce1f9445d97871fce3fbc96e909eaf0f22dc1db821d1176366445b9787272a53cc45c803f29b24bb46c954f3a19a4b749965787ab2a22eab4ed18f2d1a5cbcb4e96faaa5722e417e81ff21e254ac83e4fd7af0222e2ab1ce4525ba558aa48d33525124994a488e46af8f4994be35255a4aa04bc45952d79112102c91b8d5525ad432645c87b52f013bae6a482151b260da27e1c6d30e861ed476654418832510292ac13724a94dee1d996af015602b47f9941926f55b4652a8b132ece536c8af96879ad65a1aae2cd6b24ea55f4786845d0b9a571292ac8b508ea19dc45d87d72d5e3e345898ad91cfa427492a88b900ea31740e396411112327c4b290732fe61b4c7c492f92e9e5b44a709359117a206ca418f351f863bac52088bb0da62b64b578075038e221c4419165158a43247eb8a5509ea457cbc394f29dd73bac87b8f3510360bf436984f509da4b748729297238e477c34d82510e0a5ce437f8797215543de86f90cf0dda20c441e813b21ee38247f9976f26c63a2c72291f128d93bae5a88f8d16265d9cb4695b329c2324445e84750cee1f5c45c80751f2e30ac0e38c3d17da3bacb3691572c0a491cbdf940d2b0a49cc6558cad25160dec40792632352561c593862b2dd6587c29a84f528da3a2ab68cf8914825fccba788b5213a2b6492a8c2b1172317445d96af1f1a2c4cb208c9f110e220c444840b2da25abc7c68b1315b239f4bf9974f2d1a3fa45ec91791f12290445d86d320e622d423a86770fae4274444925511723e5c6158c5d2c8230f464f888711064d2c0de84f5014e2d449ed978714aa5c34315861b29e6457ca1b8b27167a5d9cac3966d30514d2e45a88bb25f2520c79a881b2d5e3e345898ad91cfa5fccba7968d1f121b4c23a87d724aa22e403a88891f2e30ac0e39641187a327c4438883269622d445d92f929063cd4b578f8d16262b6473e97f32e9e5a347f48bd922f23e24369907308ea19dc444925511723e5c6158c5d038e590461e88871106224c446883d16a245acad98b27286e48bcb368fd9167a35ac93a90810c3238ec7c98f4b0d42208c9d397e71f4d3f665a88a412d5e3e3445c8c2b1626327ca6d8e412f7e3ebc8d4812f2f414d2e89d934b25da3f648b487bd0f66472488d91c72512477c34d8b511ed61be47dc87051f2656cc71d8e9324164a8c7758557164e59b4bf697eb2ff15b4645e8c931ed25b44880948f16a2224c2c984f327ea53eca4d4fc391761f5c4498fc32d355b46b578f8d117222f418c8f6919262c4c56c8e7d2d1a2f6464f83b12eae41a4b519429164e0dc491792512da23e340e388b900ea3f445898ad91fd245e47cb8c2b24f252b456297a1067e535c9a29437214239a48218a551d913f460a79516a4ab22ecb5781c7110e220c3a192550f6a1b4c7668137116a3f44738881b0d4a4e54b41927b290658bc38c95950cee11d49a8888d107a448c7b58f931c761c042ab912d0b464a8a7e8d255026e5904444840b117a0c647b48c9317b25fccb578f8d1626463c8ba974f2d1a45e445a909d15b222ec36987b520e61d0c62e8c9f1fa21f5c7cc8f8916a22904ad992af286e5d8cc078b511f1a2c4cbb39165025e2b12c07ce41301e560c5938faf025e60babb1cd6b24ea496292ac13724aa220c44396af11761d0cbb19707116a520c6db888d107a45ac59394f30842427456c8b512faa3e3458992f714823ecc917976729b6457ca9496af1106221c45d87432ec622d4a418db7111a20f46b58b3d0c32186c30b8def014e42047d884212e0e5f540e389650fae11d497b8f4b2d42208cabe8e991c6e173429f872725ba4424847945ea4ab220c44396af11761d0cbb19707116a520c6db888d107a45ac5939255025e58b292ad763116a520c92a92f7148158b6b578f8d2e0e2d4456c9763116a520c4418887117636dc44694f30e8620f48b5962d164e1084bea8b1308ea4bdc8308a411e0260bab16ca5525ee2904bbb516badd618a431586231bde39ac9fb52559106221cb579763117636dc44694f3107a22d4a4197d50e86071c92a916b1b6e20f4bb188b529065c1cbea88bb0e865abc0e3896514aa19dc23a92f7014e58b4b5780a7038e5a84a3b88b508ea19dc45d87d70842259420583191fea47ac7a58e770c4a4d7c95d821f23fe1e84a7e8db92e7d58b6b1687d70f4253f497d84bb25fd58b687b87b50d4a4e54844956910364a5c9e2871d2c5945ae8b58b3d1ad64ccca2186190c36185c6f780a71e0211b4abe93a71a6a5a843518fc71ff545aeb838b512d5e3e345898ad91cfa3eccb4695b324124954ba694391b6e108445a909d18ba59044448c9f22d644f48c290471b6e20f445d888d08425d8c45a94830e863174b5781c72c82222461e8c9f110e32ac65690452516203c1be940120724df4923940d27e2) (ReplayFast.packedGroup 6 0x351c9448271059a3a24ae956ff91763f244449255116e0874b2096af193e102c7f396ff084220fc418889316a249041178239046e49940e3838f2d4641a49bd9255116e22ecb7f840b1112108444996af24820e3c83496a32b9e08bc5ec83b116a220c441f8c5d043a590464f8f69025e5d5c78a8371158a2c9c76d8ee11dae56347598f69038e22dc11c823724ca08bc5ec8b1316a22fbc03a94ad2a2e422c1a490a11fe6449ca6c959719264f349b08a552e264c3c80a90db29de55e4a1e4eb3827622dc1178bd916a22b1476d8b271dc23b5c92081c7047208dc9328b131fce22ec61e90a11fe601a49b081bf21162b647598d832d3a04447b895b31d82078cbac9145061a020c6ae82dd1c8e06c4a738e5324fd45165938b1311662b1476d974f245e2b6461488bb0f6a2f6462e8a55228a436caf88daf1b6255e480c8d6f252e5a0c649558d838e22dc11c823724ca2c4c5f78c3d117230ac7cb80752a2e422c8508ff3224e5364acb93cd26c22954b89966d2b194dee45e93952822432409788b3158a4decb5c917597b23b6c589918f22ea3b5c45d90c9117a317445b821d17de2954767968d2b665d648d294e918563cf435294031e5a4dfc0b6974306f6572c15c84f51a914dee9bd9138a34b3b3c45a8ad9213a4692ae5c8bb0f6a5d0c15995caa823206ca0856ffad5e3e340e396ff25da22f47f388bb24aa22dc2058239046e0c6497a91bf1c8635b4a569595117146fe92a88b708160c6483496af1f1a071c7e4896500d246fca98816d068a22ec89d959523964cba8dfd6af1f1a071c45d8743117246fca568f2d229604dc45a514b91763f244b292f91b7a3cd2b7fc151029e495485088b6a5db495445b8239046e4bb493296fea5db3e34b5756ffadfe102c92a88b7071e4bd2b7fd6af038e5bfc0de8fc911765904a1f88b900ea04dc45a867124aa22dc117823704723f9c4b28e7725da3f2445d9641287e22e48219346a5db4bb42798ed50eaa1d5c8fb914b1f0a4f84a5f91cb23924a24b8e946728de393ca2390a10302451cb3784c308d258ec7a8514b91763f24b208ed50eaa13cc45a89650eae3bec8fb914b111250fc45c907d1cee5abc0e381bd00ea19c492a88b7043a102c91b93b30986064c1748f511c1e580ca758f2d1ae6493478b92f928e211bc4598fad0a7953ae73b807502da05d4a758d770ca219346a487bf0a1a4edab7fc40b1112495445b96af045e5bfcae78237047249940e38fc911765904a1f88b91fce0874976977f061a029c91b80d128155dfe7e488bb2c8250fc45c8c2b026e29544b28ed520fa22247cb8c3d24aa22dc1178bd916a22b64b5796ff16263fa476b8e7d2f5a5a34ad997592cda2fbca77840b2b9e08dc11c9265038e01d445a8c5d11760874b208c9f071e5a8c834977f2bda4b54a068ebb2b1a393ca8b81091e6a2c9c97c922f158e57c4c0b52eda4ca071c45c80751176405c41a94ab1af644ec9768d6d0f7e53647f99698b02f3244a749817273156361178bd916a22b6473e97ad2d1a56cca7790a1234e04bc59390db261e5634bdf55cf871e4bd28f6d5f122be2b1c8f68a40ab47568c6aecd5d2b9d433697688baa2371efc88d4fc98816222492a8fc911765abc7c681c7162622dc19696a324a241a41d88843107a2fbcb2090cd061a0c2c184932d2a7e295462e84f109da137c5a8979f238e29048c788bd1cde0db4b46974d2b665d6496493451fce08e411b9595231234ea866c40b11125abc92a883d10863f2445b832d25ea5a8c83488bb219a3e340e383b1043a59049b395951fce351c9a28e4700de36a469e833f02d63574a8782dc9a7b36a4b578f8d16263f2492a88b70762222410e840b117620f4b20832d108620cc97a96a320d243349b395951fce351caa290bb268a5cb47238d3d1b46052c593916f185201bcb9392c50db2387462e81c724a22fbc61e8c9f12ca22f464887e72c36542c35281bb25ba5c84ad582f716a2427c5208a552a323b5c94a8e6f1aba463cb46922f02d656cca6d90cb2eb253bc9498d531022589cbe552c9917a5b4c5ec96af1f1a2c4cbcf918f24a239bcb4695b329de5d5c593974d1ed2324c61e8c9f072e0e6ca8d88b3158a4b247718ed1252646a4ac19561269e3724bf095532a8630acb2b4da988162224b209255065a20f442188331f9222ecb5788b725ea5a8c83490cd26ce0ec410e95951fce351c9a2972d1c8e34f409e8da91b560ceca1588bd07f2542c8cd95ab026e3aba6d1d6af1f1a3f242059255116e0cb4b518e4700de395412392c520d2368c45d883d2b2a1b6470e87b5038e20cc421821d2c8225949e988bd0fce586ca8586a525ba5c8417b909f2a3235746ad8d5902ea36a46d590cb285620441fc8fed233a0a443798d9d2fc534f67c6806f038e48dc15382a5052a35746ad816b1ab235b49328ff31a794d9e45b92f5043a22e491b8193019e2c9c52a979f1dc204f445b821d117248dcb578f8d038e41a4b5192f507622fbc9b396af1f1a2c4c0678a552f3e463c59388b900ea30ac62e81c72d46494497a83b1043a327c7f3822f046e096c89d92ed17b2499460187bf148239bcb2f922f22f245fc77581071ada545c45a8ad9259a51248af94d71aba53a4723928720ce4a229b3cd472e5a391ca6c8d5d029e4d9a775d6af1172))) (q (q (ReplayFast.packedGroup 6 0x3f2445d91a11126353c3aa875723ee42e427981bd038e43ec8e4971d28e604bc4595601917a3f448e883192f8e5a8cb4050b9a342353c33888bb0eaa1d5c8fb89651d3e102c4449255116e0874a2893432dfe3e143cc83b12172033c27993552c02384477d8fb525ce3c5ca448e5721761e443e796af1f1a01d409e81bd038e506418c8151117a530cb018f1d21ca35c42a782492ccd3ed6b7f92552486495445b83b1117646842798d4f0ce25abc03a8889037a071cb7f9255116e08742058fb5117646846a796af037a224c0e389651a96483409788b29f6b3ed47448d431a8a580482490e6a48722dc01d967cb0675abc7c681c72ca6040cc194d4f826e22d26a5cd4b1a9e46da824c8bb09e6224c3df8fbb1df722ec27988932d5e259428185052d4e3beab00d3632c0214f29bcd26526f2390a9b2d6a326ca41a28d0c137234159e6b3c8277209146868d09243025e2b128d0c12f1165490eb578f8d16262b6473e8b512dfe317445d8fc924aa2fbcb208889187a327c2058edb2e9e5a34ba695b32eb2490c8d088bd192250fc45c8c2b1f2e59b4ab091a51aa65c2420588892c82495462e96ff16a246846488fc91176490c45e943f11723e5c61e96af1f1a2c4c56c8e7d1db65d3cba6968d2b665d64615966d280222d4a41909d116e0ec40e3821d17de327c4b2960529d2354c5ec9247210e54aca0697bf27325614656880f06fa498c92891a928ca2b6445a88bb116e08748b295f11482295426f92f9061a478479a9154a8cb561c59396eb0296295497c96331e6a290480484df28ca4552b84d247195640c2ab0c8b7043a2954186967d019e48da8d0d6af1f1a2c4c56c8e7d1db65d3cba6968d2b665d6445b83b1038e08745f78c9f1ed25d5c18c96d3164e5a8c834934517b248bc1b8833b06820cfca778c9323424a4cab095831f824aacaf897092b45468658988b7234a536c52a9545061a351a921d2552d5e3e345898b5115b239f476d974f2e9a5a34ad99759116e0ec4b7f8c5d1176222410e8bef2c8230f464f88871106102c210888d248605440a58b27245e46848ba8f6923720c6478a9347072e06e45ec906923a2428ca77834118524d3464998231f22560cb1892932daa50328bac8bb2dfe495445b83b1248605448d0840b22ea324445e96af1f1a490c0a58b2702a220c441f925516262d4456c8e7d1db65d3cba6968d2b665d6445a909d2dfe317445d8bef116e590464f888908165edc45b83b1027608741868ec3201e351c6cc90011af25cb472394d92b56542abdbca55234a57c4b0295872f6e34cc69b9443295246a4ab057b7a13a5abc7c68b1302962c9cac3925517de58149628c912dfe22dc21088bb111a20c45a88c5d1f9259044448c3d193e221cbdb8f97260a5004b078d992e4e4a4ca748c2b117a1a949bf8e09101e589c93196c923524b5470f940d2109583e61e8bef116e58147cb93050cee367c9628c91117a0ec45a8821d180642ec7f78e8906160c24b078c2b25e205449ac9346a5e32f643da86a525264dfcac193fb0a6a14dc25a87a11f2a4bc2b07d60529d25efc5ec9585073e583abdbc677258a324445e88bb111a20c441f842124aa22dc1d896af1f1a071cb7f8c5d111208745f79641187a327c44388b91852354c7c894012f6e3e4464888bd16263664b938d6f195a4a2c407937d24c65e0abdbcc0321763fbc74497b706165724a069399195a4feca5b83790a6e4bac03787a109ea137c71693252c5d45d61c49068adab536cc0d9246a34310841c8832922a15586ac295612b065f8460188b918565c9cc185085ab4a4212921d6ff24aa1084b578b51038e490c8d080a72cfa034c0df51a1916a222464f964124aa3174b7f96af1f1a071c21088b708160ca483483b1268a468445e94831cd65974b6a96a31ca222ec4468831107e2c4c56c8e7d1db65d3cba6968d2b665d647e4821d17de221c4b28a550cee4b748d29175210e4d6445c91e32a96477425d8a4125c25c9ca8586a51fde4b649e25175a4aa2fbcb578f8d16262b6473e8edb2e9e5a34ad98a55234a581445a88bd290622ec96e8677192220c441f974d2eb2071c62e8fc92c82327c444896508162f649ca92f9252645d4722879b0976429c96c8f9f25e24c6c9bf91812b05490eb7f9255116e0ec4b578f8d038e102c9a3806924860c648348df12689490e92a93471c9a39ac45a812f106220fc45d8fc9111222f4a4191e3116a22f4a4196af1f1a5bfc92a88b7076204ec9a380691c9a04f40e38ff32ef204bc45d888d10622c4c5a88ad91cfa3b6cba7974d2d1a56ccbac8c5d1f92222410e8bef2c82327c4438883081653648a396b9234e490c52a8b27234a436cb0295cb17b24be4ae98e452eda56149b996632eee46a47128a41200e4e9aae5d25517de581445e948318ba22ec4449641193e53a49498c2b1f7a324445e8831107e5abc7c681c718ba22ec4449255116e0874b208c9f08165b643da8f2d02da572c15c84df252e4a24b4194a9210e560a8d0cb1315b239f476d974f2e9a5a34ad99759116e0ec410e8bef1ed246e41a093d317b2324c9a78d4729de560c186929314aa46926f8c33b067e05b28f1d6af1f1a22d445e96af25f2478ca858e452eda37c471893732d123adc28591a10d6d574e64881c7116e421c17e95832952) (ReplayFast.packedGroup 6 0x36b4854812f11660ec41ff978d22720c9c80996a31ffa39dc20e832707fe054cb509277117a1a9420e832707fe054cb509277117a206c9ea822f043a5abc7528dad2ae25fa47b98d512eca52940e388bb2f1a4dfc7ee837b101a201c1bb856d2846224c4288841301a06fc72e87b12e7a49bc7d5862d27020bdc9745423845e5abc0e388bb2276508c73987c126d260c496e8d85027604f472897232f8e548c72350a9916e42a423a961500d252d48a68e8b0986481429a932b2cba153c2aa8e6b29064fdc72495592b613dae09b88b4a27322ec44687b72275603673588931122603489c8f6b1cb65c8c8944ea5aae20c9c1ff8153083a5a8493b88bd2fd23dcc6a896af27aa529445d978d014e13d405680ab21be39ccb2e90a90f6e1ec444883b1043a08bc752813b2406569c703824326fe3a24b49832707fe054c20e96a124ee22f4b5780ab215208749ea822f076222ec27a8ea5027602b4ad382431d12029c7405693ad26396c33797231bce416c9c08ffcad275a4c4038ffcad430a7c1509346a8eb51d4b50565d825e22ca9ead57111765e343da90df09da04bc09d813d116622ec0a98327083a5d941ff8ef124ee38b2986cf8d2f123fd2ab8d6af1f1a071c45d978d083a25543eb88b72eca55c43da930d27aa20ecb2e8237047239b445e94112f0159761ff9765076222ec0a98327027a04ecb2e8ef124ee4322736c3ff2eca22ec0a98327083a0f8493b812f2dda0a844598e4f026a4de445a8e6d25f25a9c9a4557191761f4c7c287d7116e08bc1d8821d07fe0c9c09e813b1de255c2b3fd40b02763fca6e6cd371a6622f40fd8f7aad9b5b3445a4f5d9eba22fa99ac4f509be4cd28d9d1b31b995d0645988b5213a2b1476d974f15b25d9cba09164a2634a4c89856a1917a5a84b3f9254a4bb22dc1d8925cac6b03042a490e4a8c734c469b8d3928c541660e3834f06a207ec93290591c8545ce96a9172a30722dc8398bed17b230f4a7791832c6a3e5cbfb4deb9bd637da9cdd39b04ad3fe67fc92eea95f054ca5788be9fef3e3445988bd1fee0fc469291f4a38f471c81d4ff1826e22d484e812f11656046c0888baa95f05548d097329e33218c45f559f8e9e22fabf8d7f1117149561cc8f24ac7f4684b1f51c58bfe4684856563f9eae42b2b91c3092e45359e7f994d92f8d5ee640d902ca2632c4c89855db8fa6576aaddc7d308d2130429f521ba43656ea854d6af02a61074bb288b9064e42a445d97b91ace58fc09b88b5116e47144499255290617fc43087e52b3d47160a9841d238a4d1a6b3c153083a4d1c8e2963f1ace04dc053841d1e3219ec45b8e6b256a5d9445c88bb295e054c20e8d67014e4d1c14f88b7026e58fc7358f190cf63544bb292b5027a3fc40eb81df0276529477c920311924e6c8e9829f117221b4bc68137116a22ec7288e071b0e538c3dc95fb2ded538e70394a5083a480c0a98d5126b604dc0e380a71d160ffc98594e3049a0bc4abb8efd227d52be369881b0f6a3faca579088ac7f04bc45951e5a3ca22ea6b3c137116a359c45b88bb0cee5dbcb1f84f1025e22cc9a39483244d58fe6b388b7026e22d4bb288b92f1a58fca41812f116558fe45a867711765dbc3eb963ea65713d4279932a9acf10740a98327027604f477950f3a1e64a246b39338ade3496caf695752bc54226bc69088a82b2b648d288b5213a5604b3892932c662fbc9fb95bea26356047e08e38a9c7538c80b951f226136b633d86751e314cde284850b266d488645e8573244155de73595769f4b15ec32686349f3b442c7ce4dff9bfe3e92799c8b7018e03647994da7abc6354a6c1cd831b4e36b4464583189ea13cca0554f9a9f260c2818cc3d25aa3e5cb369030a67722fc436933b28293c3e45f85ff23421d0c44997329ae735dc6b99448a57f130429a92bf1e1d490e45d8137116a490c19681bb2de2071407c81bb24860cb4b578f8d076201d40ba8d811aee3ce2b78c8b3282622c47c681c7076208747f194491ae65bc2a97d1c70eae5cca921d6af112646842ff96ad00ea3e340e381bb1af559066bb8d7302d53f267c696aea34346840dd8fc911762594b2091a1248622e4a9790172d6222f43a188932d5e3e340e396ff1112495445b821d08165f7418e953f076241a46a38ff500de35740b857ddafba5abc7c681c7027a59048d0896511763f2492188b92d6222f4a97901708164954b7f8893116e4a0c3a1953f23d24de47269371116605b47968dbd1f7a46fabeec137116947a645e96af116e0874037806923d20ec4bee5283ad5e35ec1b980fb00d23f3c8f49282a487490c7e489651176468444996af1f1a51448048075027a071cb7f888924aa22dc10e840b2a7e48dc9b28d331a6e60cc6bd815102963ac4045919b1d5e3a729b2c8bb2342224c92a88b728a22224a9f96af1f1a01d409e81c72dfe0874205936511764684449945109e6427c92a88b72a7e3f24b208965215604f4b5781c72dfe087420583b11a8e42ec78b8d9725ae5364800814f1ada52aa9b2c8bd1fa253641728f170762351a921c13d2dfe222492a88b7043a102c1869043248648dc03f83b128324d947615451a3425144b578f8d00ea04f40de81c72dfe495445b840b1f6a0ec4b0090b91f9222ec8d08d4f0eaa1d5c8fb86d928e604bc45950b9ad5e)) (q (ReplayFast.packedGroup 6 0x3bcc9d157339de65cca805cef3201560967799824afeb3bccbfa4fa39de63e8abf9cef32fe5470e77991c2a97f3bcca5f55fb9de657eaa09cef32825552e779954aa72b3bcc9ca50cb9de6432ab9ccef32e715d167799745117d5e167799784ad2b3bccb4a541b9de6506aa68cef329a15b9677996e49ec33bcc7b088bead4f3bccb534ecb9de63b2ab0dcef32c3559667799658aad33bccab4551f9de6547aa55cef329554eee77993ba9f133bcc7c454839de6520aa22cef328893b567798ed4a84b3bcca12543f9de650fa826cef3209a22fa9bbcef326ed4dce7799372a5bf3bcc96f53b59de64ed2bbecef32ef94d267799348a4733bcc91c56b59de65ad2742cef31d0940fe7798fbb234240fa7f5cef31fd622fab71cef32dc53d4e7798f529eaf3bcc7ab4f5d9de63d72784cef31e11509e77994269d3f3bcc74f4ea39de63a8a8cccef32331567e779959e9b2b3bcc6ca4d9f9de6367a7fecef31ff940ce77990329de33bcc7784f2f9de63cba85fcef3217d4a6e779929a9e333bcc78c54959de65252a0bcef3282d45467799151117d42de77990b6addb3bccb7656819de65a02a8dcef312f622faa78cef329e142b677990ac9d233bcc74888beaf7722dcb3c97bb2a355b6ea7096aea30b46148695091a81a512e75d95b8a43f150cadd4d579aae4fec90f4ef3827a1074193815302763bca8cac2471d8556e6adc919528964242bb3cb13245e578cbb38b3b167a5b6c93e963aa02b2fbc5898ad91fd230f480a90db22ee5d64b368f913036369a90cd74f1db604bc562521d97da22dc5ec9073252648729bad3753045442ea778b1322165d9cc119218af9b5f34c058ead21214e169c288b6a4a7494cbda88b8a2632c4c917977522613f0658996c91f8254e27e4cfc91626459a7e7c0fb1fc63f3a8dad1b5217556265938b132b125ddaa99d5331851596e5ec88b325263ebc5f791a92cb637428d2d1a5116556b65938ad9116a597cb9795ad2df55dde52a91a92d0e5dda8a9c3190812454ab44cb132ece44c2a2bc0d528ad590e847845f2c85370e6e188b32cc25a24a199326aaa730f4aa99246a7e7496cbe250afad92461278dcc3d25aa3c6aa58cf9129625f127fbcff71171414ea06918b23214876b64921ca0774684a97903aa323324c45e8c9f1ed24642869cc2b11723e5cbe2505fa45e578a8b3cac511663b648b29166ae9713fcba5530782965e2498394631e5a417aaf1d5e31fe2561a925d75711794736bbe91cd2d5d4496b2096531e71587609788b2a51b2fb45ec9183243250049465191a3225872946d19125195876b0e9090a2cf48bcbba528da51a42429c9d5ed2726459a879d0f322495026a0487d924955d560558d2d2ea9439687288b0a12342448699052acd322ec3df9668a9233e34a4854d1a9a242bc45f4f259e4a5aba9b4d36911613cce0648f32ada34984b6854738b2651ca986d30d2d5d56ee33b95baa0b33e3482c51c7a342471c45f53799f1a4de2ab1d4fd2ac54e469c893f2b023604445f55959176565445f503ba34240ea7fbcff72d5d43460e390d09fa33e347e8521da43a4b52a03cf8d280d4e7e0a8939e9c7338e49f3545da8ba5ababc4cf8d2f113ffe7c68ffe9dbf032c52a57b19f1a2c4c8c78e7d2f622b627cecb131f395e96b46974d2f495a969aa84732d494c3698696c6ae1f15cc408970ea34b2b148d25091a1223b7a7c6cf8d2d5d424684897651c795e46bc888bea487490c45f51c5a38a22faa97d52f117d3cf679e88beac7f58fc45f51a1a34222fa85ed0bd117d4e4ebb29392aebf5d7c45f524ba49622fa76ecedd117d5d1eba388bea1a75d9486953cba79622fa9d1d3a3117d402e80588beb04b609445f57f5afea22fa7d1cfa3117d5fcebf988bea387470c45f54bfa97e22faafdd5fb117d504ea0988beaa97552c45f5395a72a22fa865d0cb117d5ce6b9c88beaf0b5e1445f5695ad2a22fab72d6e5117d5a9eb5388be9d973b2c45f5659acb222faab4d569117d547ea8f88bea95752ac45f53bba77622fa7c4cf89117d520ea4188bea88b511445f5425a84a22fa9bbd377117d4dce9b988bea5bf4b7c45f53b5a76a22fa9a4d349117d48e691c88be9d0b3a1445f4fbb9f7622fa7a9cf53117d3d5e7ab88be9de75d947794f098eaa22faa13c7e5117d3a7e74f88be9d473a8c45f519990ca22fa6cac757117d367e43488be9ffb212c45f5033907222fa778c601117d42fe30188bea5371d0c45f54958fce22fab76c891117d5a0644688bea2a70ec410e8ff522a55e4645d84f30e864fe2872c1c700d202ac872539da73a5e42792c0d901b63c92a51c8bb0e9e6094a514e539ca65a02a50d2970de95d96bb294a1117143ce6bd90f29ed73e34b574f3d917a206c79e54a1a9423dac45d86d3116d3d2e45a84750cee5dbc7a5857d29f952867b58fe7083a52847b58fe71176054c193841d2dda5d941ff94951c5a4a6c726813d027642fc778903307ae0f747fe8d9f1b2a57548cc9426a94352844595495883a3dacb768fe711764a6c36b86d92cb2093c09e813b292a3912b76d6ed1ed60f840a9841d1e120a7c1f088bb25360e641a69347218a55ac0e395e4addb107445e83e102a604f409d96ec9ed73dac9ea95712d5e071c45d8153064e5e3420e83ff2d4249dc45e97e91d4a) (q (ReplayFast.packedGroup 6 0x2904b6850f3a5f243cac13d6af026e2b6445d929b18563c6c5a88f8d16263fc45938bd924b6609cb5788bb253630ac5ec925b2bde04dc56c88b51f1a22e403a8f1b16a2546c7848b13038e2c9ca78922f2ece536cabc95752bda53bc5f797f51dba2b1c0999127117a520cba4582794aa583491794db2da255d452095ed1f12609aa78d6af026e2b6445a88bb253622e403a81c71fe25bec76d8ac5158e04cc97c91272dc6520c45e516199225f327dbd4011f6d5a1eb5791a92d0e4582797c7630eb642dab62c45d2d895ab61f896ad2d6a22f2921d6af038e01d482181fd26f14e0e45e80fd2705435609788b2a41b4be409788b2ad2f5a5caec4f1b9e36483445e8137116a04bc86a88b29e3722dc78d92431e5e483445e8137116a53c47b5859d0b3e5b8c8d097329ed75abc09b88b51e363cbc90688bd29e206f403a91a12e6636547848f6b17b20bf4989952f28e604bc4594f6bad5e04dca788f6b1f1a2c4c7978ff11b222c9c90688bd23425ccc7848a5515b236548f694f1026e2b647b58f2f1fe23e345898d9114aa5eb4593922f241a22f48d097331b2a3c24bd98c5d28363c3c6158f1b2b225a348e78bef192234d469c8d65298e52a45ec91792e2653bcaf68c9f206147b692891ed2b0e324462e8f0f18563c6c7cb941b187a5eb48e795912d1a48bcbd991772eb259b4a008bef29de5bc496a940d2f9a55ecaf1920d117a506c62e8f1b19223c3c615933324ea52dc64f9030abc7578c9499581269e373ca968c9f20614c4e989971caf675abc52a97ad2b225a34bd9963d257a47b26c8d6af29e23e3479781c71e3622dc90688bd02964684787941b2e665df46c882e9270e41fcb568409065a4bd26c8d6af1e36469c0a58f8d00ea071c45b813d1b225abc90688bd1e5e53c48d097332efa506c2798137116a071c0de90172076102474f86d92e3a4d0c8e490fa9b2305c40c28181200141feb57807502e241fc0c181851b213a7eb5794f11ed604dc45a8f2f038e22dc33a81bd1d3e13cc78d96f5234e391cb2296af116e08741d884c324ba3e148f98f791d1214146a54f6b9e3622dc09b88b51ed6490c82194dd1c965064a64812925f222caa6ed6af241a22f4a0d8f1b026e22d479794f123425ccc7848d95116e0c3410e867120863e340e380752efa53741d88e45238e54bca398e4f0afa405c45990a10c6a53d46a395029f6f5034be654c9916e087418683b12f4e4284a648fb69ed73c6c45b8f2f241a22f4a78830d2342506cb99977d29bd3c6e90688bd1e1e22e28b9d1731b823c6abc8c8bd103622e4a0b87b51c125f7cab48e48af0b22dc1d8821d1fdd48369069785241a53c4bc883191ed60e6c45b83b126893daeb578f6b241a4a6c09b88b529e222cc2c984f3063242747978671038e4804b7293f92d5e5b949068137116a22cc2c984f329e24a6c8e291991b3e405c0de8f2f2e06504c0e3867106325b6c95a9095247e51d284ac7b5212a1b4c765954f0faa1f3440b8e3f217a40b434c857d27214fe645b93f907625b4c186821d24ba4e14b3e934526aa4b143da92b72dce3fb40dd93d31e7239dc89485a91e8e4a92b73d1a11caa5b9c6f456e589e653c490696e52d5e53c4906929b09e622dc9fc8137213a54fc92e8e9d06320ec49a2821d238a405c7b581c7027606ec09e8fcf27a63abc79c8f67008d427690687b509e64a6ca788ea92eae22dab6dcf0f241944761f6911ca77730f4a1c966d2c0a5614bdf51279fa2449a906d20d2d5e317409b88b50cea13cc45c83f100ea30ac56c94f11f1a2c4c0e38fe91cfa4eec61e96db1f2e2f6497c909d0f823d347dd88b717de5d1c7ae8a4124c25d5cb468b2722f24684921922f03764dc40b897a11f4a535cb13943729de59b4af692d520a643ccb99509d83765abca7888b909e601d484e8f6d28761f5c45b82991f1a071c09e9710a41b04bc45950f3a9065b8a84ec8b912565abc45c8075026e22d47c681c707e24eecb6d97f1265e07f484e81bd282643ca84ed6af17b230f409b8ad9116a53c47c68b131fd2071c84e8c5d117201d40aa814b241a2c9c0de91e714824a24b4c8ac5252a3b648b2954524865a747ce905f116e2fb48bc9437230653bc90e90d520a53e066bd8f80adeb087420482eb2dea0204a5e50d59e5e4684a78973329064254b714d4dad5e067c69a80eb1a9a4354a3f54c7ad5e4a6ca63944aac7734e469a88bd04023deaa25d77d253643c298cd6af084253c498c582bb0564824a839252a037387c6158e392b0a494c8d8901b289549f6b649184ad170b5cb454fbb9de63eea8e6cef323995e467799790a0773bcc81d54a39de6528c45f52439de6490a787cef31e1d471677991c4a0633bcc818552f9de654ba79ecef31e79471e77991c6a3db3bcc8f688beb0233bccc0852319de648c445f533b9de64ceab1fcef32c7d468677991a09f533bcc7d450bd9de642f2c02cef330093f0e7798fc3117d5d7e779975eac633bccb1854559de65152a7ccef329f1420e7799082a8133bcca0455499de6552445f56d99de65b6445f52739de649ca6b7cef31add4f0677993c0a7e33bcc9f853999de64e62bf0cef32fc1560e7799582af7f3bccbdf4edd9de63b72ba4cef311765d2445f57479de65d1aacacef32b2938b67798e2d117d4f2e77993caa747) (ReplayFast.packedGroup 6 0x22dc0e38f8d1c0e0adc37991bb1fda5b2a873d6af014e22ec45e812f1166206c69481c700ea446c873908f275e0ca470386f31ec622dc92e93850762467c9f1934507525752c02c8b920864d1aba0cf1b16a22f647c68b13026e2b647f48ed7025e5d04c0257c5ad5e394445b88b9014e22ec0e3807522365d24be28ef126a15f16b578c2b1172029c45d8f1b16a23e3409b8ad916262c9c45b97f32d3a56ccaf78ff12df648bc0e3807522365f148bf925329925f6452094db1f9200bcaa257c5ad5e22e405381c7299246da8bfc8b911765bb4b4088b720e63c6c5a88bd91f1a2c4c09b8ad91fd23b5c5f6917f1f2e30ac59397f32d3a56ccaf797c529de3fc4b7d922f18ba5034b1896af211e22dc8398bed116a2f648d0970b0e3a1c6c71d93bf27b2536c9498c9f09825efaa64cf89116d3c5e78b8d2929923244b5788b91a52490cb578e511172029c45d8f1b16a253c47c68b13026e2b6459395ad038e3bdc03a80c1025e2b1476d969d2b6622cc9e488b5185622f4a4195e12e3222dc69488b924ba4e1419483b11c8e467c9a296bb075236841f795d49e2f22e48219346a5333d5cb9954c9ad5e22e4921c3f124864cbaa6fc8b929be0ca4a6457199166206c78d8b5117b23e345898ad91fd23b5ca1b8ac518ba3e5cba490732e324a6478b977525aa55ecbe28fb6ab5b56b4b578c5d279634bc69c8d351fee52a445c88bb1e362d44a788bd91f1a2c4c09b8ad91fd23b5c45a96ed2d02359472c807518562c9cabe96af11720ba41f8938f052a410c9a3557d992255f4ad9936d286e5fcc36996ef2e9e48bca6d8e412706410c850813d268e53640fb93aea7072fb49498c9f27254db645c9043116e04f409d934729b242840fb93aeab5b04bc459555797b22fb49498c9f272534beb5788b91a5e053cb5c557d9f1a2c4c56c8e7d116a2c9cb46972f1f6655f4950955714813fdeb5788b911763c6c5a894f117b23e34589813715b23fa476b8e7d116a0ba48218f971aca396469a807518565d240e388bd1fee0fc47e897f104064e3c3e082952e2a5fccad6936d2b6650dcbe2831927065bcc96a925329023c5c29195c4ade7317482953cbad5e22ecba493cb2d5e22e405388bb1e362d446b28e591a6a53c45ec8f8d00ea30acba48b13038e4684a57973328165ec477890bf03ba3ef462e96f3281a487cb5781dd15b222d4ba491a12e663bc485f8fbd1e365ec45a88bd91f1a01d45898ff1164e5fccad696fb2b6648bc97196ef158e5fd4bb3925b25aa3a8c8e192dca43f22dc5f78211243e57b4a7795b32d1a583476f911b2275487eb5788b7061a2fbc05388bb1e36071cba494af2816077456c91a12e663bc485f8fbd03be2d447c68b13164e4b5492995dd2b0248bc94994db243e5104b3c80d31e615bceb5780a711763c6cba494af2f62071ca0581dd23425ccc77890bf1f7a5bcc62e918b278253c48eb9749295e49e29e0cc9f27814f2e45e97f12e2a1b4c866536d9f1a2c4c8c78bd915b256b4ad9977526da2b12971d6af03ba3c6c5a892e32e923e345898b2729b6496c96a92530fa24f2cb3891af14824f248d48edf25995bceb5788b911763c6c5a894f117b23e3458996f31dae2b6445a8f971aca396469c8d3500ea30ac7f88b272e265fccad696fb2b6648bca1b93f32ece536cbfa96ef158d5c4e7c68b132de63b5cba48bef2e2659b4be28c3d2bda57749985279ad5e22e47c69279192234e469a94a9193e4e628ebd6af2e9252bc62e88b9014e22ec78d81c72816077456c88b523425ccc77890bf1f7a2d4469a8bd91f1a01d461592e316263fc459388b3158a475cb778f172af646c43e893cb235e29049e48edf209d475eb5788b31172029c45d8f1b038e5d24a57940b03ba2b1476d974f15b24684b9990bf1de22d446b28c2b1f1a2c4c7f88b27116e2fbc62e91d72d5e30ac6b288b9014e22ec78d8b51038e5d24a57940b03ba3964bd88ac51db656b4ad988b315b23e3458996f31dae50dc5f794ef18ba2c9cba7922f1a7234d4a54921f2526327cb8a8c912725475eabd95812d124a4c8b297412cd2290278bcb271f1a2c4c4598ac51db65d3c91794db17b259c476e91a8addf5abc05381c71ad649d4abe95c51e1a1174070911b2ddd5c56b5788b71172410c03a81c71fa25c52bbacb271f1a2c4c7f88edb2df648bc45d8f1b16a257b492d94ef2eea5fd45f75805993e60129f4c31927d153c6b5788b905fa53c401890431e2e475c9a354f1ad5e53c4b5790ef03ba22d40e388b905fa01d405380c1018a031c06480db2f2e3fec83688bb2e923a34a6a8e510466577c09797191166520caf054d5ad5e22e409e92652d7153c6a7088bc9d1b3a348219346a1df5abc45c82fd038e01d405397971ff604f445d8f1b2816499417490eea43f22d478d8b511f1a2c4c59394db1f925d04abe921f14815d2609b8f8d16262b6473e88bb1e362d44ba495b32d1a583452a8ff12df65fcca7888b6ae935d2409788b2ae9322ec09b88b5253622e4acf974925aa3c6c5a88f8d16262b647f494d51f2e30ac61e9827117604dc45a929b239a22f4a41920d2dc5609e5ec94372cda43cc62e9052aeb35abc45d8f1b16a23e345898fe929aa3fc4bac94392aeb3e24aba5749ae9222ec94d9827239a22f409b90f311695d2609788b2aaeb))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4cad687b51e36029cba48f8d038e055477890bf28160c64b2386a5272a206cb74943f21163bbc37f962f0842115494b80df1dee032406292031eae470417e83031b063f149bb5647ad5e46548938fe9014e071c18c88bb1e3658ec77b8f892c8e3a2a792cf89234256b4ba490b7282e405c7f496af0732029c0e383192c8e3c947454f33ab5a3fa489391951e660cb445d8f1b273e591c7c49126ac8f5abc1cc80a7038e58ec77b964726d2437417d830324d243e4a05539fab5a449c7998f892d5e3fa405381c71d1658ec77b4f3391761ed4ba49495284e4d428cac8bb224e56b43da9749117a4654a4a942726a14656b5788bb117a4e54ad686a5224e1b4c3da8fe9014e5d240e3812f1166206cb7486ff1d164a5c77b82fd1cb25e42893d6af1176449c8ca8fe9116e08bcad680a71e664e7cb6988bca73f5abc77890bf1f7a071c9ca8e8b2dd204bc4595127ad5e46547f488b7045e22ecad680a72e92071c8d091271fd25b4c45b5127917a505c9ca9421216e4aa4799825304aa03028cad6af1fd222dc45d8f1b027a56b405381c728160554932890b232a22f4b698fe8a32b22dc11797492342505c85b92a9076208648ca555faabe5aba6dacc9f27e13eceb5781c71f1a0d341a5816c9fd35abc45d8f1b16a22f647c68b13026e2b647f48ed71cfa22d4ad687b518ba04f40539749038e3fc45938fb3084236d4b11812f158a3b6cba7922f2cbe56cca1b912724ca50c4b5c97791cd630a49cf88b717de53bcc1194b120a608741d892532d124594520945709be3f9c86f95050a6230f495b97fca73f5abc09e912724ca3ecc21088bb1e365ae46148f8d0276390c034939f026e56b46da962316a22f645898ad91fd23b5c73e812f158a3b6cba7965f2b6650dc593922f20e63b74bfa97752af22f647208c29296222f47b4831920e622ec3698c931e362d443da8c5d1f1a2c9c64f9053210635bc9298faf187a5f648d482d307624ccc7299762a24f5abc45d8f1b16a22f647c68b13026e2b647f48ed71cfa029cad68db5117a588c0978ac51db65d3cb2f95b3286e2c9c9178c930f6a3174ba481c70646449c7f382371b120e2c45b8bed21ba41cc76e97f529de55e494990af1f82327c8298f6906e2560c92990831dee5204ad291b72c52570cb0c51279b6a22f445d8f1b16a22f647c68b13026e2b647f48ed71cfa56b47d99623025e2b1476d974f2cbe56cca1b8b27245e324c21091271dba55e47208d6aa24f394445d8f1b16a22f647c68b13026e2b647f48ed71cfa56b46da88bd2c4604f40978ac51db65d3cb2f95b3286e2c9c91788b50f6a31747f888b717de0c3489394ef1852608ca58905324ba494caa9968922ca2904aa594a29ad741cc19188bb1e362d4462e8bd9193e3da48e8908325263ebc5f691a9076235ac93a9649205936d66da8137116a19dcad69417117604ec3da97492342520c97c914f2d5e206c9ca86a50f6a3c6c05381c702aa42fca058e0d1f7a032cb17514fa16e5c54a138e4d09da3a1c73b914f26a25abcba495ad282e468485b832d10361a9405381c7116e0c3410e83b1214242ec9a28f39068246d4b2186f324423fb26dac12f11653ecead697491f66586c6da8db32ce93ece45e88bb1e362d445938f8d162656b409b8fb3245e5a54a6d981b17b22b647f48ed71cfa597cad99437027a491c45e88bb1e362d447c68b13026e2b6473e95ad1f66597cad98b27245e2f6409e975f116e2fbc89394ef1852608a923d247117622d43da93b4a48f30f49239825230640fca58582598ba414a9dac8bb2e9244ec9da98252eb55a56b4a92851a622f6445d8f1b16a23e34589813715b239f4ad68fb32cbe56cc72088bd1fd23b5ca1b8b27245e22d43da8c5d027a5d24baf913b116e2fbc36b912718524fccc1190532aa66094bf2569597b222ec78d8b511f1a2c4c09b8ad91cfa56b47d9965f2b66390464988bd1fd23b5ca1b8c5d027a4aacbaf9695116e2fbcab791272526327c841503fa24e30a2b4ac8bb0f6a5d24baf913b116e3f9c186925c9f6722d445d87b52e9246847d98a410cee552cb4a84df2cea14bc6ff903ea24f5abc0e38075224d586ea0b97492c3636ecb1f5715ae924684a0b933b292a42da99bd2a5266d34beba491a10fde1fcc85b55adad5e56b477b88b900ea029cba481c71176446c69784212e2a3bc485f8fbd227546deb57908f09fa46dab8acd2f08425d248d09733117a5c54b5797491a5e108445c80a71176071c03a95ad1dee446c369913a9a5f22e48218d2f052a4d1a697d6af014e22e48218d2f18ba22ec78d8b5129e23e34589813715b2071c03a95ad1dee446c7cb8c2b2e922c9cc028fe7214222dc83997f32d3a56cc90b97c51d523d4c61e9740a42f22e48219346b00b5abc45c90432b5a3bdca789805268e5abc18688b71172029c45d86d3038e01d488d812f116647449d788bd1c0e206c90b93ed0de9601645c98051e2e47446484f1791724744b578e5111723c5c17f90431a5e22ec78d8b5129e23e34589813715b222d4ad68ef718562c9c45e812f11662b14a418edb2d3a56cc87395e12e32537cba586d92d4a4eaaba5d6af116e085c459845f2906206c72881c7117201d4ad68ef7014e22ec88d94f12e9246847ab8e451f4612fc9ec974b1e86382c79693af2d5e) (ReplayFast.packedGroup 6 0x3914b5a94fd2aee1a748918ef31c3222faa04d1a927ce50248959577076a3be40a88069211635dc79c5409ad5e3c6c5a88f8d1fd2510c5938b13025e22cc09b8ac51db65d3c91794db15b239f4b9795b3266e0fc461496d322ae494c95d974d287252c445a8f7b2906242c7358c9f1cae029cba48fd318ba50348c593f11f1e310461e87d12a924e8c23a86772812130496e8df51f365adc75596a72616423cab14f7bad5e3c6c5a88f8d1fd2510c5938b13026e2b6473e972f2b6604bc4598ac51db65d3cba6922f29b650e445a813d121639ac95d8c9f266e405c69b8d33014e5d240e388bd19263dec6e6956f07e20fa41f683992da6381c93294312ef2075c0ef93eb2d7e46a4bd08a410f723d047f0942d0a06407ab5fd6d317da5814ac2930398ba420ab39cf1b16a23e347f49443164e2c4c09b8ac51db65d3c91794db116a34cc69b94a92576327ca0092731f52503461e967327464c0ab39d25320064f9ab8fd6af038e4e5474555ef9dba46a295dc8b9027a46549ac9264a66f3fa499b92bb027a506295dd6af257657bc7f48e572e923e340e391a12e3e22f409b88b52ce65afcb578f8d1fd25c7c45e9749038e5ee4b578b271f1a2c4c7f4944322de3c6cb8f88bd026e2b6473e972f16a256cc8bb88b51a6634dca548c91193e4aec99b95ef027604bc5628edb2e9e48bca6d9439284a392c9d68e4314824d6462e97a1185246a49049507296249cca06925327ce0ec49ca9124a84b5c7c45e8c91193e50941c396af1fd25c7c45e93952249509678d8b511f1a3fa4a218b27162604dc56c8e7d2e5e56cc8b79177025e2b1476d974f245e536ca1c933702763be445a94831a6634dca5492bb2bde4544abb8bed268e5814728935918ba39146149507296250049398fa9281a30f4929942526064f9abdcd4af272a35eab39c7b50d4a1b4c9ca8d7b02aa52bcb7696812ce65ee4b8092572e2a38ec25993d8ace704bc45956bf825e22cab8fd6af1fd203ecb8f8373027622d4b5f967307320d7409e9058ace75abcaf7941725763fa472b97491f1a071c8d087b50da64e546bd967302aa4f6485b9623284e5254bdc970129d95afe5938f8d16263fa4a21916f15b239f4b978f1b16a256cc8bb837301f64aecaf78d371a66395cba491a119265afc93890d52f36436486b8c2917b2381c96296170f6a41cca1b94c11b7e29047e98fc92f42596c9f991a92b0260ac8c691912366581cb148c412c56549461e52bbad5e3fa499b95ef1a6e34cc05388b70762087495d8fe9266e35d409e94189aeb5abc45b83b1272a449295dc8bd24e203ec95d96d306e604ec18c88b31aea0da485090d921ae3c5471487b5080a4e149488e07258a0e5c953935b27ca3674379908f08be4c2a892d6af038e3e348925337ad5e3e340e38151266d400eb57822f043a0ec4b5193451fc60ff4202900321a235fc6ba8f38abdf57bcb2096af1e362d447c68fe928862c9c5899037026e2b6473e972f2b6645bc8bb8ff1038e22e403a812f158a3b6cb7d922f29b650e46489653195630aca7c96af1fd2071c7c688b900ea35ec09e82fd24ca0a54ada54f997b2390462e8edd2352327ca7c5641ad5e3fa40e38f8d117201d46bd8151029e5904b2983b12f4e0ca479c55efad5e3fa40e38f8d117201d46bd81512bde4d649a355efad5e3c6c7c68fe9206e04dc0e388b900ea3244b2995ef2d5e3c6c5a88f8d1fd2510c5938b13206e04dc56c8e7d2e5e56cc8b791772fb630ac5f68bd929de22dc3699073038e22e403a97491922594c6558c5d2bba48bca6d9556abdf2d447c68fe928862c9c5898ad91cfa5cbcad9916f22ee5f6c61595ef195622e462e8c9f206145461d8915106524d12714d6af034e434281bc8b92d5e3fa40e38f8d00ea35ecb2980fb02a24d1c81b838b23a15afeb578f8d1fd2071c03a965301f635ec0a883192d7e4d1a99bc0691af55826a0b86a52c1149bebec9252a23b5abc181911c9fcb5abc7f28ef1217e53f43dc8137116a505cba496b51c8a04bc34e91f1232a39ac4598fe124de4cda7f2c7b9026e22d4a0b974923425ccc85b812f2dda5a044598e6b275a5c5424e91951fca38a47f097a31a5e1fac74755ad9c3e51528cad1952d5d3fa67f4813d2b5a04dc893961d256a1b9c37186e90e2e395445e9417117622d49ce93ad02765e44b5a8e4d2bb257eabc8d6af2e92468485b979102aa46529ced6af2cb222ec45e93952e92071c9ce9791208604ecb4b4e55825e22ca95ac8b704e608bc9c25195a6b25ae29ced749284e4d42b0ed61d08425d247f491270dc61ba489d561d9cd604dc45a8677224e3fa4b0e939d232a1b9c3748137116a04f4ba491a1256a3954786815524ca37949ac8deb22213956b5788bb1e36029c0e3940b03be075c7f4961d273a0c641cc91270dd204dcba4871d0e3e1c5c95a8e491caa58ec0fd93592ad243747bd836f06da00c49cd563bad5e395445d8f1b014e071ca05831902763fa41cc91270dce1ba409e97491c865ae4034956924de58ec80b8ffb2abe0bec125955aa32b449c7f488b704e64e129ced6af014e04ec7f491270dd204dc45a813d2e92071c119822f047e090477c9265116e01a4bbc871d0e2e4e7495a8e492c765ae4ab4512791763c6c89391951e663c94b578f331fd24654b0e88bb224e)) (q (ReplayFast.packedGroup 6 0x2d44bcf918f2cbe56ccbac8c2b26ea434c62e90532d5e3fc495d8b271f1a2c4c52a960d245e2b6445d8f1b16a25b44615937517b2494cb38812f2b1155d6b5788b91f1a2b645938b1325762954b06922f11763c6c5a8979f231e597cad9975918564dd48698bd92e923fc436b957524a64b54b488a412da259c40979588aaeb31748295375ad5e2f6445d8f1b16a23e3458992bb14aa5e7c8c7960d2cbe56cc593922f15b23fc49ba957524b542b6b5792bb117622d497c8bd915b22c9c7c68b1314aa58349178f1b16a25e7c8c7965f2b665d6462e97491fe242b40aa8ef1217e3d5cb3a8fbd1ca222e4615913b219a1efc52096d124b6434ca848ac521b65a1c929940d2c625abc62e940d1d7622ecba4913b0f7e22e48668f8d00ea39440e391a12d6a5344a6681691ac25abc03a8c5d2e92071c9eb9811015655ec9bc91609ac3446c9448d611f025fc487150ad825e4aec45a88bb2e924684b9988bd1ed2327c64990ad17b22b645938f8d16262954b06922f1e362d44bcf918f2cbe56ccbac8c5d158a4694af88e41201630ac8be975f276a2fbc9498fc12fc1402e56c92bb14aa2b14af8974923425ccc5ec88bb1e362d447c68b132f3e463cb06965f2b662c9c9178c5d1fe2510c5208f89201622dc5f790152216414a871cc5d1922438aa84d6af1f1a01d4ba481c72342542445e96b529a204fc07a9654a8875abc5ec92bb14aa3e3458988bb1e362d448d2979f231e5834b2f95b324b6390459390db158a2b64917975918ba5624b438faf24a646148295687ad5e4aec52a8f8d1fe22c9cb6896872ce14dd65f788b71f1a2c4c95d8a552f3e463c593922f2cbe4dd27f4d5892b094aee45d8c5d2d5e4aec5ec8b271f1a2c4c7f4944322de3c6c5a88ed7014e5d3cbd8972f2b6650dc0e3940b03ba077c0eb93371a6e34cc90c8edb0da62fbca77812f2bde55bcb578f8d1fd2510c78d8b5125762f6405381c72e9e502c0ee9749266e405c76d86d90dae3d5c09795ef164e5ec4b9795b30da62fbca77963f116e3f9c90c88b90f6a2c4c8b78ed7286e34dc6998e57295255a4b8a947b1c9a327c8a89639210555be45e8c932ade0fa41f693eb193e420a76dd2bb243222e43da8fe91cae5d2409788b31db6206cb044edbad5e029c0e3974f025e3c6ca0581dd24324aec5ec8b271f1a2c4c7f4944322de2d4476b97b12e5e56cca1b8ff115b22b1476d96fb245e536c72095ef03be075c99b8d371a6622f4649956f07d20fb49f58c9f21055a0eb5792972d054866b578fe91a6634dc99b8f8d07e222f4a5483eb1e36029c0e3974f2816075c0ef83ef27d6324403a92bb17b22c9c589944322de2d4476b97b12e5e56cca1b81dd027604bc09e88b32bde327c40d9219245e536c72093932d7253646159533275e1ed415c86a51fce5282ba7cb271f1a2c4c7f4944322de3c6c5a892bb17b23b5c99b90171a6e34ccba48ff12342055485b813715b239f4b9795b3286e5d3c45b8bed20e653bc62e97f32df648bca6d92932d9250841f888bd192252a4a139495193e4e4c9468c2b25ba5272a10cfe91a6634dc99b9749202e46840aa92bb17b22c9c7c68b13288645bc78d8b511dae04dc56c8e7d2e5e56cca1b974f116e41cc5f694ef18ba3fc4bf996fb245e536c94996c924fa1b4ca108e57117230a43da97d924a650348c58db52bce58a48d495871dba5fd4563954d1c0e1a949599534a1c7327c871574f9e362d447c68fe928862c9c58991a12e924cdc80b8155215a04dc56c8e7d2e5e56cc85b832d02a2053c95d8bd9214204bc4598ac51db65d3c91794db1c8245440dc93472732496c62e95ef266e58e4ba49017234242dc19693991fd20864a458da51b56327c95d8bd9164e3e34589944322de3c6c5a88ed7215a04dc56c8e7d2e5e56cca1b88b52d025bb469b8d33230a0c3484b94a924e6503492991732b0257049a684b9301158e6b1c8c90a73330a46159533054e4b02af7cb271f1a2c4c4598ac51db65d3c91794db25263ebcaf78beea1c75034a549272a31b494c8c690e327314aeeb578f1b257622dc117813d1fd2029c0e383b12772502c0a8926528320864761826d20054ee695d80d501a64ee295dd337202e3c6c5a88f8d1fd2510c6998e572e922c4c5938c9f257604dc097813d15b222cc5628e7d1db65cbcba795b3245e5d34a6d94391ef65e848d4920928120c64a0c8c9102a246546148dcf2a0e52c462e94011f5230f477e950aa8133c6c5a88fe928865e848d4813d281246549ac9264a8135abc614940919223fa46998f7b1e362d447c69443164e2c4c09b8ad91cfa5cbcad9812f11662b1476d974f2e9a48bca6d9439116a4aec64f80a72412541ca588dcf18ba5004b398fa901be30f49d1971eaf4304dc45a812f11663deca4192bb1f1a2c4c8d08b272f4229049d6954b1fca055499d4dcf9e362d447c68fe928862c9c589813715b239f4b9795b3025e22cc5628edb2e9e48bca6d8d331a6e3deca54974d287239ac95d8c9f1b9e44ac98187090f6a5f7a981d20917da56149815409ad5e3dec78d8b511f1a3fa4a218b27162604dc09788b3158a3b6cba7922f29b604ec7359337038e0fc41a183992da630a4a048399266e3e341f88137116a04bc4598f7b29064aec7f48e572e922c4c59397a114821ee49d6954b1e82) (ReplayFast.packedGroup 6 0x4bc56290db2be246a47e09185117a22ec78d8b5118ba4aec52a8f8d1fe22c9c82983190762494c8b98fe320f254145209820a0e722dc8399813193e5b247b497e0a6eb4dd4ae888bb21a61ed495d88b50cee468423a87d70da63e240978e6b1be629049fb944324b247946145375916e2fbc9ba95d1192622f48698bd915b22c9c7c68b1325762954b06922f11763c6c5a8979f231e597cad99759116a19dc62e94ef193e3da418c812f158a4694af892931f824614bf090531d0a494c73b913125ea30a416c94292d5e071c03a8fd11fe6451c9a35375aba2434c5ec8ad9164e3e3458992bb14aa583491788bb1e362d44bcf918f2cbe56ccbac8c5d1fe2053c0a893752d5e574464988bd1176434c3da92bb116a2f6456c8b271f1a2c4c52a960d245e3c6c5a8979f231e597cad997590cee31747f891a12da250a46dd56d1916e2fb43eb86d31f1253bc5208c9f1ed211d483996d12526560c6f9923923ca49629bacc2926ea52c493790a11b7604bc56290db234a57c4b4488bb1e362d447c68b1325762954bcf918f2c1a597cad98bd91c82574464988bd21a642b42108ad9164e48bcbac8d6aad132fbcb44925320a549beb5790d315b22c9c7c68b1325762954b06922f11763c6c5a8979f231e597cad9975926ea52c4ae88c5d1fe222dc7c48a4120a65b4493751e591761b4cba492bb23ca1ed433b91a11b82117478696c50df6147c34c8f2f1bfe56c26ddc151268d5746b5788bb21a61ed485696812dda108495d88b525f22f6456c8b271f1a2c4c52a960d245e3c6c5a8979f231e597cad997590cee3174ba491a1282e520cae88e411b763d5c96e8e4526a242dc72684bb2a963a1c8ee88b717de327c1968e03148239dca3d83b12526087493e96c906ca5f340a790a1025e4d14ac4834124e55f36b579749257622d4a4188bb21a61ed46dd9351116e4be47ab9417234242dc1968e4507623c6c5a88f8d16262954bcf918f2c1a597cad98bd92ba239045f792930cee12ec70192dd23ba51ecb648ad9164e48bcbac927d2a96290464f8e4d272a42b4b4096ed084231749a38237025e4d14ac48fb324e7387c64890792802494ca2a940d24e65f349fd931b2b7655ea6ddd6af116a520c45d8f8d272a206c86994170f6a4be433b9749038e46846dd86d7284e40d49b9971524f605547108fd7117642b4b40937321a6206c36b927b1c425bb495092bb116a4be46dd9715206a2904a138e511e362d447c68b1314aa5e7c8c7960d2cbe56cc5ec95d11c821a94a0b8ad9164e48bcbac867718ba3824afa92cd22be46a47d78fc1230a327c84888bb1e362d445ec92bb14aa3e345898ff1164e38148275091a0f2494c84896af11764dcc40d86d724f6388495d95f50f6a3e547e996812dda4a840aa903514823e349ca8bd91e362d4462e8a552e922c4c0e38ff1164e3e3cabd95491cf622dc5f7812f2d062b1415c91631af6589a7ebcfd726925824ab4908b1d6a15ec32684af1cd618bc8d193f709823ada869d2bb117622d497c8bd915b22c9c7c68b1314aa58349178f1b16a25e7c8c7965f2b665d6462e8ff118564dd486996912ba25a9c7ab9035148248f493a96df259a46a4b389253281a3aec64f95b92362413c702c12f158948f695d88b50cee42b445c969110365a9c7fe903311764be47ab8e510d363824a418f1b16a23e345898a552f3e463cb06965f2b662f64ae88e4115b22c9c917975918564dd4869923c9c135abc03a81c7234215cc70488011fa23814261813d268e5364baa56a7ad5e22ec78d8b511f1a2c4c95d8a552f3e463cb06965f2b662f64b4895d11c8222d4a418ad9164e48bcbac8c2b26ea434c45c8075215a5a04b7692f90cee5d248d096a71ca2509c85b90171e323e94a038151268d3c6695d8f19096a22ecb4888b517b24be485696ed2d0222e4615937515b22c9c7c68b1314aa58349178f1b16a25e7c8c7965f2b665d6486994832ba23904b538677247b327c91e4f19ad5e5a44ba491a1116a2f6495d88bb25f242b4b769681117230ac9ba8ad9164e3e345898a552c1a48bc78d8b512f3e463cb2f95b32eb2434ca4195d11c825a9ca1390b71e32405c34d86d71ca23e8c520881b00ea19dc62e81c70c66380c64f923d24ea5b7c3288647259a501c8d4814f1fe651ac7a4901117de300c80d523d8d36509c45d86d710362f6462e974928f648f434d942711761b5c6dd92bb27863924a3487971bb148f6bdf929317de48f4a9056a7a57619dc62e88bb23424b747228e4d09765a9cbb78e031bca22dc5f78c9f28f64a4cac097bf24a61f4ca068d5724e63244a1493469f475abca4192bb11764be45ec867718ba5d248d090351f123e8c7228bef09763ddc9498e030a06327ca3d96dd2f7d5746b5788b52906206c85692bb11764be45938f8d16262954b06922f0cee2b6478d8b512e923fc4a6d96d1148240d422f87bf09be3d5c72284bb1eee574428193a71ef21e6c7135691a57622ec7c68b1314aa3c6c5a89691025e4692b48d2bb2d2229047c48bef1176137c45a92f92aea3d5c615937511722f6433b92932cea494c96a95810fa648e46e4921aaceb4aec45d8f8d15b22c9c5898a552c1a48bc78d8b512f3e463cb2f95b32eb230ac9ba90d318ba414ab48d2bb11763e3456c8b2716262954b06922f1e36))) (q (q (ReplayFast.packedGroup 6 0x5abc9d388b71cd64aec45d904d025e22cc9fb8a551f1a2c4c78d8b51234a22d433b976f0fae11d45f68ad9164e5834917979f231e597cad9975918ba5d246a996af1f1a01a49d388b71cd64aec45d90ad025e22cc9fb88b50cee5dbc3eb84752e92071c17e966f228e13c426f84c31d164a2429a946d1cb23e041f896211179354e45c8c292c2a354ca588a412b125614c159053282e57243da92f924625f7cb5a8f611c915816b578ef9192222f4a7e93a717da22ec78d8b511f1a2c4c95d8a552f3e463cb06965f2b66413445b8e6b025e4694b0288b327ee327c3eb88b508ea5a04b768ad9164e48bcbac867718ba5d246f39363244a437ca3d850727f629047f495829df35abca7e93a7116e39ac95d88b508ea19dc45d904d215a108477c812f116647bc3eb96812dda5d248d0839929c250b4a8e92a31c0254f488f879725ba424c6f9929d1c2640cc3b754fd917641348568421274e22dc95d8ef9025e22cc45a86772ede53f47a59483303222f277cc12f11665abc85688bb02763be403482331fe608d493289251fce4e9c45b92bb1cd622d433b976f0fae11d4ba481c727ee439427884df1d16573417e8d67228e3bb494484c3047a14d4a9a962128d95736b5793a717da22ec78d8b511f1a2c4c95d8a552f3e463cb06965f2b6641348568233027604bc8d2960515b22c9c917975921ca137c52095892b9a56148c28ff31df201a40e38e8b09e222dc73593f71fce22d433b976f0fae11d462e9749117230a4c15905329065ad4a0b97151c8a47c4ae496cd28da187429a5621a9065ad4b1050e5ad5e4e9c45b92bb117642b409d8ef91fce1f5c45a84752e924d8c98a90df0a0e090487253a7a09a108485693a7237222f29d3c8bb116a4e9c72896691eae04bc97c88b2acd35abc9d38ad9257629540978ac51f1a2c4c45d8f1b16a2469445996691172505c614904d215a08bc8438421164e5834917979f231e597cad99759116a19dc62e97491fe2468485b8c9f065a4aa4b6983b10432480c1cf8c911ffa552cbb78e8714822fbc73b95892c0a354cac28e3925e652c48419455080a5174bdd91ac9ffb468445a948311764be499d53a7ad5e22ecb34813b1fe604bc45a88b3290622e48d093471c9a4e9cb57904d038e04bc45988bb116a39acb3488b9282e42b4ba48ffd2da6436c351937f1c623894a80910f253e423c9728f56a74f4be499d50db9176413485696d31922327c7fe88b5025e22cca4192bb14aa3e345898f1b16a2469459390db2cd222e4a0b90872d025bb456c960d245e5e7c8c7965f2b665d6433b8c5d2e924e9c23485cd23fa44cc30a861d167a53948d4930924121a749bf91231c6a1c2c8978bef1056561481190831d6e4fec3e98534a74f22e4a0b904d257622d433b88bb1e362d44ba493a723524c6c23a87d727ee593298dc8b915b22c9c7c68b1325762954b06922f11763c6c5a8979f231e597cad9975924123174ba48bef2b0a420c98d87b52ad159a6b579669215a3e34a708c911f2e22ec826822f1f7a3bc481990bf02aa30ac17e9087257622d433b8f1b16a229545898b27025e04ec9ac88b321b646947f996d9027a4d1c2b994d91ace451c8788c9f24c646a4a8387d32d164afaa83d6af11763c6c5a88f8d16264aec52a979f231e5834b2f95b32412541c85682fd00ea2b64593922f2eb25d3445a8c5d038e40c49dd94b729522fbc8fd92889de35abc82690331ffa42fc77888bb215a22d435094e1025e22cc97c937f1c8a38949b94fbdad5e42b417e8075117622d4ba481c723425b4c097813b1166206c7de8e51284e4dcc34d8ff3216e4a5c80b8e6b027a4994a5594071e5a432c86396611c4a49fc95284b527b13ef645a88bb215a04bc459948325f239149ac8e4d268d59a645d90ad116a04bc45992f92cd25abc45d87b5025e22cc95d88b525f20ec440d94830d4a505c85682fd1f1a01d4826822f0cee071c0aa90bf1ffa3d5c7de8e5126e6382410f96d302763cf49bf8ff31e5a389494b813d268e05b4ba186ff2eaa09cc38284c31fde3a247ad853528da4b6ab34d7151c9a4d649a3504da09a22dcb5796692e924684baf9733217e3bc4a5790ad1176071c7c6937509ea13c496e961b238e394445c90172a3e0bf46bd5375ad5e42b4117974923425d7cb9990bf1de24dd486988b9213e0ec4bc28245048e5ce49a2832d1da94136b57974923425d7cb9990bf1de252bc85688bb038e3e343eb94fd209a44ec79f84f509e24b743e0961b238e394445c90172a3e35ee6bd979d2921434e869975eacd35d248d0975f2e6642fc77888bb09be59a29bac8bb2e921f5c826575f917a5abc85694e1215a5d7cb6988b6a15b42b409788b2a1a722ecaca86d92c3542b645a88bb25f242b486987b526ea3bc485f8f571ffa3ef434c945924ae38845f7870517d9388645d8f1b16a23e3458992bb14aa5e7c8c7960d2cbe56cc5ec8b27245e42b4b4090d30f6a4dd477890bf1f7a22d497c8f570d32495c7fe94591c425bb495094db1c82574464988bd15b25d6462e929320e65abc45d8f1b16a22c9c7c68b1325762954b06922f215a5a0486987b526ea3bc485f8fbd116a4be47ab869924ae3ff4a2c8e212dda4a84a6d8bd925265e7c8c7965f2b663904ae888bd02aa071cba490332622422c10f8ad92eb2) (ReplayFast.packedGroup 6 0x381c9a7927d2f7e4aecb578d33025e22cc8c296eb234e4d1c9d79483116e085c19483b12d8e10249368d73052a4b04703934f24a239ac64f88bd10363e340e38137116a4be47288c5d1f2e4e545ec96812dda052c7f88c2b2732505cb2c946302da4b7472293892bb6203440392b927013fc695d948317de3c6c7c696eb2632295409b8b1316a246949498ad9158a324445e8e7d2f5a5a34ad994ef2f4a22dc45a84211fe24fcca9b9401272656046569253101e50349f891b12c66387abdfd7bf18564e64158817102fe5452b19d6331efe29029a7d6af257622f4a4188b70296071c9a796272e8a5c3aaedd2bb2dd64c6409b95db1169461695d8d331e362d447c68b132dd604dc56c8e7d26322954bd6968d2b66520c5f78bd929de5e9445b8c29025e22cc56291a5252654dc8c28c5d25765abca4188b7117a5bac78d8e2d1c9a4d1c10b88b9282e1ed435295fb148230a45ec8bef1f1a4c6452a813715b210845898ff116a2327c1d8840906525b1c73594892e1e589cadf94152c6656b2a05d6af2576520c45b88bd2dd63c6c4598e2d1c9a4d1c10b881b2a3622e43da95690d4a505c7c69395038e04dc45a814b281639ac1d8840906525b1c936817902ea370ca494d339a66520c9f488b69a67520c45b8d33290622dca1492bb290622dcb7583b11a82324c7b48bd917de3c6c7c6931914aa04dc5898b51073646949498ad91cfa5eb4b4695b329de5e94614953729625e24ac08c9f231934cea1488b8af135abc95d9483116e5e2469992aa9a833504b575483ad5e4aec78d8f8d038e052ca4192f32cfe4d1c034817d21154bce97988b91f864aeca4197572d5e4aec62e92f311723c6c5a88f8d1626071cb75813715b239f498c8a552f5a5a34ad9974d08423f9ca41812f234a50e4614915729622fb464f814b281619ec45a8e6b08ea1f5ca8d86d30f6a52fc52095852d5e4aecb758f1b0296071ca05867b026e04bc7358f8d2632295456c8ac51a5234b45898ff116a258ccb6f818d28315616ac293e73056515482996292ad20e64a168e009fcf4aecb5792f3185222e4a418f1b1f1a5bac98c8b51162604dc56c8e7d14aa5eb4b4695b32e9a546c2108ff11fce44745ec9437027604bc1c7838d158a4694aa894b11b165abc95d92f311723c6c7c681c71f86520c0a5940b00d205f48454d8ba68e42846c58c5d2c2a5f64b638a41193e0dcc1b8945524a243d288ed6af0466447409d8ff2a23b5abc95d8f1b038e5bac210814b046659fc0ed81d52a364bcc45c8fe71f1a5854a418399223a04dc45a84750fae4d1c1c6806921163a2c7fa959d246a3532979d6af25764bccb5792bb2dd647441c68f1b02963e341c78fe72906071c03a908b03320fc43eb951b1b163634a5f9705261a3b34944940b03b63fe2979d1a7268d474695d96af2906469c8e89346a8534aecb5791a728524d1aa41c6d32905506695d813708125064979926d076a5312a41d2bb2d5e3c6c5a88f8d16265bac09b8ad91cfa4c6452a97ad2d1a56ccba6812f234a50e44598e6b192222f445a84750fae5a04b7694830cee327c9ae92bb2d5e5bac98c8137116a19dcbb788bd025e22cca4191a11cd611d43eb951b282e587c27892dd26765ad472891f10c3e4d1cb6691a72b91587e95d96af117a505cb759319038e04dc09788b31cd622d433b976f2906468423a87d72dda546cb0f960b0c4e188475096cd26764c5435195552752375c76693111ae14d7645c8c2b234e4a649ae961f1d024fec3138fcd2b2a02b462e94192062455c92d934723aa2f62acad6af2576102478d814b038e502c9a3818d065249b294cd2dd1ca24d1ab75d6eb11724a64aca524ba5765ad49254ff5ad5e4aec0a581c71f1a5e248458ff5063205e40bd95af06cd51260bc83609ae75abc95d8f8d0296071c0cd8d73289235f41b553af852a07dc9d756ebad5e4aec94c8f8d0296071c8d096eb09ea02b4055944521e6433c7c287d7116e5df4a6692bb2efa060480054cda8925334b5196af25763f4445e90f3292a4684b9990bf1f1a01d40a581c702e24c9c80b96d8ad470cb445996452d4603d4a6c901caefb102495d5495826e22d2879d0f3026e22d2879cfd1117a43cc09788b2add74aecb578f1b1fa222f4b758f8d00ea4a640a581c7281604dc33d817d0322063c45a8171202e5254bbe959f1b2a471c278846f1e9a5abc95d8f1b038e3e347e888bd029601d4a05817d02e2405ca4a8d95238e392c0c78e91032206348004f4d916e1f5c7a695112c6a423c73396fd0b2a22cc87d8fff249e446aa4ad6af25763c6c7c6814b038e3f4445e940b02fa04dc45a8191031a5bac8d094cd2e660cb4a4a94270c4256c497a88b69fa35abc95d8f8d00ea052c0e3908b02fa4aecb578f1b038e01d47e892990296502c27a80ad01563fcc84c81fd20d622dc7a696bd265d4a6695d96af23424a6494d814b117201d48d38d951e121b643698f57116e5ab4a038185030204f480052998da64a62699d2bb1a66454a94cd2bb253222f4bab88b6a5331b6436b91a1253135069ca96af2576052c0e38f8d1a823ecc9a252bb826e22ec95d88b50cee42b49d388b72ede04bc4598ef9117a520cb0284f125ba53f4728815524ca5c5499a88b8a9fb581445a88bb025e22cc77c88bd290653f427a92dd2ee2)) (q (ReplayFast.packedGroup 3 0x5b4c1d88409043a5964b3f96af290622dc10e96eb076222e43da8ff3045e04dc45a8d2d1ca2454494c8e4504a6095412395fb1bc24384bc28e890cee5adab3fd67f268e3934925976d25be4c1c9c09449264d469eb5792bb234e3fcc9ac93469fe74aec7f98d2b290622dcb2291849fe75abc95d9483116e46147f991a721413fceb5792bb290622dc8c2823702763fcc09797572815461609d96af25763c6cb759483116e461462e91a71f1a34cc45e939516a22c4c0e3813715b239f498c8a552f5a5a34ad98bef17b253bcbd2814b025e4d1c45991a51a52085c14a9293193e0ec42048329275e4b04b63926d1ae6) (q (ReplayFast.packedGroup 1 0x3fcca4188b72d5e5b4c45e56afad5e4aecb75951b234e22e43da95690d4a505c7f58f1b025e22cc40d8f8d038e04dc45a92f9272a3fcca4188b70296) (ReplayFast.packedGroup 0 0x1176)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000002000008000008000000000000880048000000820080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000002000008000008000000000000880048000000820080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000002000008000008000000000000880048000000820080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 53, 59, 87, 90, 103, 107, 159, 183, 205, 230, 234] 0x44000002000008000008000000000000880048000000820080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
