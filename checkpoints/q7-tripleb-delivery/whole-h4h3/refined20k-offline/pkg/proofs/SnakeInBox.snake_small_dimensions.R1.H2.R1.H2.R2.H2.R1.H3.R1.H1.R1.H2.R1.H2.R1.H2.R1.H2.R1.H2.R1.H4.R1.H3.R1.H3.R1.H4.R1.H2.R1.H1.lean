import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1de1bc35867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb5563234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xeddd4254)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f63b47586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd4da2246)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1328b4)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf21d439855) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11f88e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4d897) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfcdf225c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2444788b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12789e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13583a)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d639c71863)) (.fork (leaf 0x1021c437869) (leaf 0x13b846))) (.fork (.fork (leaf 0xae12423843) (leaf 0x11d80a)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023f460881)) (.fork (leaf 0x1422644b889) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xdbdb035e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722c454889) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x10d613424)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43a869) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xcd593242)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x420740c815)) (.fork (leaf 0x1822844f891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x102dfe260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16224446889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe6dc638a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x117e2826c)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d639c728e3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x13a844))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb956b236)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e27c4b893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf15db256)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1f63ac658ab)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd85a9248)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc53827) (leaf 0x153876))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x10ae0e264)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee39c53867)) (.fork (leaf 0xee1cc33857) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x120890)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xffdf825e)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63d479873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe45c124e)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1622bc568ab)) (leaf 0x1622bc5582f)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x114e22442)) (leaf 0x1f637c6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 11 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 14 7 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xee1cc31833) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x11e88c)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x5b036)) (.fork (leaf 0x1b22e44c889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdedb624c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x1762b45582b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x110619268)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23a472869)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd159b244)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x14227c1081f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x10915f) (leaf 0x105603262)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1a625c49883) (leaf 0x14685c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe9dcc252)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb155b2b4)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x10c16d) (leaf 0x11be3026e)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(bitC h 53 0 5 (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11b806)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16e2644b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12b826)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f63bc7586b)) (.fork (leaf 0x2022043f841) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd65a5348)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2bc538a3) (leaf 0x152874))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x109e0c264)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c63867)) (.fork (leaf 0x108175) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc758730c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfedf625e)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e27c4888f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe35bf24e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3945a8a5)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x113e2043e)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 10 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea394718c5)) (.fork (leaf 0x1021c434851) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x87)) (.fork (leaf 0x1722644a889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf75e725a)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da394668ad)) (.fork (leaf 0x15623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdcdb2362)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10e615428)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0xcf597242)) (leaf 0x3783f0600bd1742b04e03c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x16629451883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x103e00260)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xe7dc838e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d239c728e3)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1378be)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(inc h 8 7 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d6394718c3)) (.fork (leaf 0x10616f) (leaf 0x125643484))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbc5712e0)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x10ea1b)) (.fork (leaf 0x16e27c4b817) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12c8a8)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12581a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722a453889) (leaf 0x154878))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee19c2b837) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xcb58f240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1308b0)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe5dc4250)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da394668c5)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1368bc)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x72064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de3ac738af)) (.fork (leaf 0x10e18d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe05b924c)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762bc5588b) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11161b268)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d239464869)) (.fork (leaf 0x104a07) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x10218428821) (leaf 0x106e06262)) (leaf 0x1141d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2644a893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12a824)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xb355f2bc)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11de34270)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 24 6 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac2782f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb6565234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x117195) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xee5d53a8)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f63bc758e3)) (.fork (leaf 0x2022043f879) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd5da4246)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x10960b264)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ea1d439855) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc6d8623e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x640a813024043084)) (.fork (leaf 0x13e26c4b88f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12f82e)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e2444788b) (leaf 0x146685508))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe2dbe24e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2c45682d) (leaf 0x2bf))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x11361f26a)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1021c437831) (leaf 0x128649276))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbf57723a)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x85)) (.fork (leaf 0x1b22644b889) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12d82a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x11e23445883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdc5b1360)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x20238440861)) (.fork (leaf 0x1d22e454889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x10de14426)) (leaf 0x1be35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xce595242)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227c48821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1035ff260)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16228448889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xe75c738c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63ac6d8cb)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x118e2a26c)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0x10116f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba56d236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf25dd256)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xd95ab248)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xa213c2684b)) (.fork (leaf 0x15229c52889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x133836)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ee1dc39867) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xca58d240)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1322240c809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1005f93f0)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f63cc71873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x128820)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1722dc5a8b3)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x115623444)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc357f23c)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x6604c)) (.fork (leaf 0x1b627c4d893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfadee25c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdf5b736c)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3345688d)) (.fork (leaf 0x1762bc558a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x110e1a268)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x140850))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xd1d9c336)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x105e04406)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a62cc49883) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xeadce252)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xb255d2b8)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x138840)) (leaf 0x1141dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 13 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 31 0 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1bc2782f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb8569236)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf05d9256)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1f63ac7186b)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x124898)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba15426845)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x10a60d264)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de39c53867)) (.fork (leaf 0xf21dc39857) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc8589310)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12620c09803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xff5f725e)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e27c4788b) (leaf 0x148689288))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe3dc024e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de39c578a7)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x114621440)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3a4728c5)) (.fork (leaf 0xea1cc31833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc157b2f4)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x4f01e)) (.fork (leaf 0x1722844c889) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf85e925a)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15a2444688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdd5b3364)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023c440871)) (.fork (leaf 0x1d62bc568ab) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1348b8)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e23a4728c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x122894)) (leaf 0x1161bd))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c62cc51883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x131832)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a625449883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1298a2)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc758e3)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x10216d) (leaf 0x11ae2e26e)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d639c718c3)) (.fork (leaf 0x10c16f) (leaf 0x126645274))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xbd5732e4)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023f47d8ed)) (.fork (leaf 0x110197) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf45e1258)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xdb5af24a)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb215c2a853)) (.fork (leaf 0x1622a452889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10ce12422)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x121812)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844f899) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1025fd260)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x14585a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe65c5388)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1be35c678c7)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11762726c)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x79072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xfbdf03de)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3ac678af)) (.fork (leaf 0x11218d) (leaf 0x145683504))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe0dba24c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62bc5588b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x111e1c268)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x123896)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10760740c)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1101f7)) (.fork (leaf 0x16a25449815) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xecdd2254)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xb4561234)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11ee36270)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 24 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x139842))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xb5d64234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xee5d5254)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x2022043f87d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd55a3246)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x108e0a264)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1d439855) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2844f88f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfcdf23e2)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de39c5786f)) (.fork (leaf 0x15e2444788b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe25bd24e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17a2c45688d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x1358ba)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021c437851) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11d88a)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x5)) (.fork (leaf 0x1722644b889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1922a444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdc5b124a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1b23542c855)) (.fork (leaf 0x1d22c454889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x10de14266)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43a859) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcdd94242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f891) (leaf 0x14d86a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x102dfe3fa)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a224446889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe75c7250)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1a233c668cb)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x11862926c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb9d6c236)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf1ddc256)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd8daa248)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xee19c2b847)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1538f6))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x10ae0e41a)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ce31c53867)) (.fork (leaf 0xee1cc33837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc9d8c240)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12222408809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c868))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xffdf83ee)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe45c1380)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac5d8ab)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11562326a)) (leaf 0x1f637c6d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 14 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe618c29833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc2d7e23c)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x5d03a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23bc738af)) (.fork (leaf 0x19a2b44888d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdf5b724c)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62b45588b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x110619430)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xd1d9c244)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x15a29416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x105e04262)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a626c49883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xea5cd252)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb1d5c2b6)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11c63126e)) (leaf 0x3b83f0700dd1a83304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 13 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 30 7 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8d1)) (.fork (leaf 0xde19c2782f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb7d68236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16e27c4c897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12b8a6)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f63ac718ab)) (.fork (leaf 0x2022043c861) (leaf 0x141852))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x124818)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x20230440841)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x109e0c416)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc7d8830e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11620c05803)) (.fork (leaf 0x13e26c4781f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfedf63ea)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x2023c4748d1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe35bf37c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17e2dc578a7)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x11462126a)) (leaf 0x1f63746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca38c628a5)) (.fork (leaf 0xee1d439833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc0d7a2f2)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x4e01c)) (.fork (leaf 0x1b22644a889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf7de825a)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3946686d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdd5b324a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xf61cc35863)) (.fork (leaf 0x15e2b45588b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x134838)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x10914b) (leaf 0x122814)) (leaf 0x10e1bd))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c62ac51883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x103e003fe)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3945a875)) (.fork (leaf 0x13625449883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x129822)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3ac728e3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x11a62d26e)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d6394718a3)) (.fork (leaf 0x108a0f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbcd722e2)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x110a1f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15224444809) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x12589a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a453889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcbd9031e)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844f899) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x101dfc260)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16224447889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xe65c5250)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3946a8c5)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x116e2626c)) (leaf 0x1f636c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc4581300)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x73066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x10f18d) (leaf 0x145683286))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe05b9370)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x2b5))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11161b434)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1d239454869)) (.fork (leaf 0x1021f43a86d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x123816)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150870))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x107607262)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12a8a4)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x10a13f) (leaf 0x11a804)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11e635270)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 4 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb6d66234)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3ec758db)) (.fork (leaf 0x13e2644b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xeedd63aa)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2022043f861) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd5da4346)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10960b414)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239c638a7)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc758723e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be27c4d897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfe5f525e)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x114a27)) (.fork (leaf 0x15e27c4888f) (leaf 0x144858))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe2dbe37a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da394568a5)) (.fork (leaf 0x1622b44682d) (leaf 0x63e))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x113e2026a)) (leaf 0x1f637c6e8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 10 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(finish h)⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021c436869) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbfd782ee)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x7)) (.fork (leaf 0x1422644a889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12d8aa)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13623445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdcdb224a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xde1ac33863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15687c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10e615266)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xced96242)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f821) (leaf 0x168eca592))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1035ff3fc)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a228448889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe7dc8250)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ba36c6a8d3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13783e)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x10416f) (leaf 0x125643274))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xbbd702de)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12c828)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xd9dac248)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622a453889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1338b6)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xee1cc2b837) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xcad8e240)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x15222414809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x130830)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e634c59873)) (.fork (leaf 0x12223c46889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1288a0)) (leaf 0x1111c7))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba354668c5)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13683c)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc357f2fc)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x6a054)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfb5ef25c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdfdb824c)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x110e1a432)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23a472869)) (.fork (leaf 0x102a03) (leaf 0x1408d0))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd259d338)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xde19c17827)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x106605262)) (leaf 0x3a43c86b0d41a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xeb5cf252)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xb2d5e2ba)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1388c0)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 13 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 24 5 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x202384688a1)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb8d6a236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148860))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf0dda256)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1d638c5586b)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xd7da8248)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xbe15c27847)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x105163) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1dc39857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x120810)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xff5f73ec)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e27c4788b) (leaf 0x148689510))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe3dc037e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c5b8a7)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x114e2226a)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 11 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 2 (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da394628a5)) (.fork (leaf 0x1e61d439833) (leaf 0x13c848))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x11e80c)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x5a034)) (.fork (leaf 0x1b22844c889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf8dea25a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12689c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023e440879)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10fe18268)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda13425845) (leaf 0xd0d9a244)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x1318b2)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13625c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe95cb252)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x10a16d) (leaf 0x11b62f26e)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021c43786d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x107145) (leaf 0xbdd742e6)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023f47d8bd)) (.fork (leaf 0x13225c4a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf4de2258)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15226444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdbdb024a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d22a452889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x10d613266)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x106a0b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x121892)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4c821) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1025fd3f8)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14224446889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe6dc6250)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c678c7)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11762744c)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11f80e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfc5f13e0)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1de39c678af)) (.fork (leaf 0x11518d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12781e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b9))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x111e1c436)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1021fc3783f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd45a1246)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2d452825) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x132834)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x112a23)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xed5d3254)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xb4d62234)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11f637270)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdf421a4379933e10f21bbc64112610cf619e8d9e86eb0cf46ce437190ca218c4a4436f8dea1c621b2c85b127506b649881ad125e191c320435f8d5e24e219dc8f706750d5e2f685e4869b27b444b43418e7226ec39b433d9b3206ec6cd433b8b1e18da19cc9330342070219ac5dd13a2177a199c73f0e822522197c6cf12750cb639889e30e5d07160e2893286030c0449b41c1838224ca0e5c1cb1265093e1278249030501e603c8501126d0bf612c82fc86570ffc20085dc864f072c4c381c486470c6c18b818a864319943338948863f1ccc4ef8736860b1d0c39e818c860724cc23681a902ca070217fc7af05fd0c060af879505ff1ecc0c642fd84a6060a17cc4ff055a24da179c45308aa18f2174c37d12760e2c49c88e9058d0b7e07e80ff03150b6647688dd08790b3622b8434858f1aac4338834856f10d415ac2d1059e060a0afc9370f22057c3ca42b192560d4c03a80ce855b24ac1a98079019d0a9616382c503050a866db8dc68407080c607429d8406303214bc20318150a561018c08851f080c60340eb81d62c8a145c0eb16410a260758b1e84f303ac58e427781d62c6a0ecc1d9162909d60ec8b1284e70764588427183b22c3a137c1d91619076e0ed8af684db076c57a426b83b62bca134c1db15e1097e0ed8aee84ab081c54a4247840e2a4a122c2071521090e1038a8e848307a453941f983f2298a11fc1f914c108061008a548413080452941e1948a08240f08a36847b0824519423b92521b4211cc925096d08de49284b4824b248c092408d924e023202bc92700ad03ce3588938810f24b4043836b01e508c62f389bb0bc908961668182844316142f2421392721aa44338836841b069427d876b09ed03de07b892c841730843678c228407300c0008c0483df191432386490c9606343ad875d129107ae49881f30b1e18e20f2c07500e1077e45b885e83b72bac0d38aec83b32c2458581398b22164c4988139127506fe57c897315f505565928155164d03ae58b81b11631002e0058ad11581002e10580eb040e2a5c1028a89040629e40fc8a6903b607640ef81e503d606fc0058dc51b8627e2005c00b140d06fe0df8a1483d707ac50f41e583ca28b20efc1df147907660ec8a4c83b707bc52d40eb840e08140f481f904022aac5568a9915362a545428a8714f629d45318a5501d607840ed8a35146e28c451280e9144503ae5228a3f01d624b2105caaf157908261048a21031e288a104c1db1449081e54581af151908160f4820314ed07a6102820703d207840ed8a471492290451a8a37146228940738a22840f080452b420583f22992101c203040207bc52c420383f2299a100ca4f000629420fcca5d034a297a0f7c1d903d2292a0ecc1df03b228ea0efc1e503be28aa0f2c1eb03ca28720f5c1eb03de370c6e089f683df002c50241eb837e284a0f4c1d903c228e20ecc1df03b228a20efc1e503be286a0f2c1e503d237046df89f483d3002c50141e5837e28420f0c1d903b6289a0ecc1df03b228620efc1df03c236fc6de89f283c3002c50041df837e283a0edc1d9142e076c0ef8dbb1b7227ba0efc00b13f9076e0df8a0a83b307640ed8dbd1b7627c20edc00b13fd076650681bf924e2822005c92313f5002600489b3001506f600489b1001506ee00489af001506d600489ad001506ce00489a50015001e004898b001500160028959000d06c60028957000d06be0028955000d000e0028953000d000600089510005069e000894f00050696000894d0005063e000894b0005063649489251289062e49389231285062649289291281060e4918927127d060648f800a82ff2474005417d9206002a0bdc901001505e6465800a82ef203c0054175901a002a0b7c80b001505a6373800682c71b9400341618dc6001a0afc6e1000d057636e800682b71b6c00341598db2001a0a5c6910005051e345800a828b1a2400541438b4a001a0a0c5a3000d04fe2d08006827b167c003413b8b36001a09bc599000d04d62cb80068267165400341318a62001a097c52f000d04ae2958006824714a400341218a4a001a08fc523000d047628f8006823713d4001411989de000a08bc4ed000504562758002822713a4003410f89c6001a084c4dd000d03c626d800681df135c00340e9894e000a073c4a50005038600384a30009037600384a10009032e003849f00090326003849d0009031e003849b0009031600384990009030e0018495000103060018491000102fe001848d000102ee0048489001502e60048487001502c600484850015027e00484830015027623f80088137118c0044099884a002204bc4230011025620f800881230ddc004408f848e0012045c245000901fe121800480fb08fc002407b847a0012039c23b000901be11c800480db08dc002406b84160002034c2030011019e100800880cb04f4002406382760012030c09f0009017e04e800480bb026c002405981320012029c0970009014604a8004809301bc000404380d20012015c067000900a60318004804f0184002402580be0012011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xa5e2498c3a852b1244624428985120a541058c2a852b124c61c42898922311a13cc2790512082c6144289892630da13cc491188909ce13982790416309a13cc493186909ce2488c428407080c13984a317e509ce24a8c0084e30a7413884a317e109c624a8bfe84d30a5c13484a317dd09a624a8bfc84870a5412184a317d9090e24a8bfa847f08fc1448201160209ca11fc155165908f611e827904e209a457f423d82aa2caa104c2430906121c11f8209047a125a289c57f125d144601f892a895333cc67884a919e20d5467944a98fd624da1b6c36d12590fc63e183f0856f24f422882b6893b331c66482c90939126600086fb0d921a62233c93302a6081a1aec34509510c3e1a9893706ba1d7c3ca422f9276114424c404f8002119a025c04b009e22f42ee41ad834206b20efc22d127608bc0ef41eb83ce07aa0fac1f303e90b4e49e82d30599017e1868993061d014602f80510615018602980610615143618889650615071e49983ad12fa071a21fc92f0c5626f43144439927a10fc4c38438887b10f449e4435886a24f2285c43f12790e9e1d3893a8a0f18fc49845058c7624c2281c627125d1406312892e89fb18ac49744f78c7a24c227ac6391261001e003868e89e7000434c41b5836a2332278c835127113be42b893a89db215449d447d90ba24ea0dec1bd08f9034e069892a89d706bc29944e98f2e24da273c793126d0236044808c841f000410744e5811224a428d44e38f2a24da270c72112690dee38f893485eb0bd449b42f785ee24da17dc2fb126d06ce0d9837a89bf06c42d344dd834a01c206bc0d71255033e067892a81a3034449540d581aa24aa13ec27d1269136e0c7802c84f709ec49a43b1876224ea0d3c1a70add0a16142893485070a0c49a427f84fe24d226cc8371271135e41c893889a720ec49c44cf8e3224d2266c71d1269132646c893c898f188c49744c5906224e207ac0f5125910de21b893c8983071c49941c9839224ca193c327126512d60d284f689031984499400980121202135c1a70c2606842b785891261091649c88a90846102a100c26b04022b7c56b8ad5125604144964201848a2afc25a892b155e2acc1008a9901522a6a1e7ccc7079e332212ec25d04c6060a25ecb570be62d6207cc0f9125912ae0c786ef09a212aa110c5eb044112e63dd87c11291125e24b8a42848b0914564448b8916363a25bc48b1b1912d61228aca890f121c5374483890629fa01dc9350076010c13f44b3926e1ab43f88790895b24bc27f8407925e192431343f7880e0fdc4a344a9926e0d1c1a589350d5a1e62157cc75055e31da253cbab0c9a2eb2252ccc70f6a332203dc93504fa01ec13f40058c0206540c680050315128e5f481f317cd12865dc8bbb17562eb45cf8989172d127e63a874518ed12763de8948893718dc4984281850224d2066c92b019e25a406644019182100449d449984660ec21d5c935050a257414043198df2091e25887188483246425c41f38cf624cc0f9892c840f24cc0e983ac838724cc0e981c3040b06ac0d4818283d3163c2ee41db875624ea0ecc18f095506fe2de85b7031103ae49a86ed113e1c8206dc76b0ece062205ec319062a251a005c1bf093203ac0ec81f9160e076c1238241001607a4102820715ce2ba455780db15322b5453580bd1255036e5398a8709362a6456a8a7b01b624b224dca9515062a4c5548ab915822b32120c24115462abc55b4247955e091c55c8acf00162ba224cc155166106fe5a18b41093206fc599449983f22c0c13a828b04db055459741f984da12641228acf03f2091c55d449995ca09145648ac0848b07e45578ab68403078454f41f983c2090455241e1848a126424d81f90402125c0f0449b890e29c224cc4831501125e51f84d5148112565fa800717ed124e61780051861124661e870b187d123e4968d0306da3402246c48d127235bc4558d6c891b24d46b683e91add122e49c8d8b08463622244cda7037a36a212acdaf001236c2123c241155209542418205150909061238489090e0902244c4831505121e535892f14da01e44954155964a055449985c1164d082e611820b127608d461044859262163c33a863e890729ec0448a7c88ff31bc6418c8518ea31dc634899b18c111ee0c681af0315119e114825d041d056649c815d02b220c2232c429119e10fa231c6490c8e0c12230c629125d117e46a889688b3228444b44558dda227c44b43b79aa60edc6aa44458bc204d4089818c88771e3c49b44338c4224ba09ac5dd026a1782217c2b90566062a164ccc719920c743e18936844b0b241124429884624e2213c43b127901ce18380730619109640c881b0311108e475892e884302ac0568182883f0e241c38182883324dc3ca89db0f2d10363c88936881720cc49c44099aa621ac6aa44058f7e1f140c643f993861f821f8c7bf0f7a1f140c685fb12910fbe49981ed02920c9a1f1c7f710022522017c02f12550f7e378818887bb364422e8d9287b7163c49d43cf8f721edc0c643b5903e20740c4432b8b120caa1d9cb5d16e503ee07d892c875f1e6449b43ad838624ca1d4c3330e350e966bd81b51af90e6e4c281c2872b1bac3f0431d998e0c746644393831a1a9c3cc4089811224b21c7cc99195d0e3668781b31a210dd66ca83748717)) (q (ReplayFast.packedGroup 6 0x163c078463d96ae18045ac463b97022e2209fc9310b06179409f83768c7324c42c18507027e179231bc0fb00e60b7a271c4e306ed101666384051991138e090811d09c518d6498858306ee04fc2ef4633875e04ac206425b8d4213ca0cfc26104b6060a0cec19d033e060a318c1e3038918be39989dd0e69052649981d302920712316cb570bf22d621accc1106be304a0ebccf106b233ca0e8c1d703a2251a264c9ed099118ae2c788b903d203c607885e48c1f154c296855519d2155c14e860e8c431914310437b936a0dea075c9350d5a03aa314c4fb0311189e22888f9127506060a381811291044603c80ce821b2b5c56a810d0222062a09ec13d08c1189621284548c47063c10246218c96252230fccbf19a9032606480c50212111230ecc1101e6304a19cc1e70671186e182818d0c2b1b0439c4613917207a2307c55b1a5217a42f9cd390bdb352c6ad45e98a6614c419e84b704da0dd412a43ef9266074c1f745e7834224c42d989c10359176e36386a3103213ca2ecc6490319175e130825b040916a62d485ab031117565c48b9e8ba317244ee85cb899622f439a45c9899622f439945c789f612d22e1c4ff0f351706324850f09ed16e6205813d09a516d649981c112f61302257c4af03b116ce49885830c8e141a2d8c1430276141a2d7c935113e169e35685a5899e043c2704393926e0c0417f84ff0725168e49c889f102212ca0d6c1a1035a24c22d0c9370d5a23a420643f587ea0f5a2cfc5bf040d06b62c181ac8b3b24dc27f852a8247131c09184608b371d4c3a78948896724e42b68584843724dc47484b281e703cc10d89368b3324d41f0803d04f9165e2bd887b0989165645f81e88b27053c0c1459186ce029c19f41318e5e1ccc0ad8444825f04bc0988006870b208c49e8385104224ea2c6c93709f623a4295c9370d5a14aa2c5c18d060a1b0c39c45859272134c26b86a90af606320b0c4d702c2102a2c0c7e50fda0dc22bfc57b0a0115e64098815031115c635184f28adf0ddc4e784f68933204c24c456d90ce21a40c644998d4a12622b5c215041d15a6116820e8acf0e0c1c081828acb02dc1b3833e8847108c49c435986b21fc449b456384ca099c0c1452f8d8e13ca1aac52f0fd60d5449b452f8fde24d2296ccd519ae0c7465d8c9d194d14ae49b87e7081914a649580d712c60342293c07701a514966988d488a4734c46a242979a4633dc14b4521999a338228fcca3197914766518cb68a3731ec64845198416319228bcc5118c912566288c6a8923125424844bf97622f1a251cbb11799125e5c28b9a89272e145d0426f84de2dca247cb37169d02ae0558b48891b2cdc5a4448b891a122c2978d24891b123c699448b89160a5c2968cf8891712242958ce289130a3c2948cce851f0a3c2938cb8851f0a3c2928ca4851f09cc2918c9284e7090c2518c7c8487082c2498c668417082c1218273051e3062105c20b18a5090e23d82430a422f7a23dc4790a3e2f2223cc4770a362eca23bc2770a322e7213bc2770a2e2e1a13bc26f092e2dd2137c1e504ee2d7a0f2c0ab04de2d2a0aac1a500260a940f240ab84be055459c402d801e00340c7804d049e00b2038c1a5015601d40cf807085730ae43a58755056611ea002c5f90326001220dc809097d105e48d88fc86e7246c36a41ff923614720fec1ff03f9024e1b9809280b70dcc02d421f8836087a1f6c479082d07de23c81f6833711e40cd423d88ee0fb20ccc4770331049e23b812683c30784562823d091a2b7212fc1e104be122456343a5874a122a299c533091515866a88d608abf353c6b0455d9aa2357a2adcd4f1abd15666958d3e8aaf34ac69e455599da120a2a9ccc519b515466618cda8a9f331466c454d998633622a5cc991961152664d8cae8a8f31c4643454598e6321a2a1cc731911150614a8c5c84072f4c101453f97aa080a29ecba9177914ee5d38bbc8a732ea45df453796f62e42145cb7d1725002e0058b6a84eb002c5b441e184ea07845504275953a2ad212acda104a909b66d08da483f307e45a9423f83f22d42005c1f900162d52100c23f167507e629b826d051609d410081f9160914de11f8b3e8a6b08fc59e42559b46095219ecd970679122e6c3848a896f361425b43a59ad60e92299cd690749121e6b384868a633594243448f8a5e3482241ccff09050a7667e829c871b33ec1c6848f1a110e361c68d168a5f14b42978cf5091e3412297c38d1a2514b666f852b999614a665a852799421496647852398f2128e63184938416313a14acc1f05290a2660e828884f3306c13c4491982e09ca105c28f0922124c60a820b1849124e2498c3289231244620420397ca080a138cbe304e109a65f08268892b2f74121428f8a420a3c24a8bdb09462faa24ac49517f114865e2851f975e146e5cc85199706145e5b8849796b609de5a3826f82aa2cd212fcadb04790556246815504ee09bc57e8ad904bd05560aa8b28891b2b0c244ca9d156108265188208854328bc1044255854209542448dac84ab09546da42a1854212342448daa891b09546d943a5874a35e42468d72874b0e946c04487890e35dc2468d70890f0e946bf44838906123c6864483871a346a14ec29d091e342a14ec38d1a310a5e14b848f1a0d0a5e1c68d14852b0a5414b820b1859) (q (ReplayFast.packedGroup 6 0x123e29a848e8a4f149c49547438c121d0a3d5c1f303ce13d627a893081eb24b407d896d01e909ae135892e8f4b025c4a347a3883e083a3ccc6ad11d21e6a3cbc37d12751e5635689348f2733a414e478d8f1a24e23c8c3e703791e3e0c481bf0b12181c3b0422b8ace08aa342c68512791d8e0f981ed117a06fc098c4d102611a163b188dd0c161a123c6c56d0af613c23b0c575034d1b2e06087610d961de2264c4c912791e2e2f785e2898f07cc3154433925e10cc263475b8eb624e23a1c4fb0e851e2605980b5030502a6054892a8aab15542ab478183ca1b7c1d9819116891dfe668877d8dba33941c6477b90e23552333c5ef0ccd043600f801d021a24aa3bcc4250d4a13ca3bbc49f1269148663a899b18ed0a5e29082968eeb1db415f893687bf1bdc1ef443d927a10dc4d0843c8c2b1ff430a447188e2245c499477389ee272c2824771829a05440c140d381a624aa3adc57d1142102a219c9d5086501fe663865100fe062a3a9c931172a129c5cf8bb484bf24ac557825e8be71b6c2f9474d925e191c150433b867624c23a2c76f0ee206223a1c7710a2a12d2162c2c5042a0924115473782ce003412c80330e491cc6019827c89432eec2508b95173d1cb60e4896b03811ca62b6847c8e4f0dfc2b447258306108426d47218772251a2d5c5ab09551c7e05984dc8caf2eac32b8bac8e3b074c0b6427f926a0a044c6827e89bb020c26e40a18142028c0c1407b869e251a01dc07b0076062a38dccd51ab633a46a5829d0e331b6c69c4717846614321afc3bb10d624ea185c0d50a190bee186898f061503ce079835f12690bd649b82fb12c60bd203cc07912551c361f0870c8e2b1a74001818a8e27000c192818a8e1b00f40b540f78d9613ca023c04701ed1c2e49a83530b3115c637885708e0b1bc4279470383e6141a289c513127102a6054892c8dfb318463f8c81093e313428b43e5926a00f41f2827c82c713842d281628c1b24d4356889f09c216bc0b1c1630319068e30681a3126103e649680fd010203e202ec0cf00ba034237dc93308e602bc33c42cd927a068416646ef857602bc1b186928dcf2d5c5ac8193032a062a360c16b00ca05b20edc1390b1e076a35bc1010206251a339c2bd045a15aa047c08f031518760a8816a84bf078412f8697157d17a649c86a3048909be0d8818c841324e430e8d4d0ac21b042f440ab8d6a2d144958209155e02ac1d986a104dd075e30e81d70d6e321464b8c7f0ce5183e30e81d70d6e183a372c61d0bd115560eb8554852f1adc0eb829689171ad435b81d709520d642458d48871b075c1c645358d6a14d2248c3590921082e35a83590952082c635427986b209e223cc6b5095211e45e6428986b20a222a0c3590a8108fe35a823e84031ad410041f98d6a07e2121c6b506b212a4121451989521ad41ac851888ef1ad42548476851f12a41ac86b5051d09ce25486b506b209cc64846e389521ad4055447b8d6a12a423d46e189521ad423c8bc68dbf1ad4254826e83cb1ad425481e484bf1ad4254825e83c31ad425481e084ef1ad42548277174114de00585368517002c14545338c3a14ca1d2c61d0749121e30e84868a63187429845598d6e15622abc6b70aad0a760eb829c8907075c67784828dbb1adc69346db8d6e34a236cc92b01fe00dc06b46d782ca059c0c146d589422dfc5c44659913222744a446578cb2195c0c6432f927606342b686c306c906ce15481b3128d08d60e9815302d5035611a832e81a703544ad80d284b71b2412d46d198ea0ae463b407980f224ba367c25104ae060a363c933029a081a32dc937193e0c7432d46c19ab635742048d431a8d1afe6a9869d1aa91aee49981e7014a1302155c355068e1f82154c2a90556251a35cc2af18d2312c62a44f589ea275424d460d8c1a24ba1dec86b077a24ea13ac6a50815002e35a8275001606445a2400b847e002a35bcd1d070a347a35acaf91272144c57d461d917a35d2254c20912550d6630e83591269075e49584a903ae24d2359c933014a07b40a446b1814a054434746af82a61a9e1fe83d68d4312f459943a7927608cc1fe83a68d3f160c2fc85e485bb054434542db926e13fc3e2843a808b0b7416d80ce805f011401784da8d3b21ec43c818c87df24cc05283ee8b971d0c2e540618e6a04d4182405180a2018406b45978b2e24e218bc227062e143234dc69b0d331afc279469795ae041456a415d82ba11f234ac939126a1aa427081690989101e49784f9080d09ae0c48575037e24bc0c4842504d51a4e1a2833e8d23045407481888b831704498468f809a1a2a346c8bd0e5d1a2e01884da8d130d541a287e08d0f24e449a818d0b0a1aa40b484e08d0b24f447a84c88aff24bc323857e8d0724bc323857b08c11a0636688608cfb22ac49c422b8456083a33dc89f127105760ae84ec8cf324cc0e98153038919de2f58583046119ce64a860f995a32fc3074671926a0c140c686a909c10dee1bd84e08cd7100439946678bd60632330c92f0c9213fc150443f925e1994322843e8cb7329c281ccbb19a10a864978501138a140a0f0caaf03c105e60bc894884130a8401f82088cab315463446539aa621ec6aa419196ae06445ac4651998e0ca4664464f899606322e8c7430ba1190669a8d468c7f09b412a40f183d2) (ReplayFast.packedGroup 6 0x57a448c935068e09f20bbc90d1279051e0a3817683732eac0dc8bac910f272c2f0487d85960d1c2c841a78b12069a438c6ad087521ae49788e90afa10ca432c5e7125d217e3d2820490af2d1442b40c9819217223b0c5b70b121d8242ec93d08a215a442dc205086921662d785a28ef31b343bc48578dc6215a297c6a5103214ba192ccc7064a332242bc3b30d421e0242ac63306091c4e6638cc90ca21c4c202483992721aac41a44f38d4a1b2427948098d4a10322fcc5f90c020632264c60b11e61322318c5190a350a063a5818c839f00d4027820482f324cc0e7863082ef05dc0bc4035926a00d426d829105010d9618e8c9c83bf035449d8365139e077a3a4c6490c8e18843a4818c8f4b0ad4027454989a209aa1eec4b706e9024613e828101221e9212fc8e9127102a6054825e85870b0c1ee8548832b0f740ca420987ba1b2c40482088f0320e4054878086b30b0c41c80a906b11b961ee820883af0b0c1ee81d6815702a441c80aa8c1f0f7430746db87ba1b92245c2c3107202a436d848a8a370b0c28d420b907202a436d820a88f302a441c84788a970b0c2a5438f85860e3a28cc0a91072146223bc0a9107211da147c2c3107202a436d828e84e702a4161883904e51b8e05486e288f702a441c847a8dc302a441c86e08dbf02a441c86de83c302a40f043b390720eca13bc839015209da29bc8390a6d002e41c800b16f62e4a19ec3dd06790dd61ee837490a70b0c64a485190722de2426c83916ed212e1618c968bb3191c2ec4847806a00b23bcc8f70ef1210e49a83470b31090e41c82c30152090c28d84a104e521061af81af0d3920fe335816c9077128c134400986d20022326c6ad103d12862908c6087bb0f74250893b1b2223e46c943dd87ba24c2250cd9108b6364a145c83916f20a2a0a1cba5094104f60a1813c837319340dc89308c4f1144313877890732db40d18b6e8dab24c45cb8ba30da914f66a38cd10a7920de38c8d4a8d3316f40df80db0d311cc61a98730906b24e443384d28b27055c2c948338b5a2052160c517010b12fc2484071810a0b0403848318a3a0a5a416c6c30e6906de5d581b7175920ae49981e7016e16d20e6c1e702a6074c052846d03990796054892d15821a5c0f2482983121d14279480b84be02a654c80a9153518465c58b9f1015068e0d1861112651c1633d8c6c8df31dbc38246f38de61be40c448239272227c2694821926e10ec4f384e6903f24dc3f383ae902b279444b47bf9172204444b461d80621872137c3250f7e09ba3c2c92b01fe1e12217cc75085e31da407cc8308fe31d463b880d18aa1d2c32b87b784d22ed45e5478b8f6e31da35ac017038512a615f84a88a7b1df469a4309860e267418444a986460c5c18680810315122614c829305010e3624a853c86b31b6c1c686b506b212a42448ce684d31b6c13444918db61242138c6db04e114fe36d853e84071b6c10142438db6090a28cc6db0a3109ce36d82728cfb08cc1a0426f84de062a335c67d07d224d22b0c3fd0cd506566a0893b0d96352c10485611a6a1b9469784091ab500de01b81950e3906f622181bc8f0b24ac01b852880b30c4402c830686870d0c15d833e8be70c7c265858a8a933154637847f0a86325c2a48cab0a9a32fc2aa8cd50ab61e4c2f986e48f0700f411a476190361d8231dcbb90942129c31d4703838a0e6c381412b82561e143c1816286bf0d7c1de818a8e03132c3c54639926204fc4e0863882631c04098480d98ea1d5463b480b976e2dfc24b48099a5a34d238ac3bd0e29201e38084d10e5d1e1e3c38785081513be49d84ed13d213ba1fcc7e70dd60fe2402c7e70729200e26585ef0bc11ffe1aa87e70b311c561af87148ff7029449643958ffa0e522bbc5770c8e17ac26f407b86b601ea3fcc90d12791fd60a8802c8db72f640ee8bd683f31b6c0fc87f3169907e60fc8b648fe72d5c5ac898316890b0e6468c8b05861db449b47f1927215f435687ef898a27a420547cf8cea1f3c49942238446083a257c6f7095d12063e984808fdb055c2dd47e992560d4c01e80cc82ab02840aa44f1927213c44ec84d68c23184449747cf816e24b23ddcb61097a1ee6599848f16c22d8c0c88b4509190e6e499839b03890ce619c89328f1f06fc2ee478d99a2334c2528cb30a390cd645c83348ef324ec2c788b909d91ba61618769126d14f663f82af0df9072649983ad12da072229cc53d0a722eac5d68ba3172e26245ca46dd88da107c21a455987c61cca2abc1a10d7505f6205817d09b1120e241855884f3120c2ab426984d209e211fc23f16c91b6e0fc8b668ab31b6c2ac46cb8db634ea14ac38d199a339a144c28906b20a5462f468f8512316a33dc28918b10e361c686dc853b33ac14e45fb863a24dc20285ff0bf612720eec1dd125519ce063878c8bcf10943c7422b802a08aa061c0c30ef1176e0d185e681db030c365402381da008c07185288b77028c347425b8dd2096a10bc215126a085c33d84e08b3f1bcc2ed44478b76167a18cc31912690b1e163893882ab00340aa437f8846111a162c3810589094e129837f0ce51ede3a5842f0eaa09ba2d5c4b10b551c866a98d55076e1c82396c72d12650b7605682dc8f6b182427c8509096912663b38498885311c421488d1084d087607989230439)))) (q (q (ReplayFast.packedGroup 6 0x24cc3968327015a0812279c90d122613ca35dc14d02a2210c3b844f3927a13cc4988933034224ac0e984710d7624b23c5c93303a61aec49644f3922613ca307c6cb1a9504ae1b1824b025513ce4868933127a183c237883d126a24ec4628939102224ac05781d30dfe225c279866b0f16095c1288205038616d40e3877103e606940f484d110c90e3663a874f18ed0ace63f8c75126a2ccc1c68c7f092231dc25f874b056606bc23b460f907a231449d89391022205433584091a5a33746c1893d189a2ccc10081f9051621445bf8b8d0a722f0c1018541126624bc2538d411966358c238892d158207843dc884d1712050c5e782710cf624ac55781d30d2e0a4c3c0855718c2124c5ca875318da203c24b8bcb0a86212c25f82690a96124462a860f071a214a140cc7518ee20341404843856a083a41ec93d126620f44c381a9035624d449688430d9e21f44954843927624e42048d2d189a2f0c49784a7166608040fc885116fe2e3449e893303422e545d18bb9179e09c433d89871b060a2c29c82030a8235046598d6319ba24ac55780a90d2e1ee44268b890ea62f2c1348c5508fe31bc560884b0a861e042a584970c1e12fc4298491071b31341c68934907b24f423885bf126624ac0e981c912591bf64998421040d148642985210df9207649980af040d18a61b386288fff06c40cb448b8916104a3ddc1871689098613086b08e370d9c3c6422582a20534112871b0ee11e965e7827083ef07dc0fa435f9aa60d7c6aa4329865209ba3c6c45107321a7c2b3478b926a00f4448475596c2213238dc6cf0ad11c4e127822a8d3f0b443144005800a2d62115c2b50456060a345cc7f10a5199e01e871c85270a4c14c83aa8c2b2ed430a4659814a24b231fc03f007a133a106c609041918a604183068c2b31a45e5826918a9180e44f881113a6225a2c3c58710d215ec32384de858731b42a1838f189a32cc62a82c318d2331c66481d70f8a180c63a434f99aa15543c9834e8c0731b42a1838f189a24d46598c55058631a4328878b03ad128e65986d10e26320c2a6884b0aaa32ac2ad8cbf094517b61d984968b470d9c49642c18582146a2cccc5718d109be3e2826e8ac3125c04244e3997605c663f8853194d025604a809902e106be5ab8b590dce06bc2fc44b799662e8c31d8bcf04e219ec5cf8bb50a8a31b45e58c8304d2212c62a854b18d2075a251c71b0db5122e0fa81fd083911ee65d877e878f2f2c13443c587662e2c5cf408f86220164047437584520c1a142c2851269083e114820e850b0a144af828286cb227449d865906e223bc23e435b966633443c68651064a146c373851708f612421a7c55b0e3217b436d43399022115215cc385052f115449c40439226010a0ddcd531082355203fc7550b91010e49583bf07960eac49a802307fe0f341e388c512661bfc1b28339007a074c38e86c1125a02940e485570cf206a40d5893103e60ae41e5892b06721c2c64e8c4d015214d40fc828b10a2008c1ff8b45169a1eec4268b8f0a722f0c1018541078e0d941e683fd126a0efc1d58933108600f40e986c1125a2dfc5c48143179e09c42ab892f0ea624c42538b95155e2b0434b8857092e128c134868f18c231b42a1838f18aa11fc4258cab18d212fc24885171902214c6538cc10aa61c740218599069e0d6c1fd80a502f21c8433c81f300fe335466e8793090602440dd8b330fee20043fe8cb3197633443be86cb0aba0ff46308c4d07fe215c24b84bf0922145c49a8b45078e23144868895120e360c34f86d10a36147414b8d371a9a356c1d2833d0c7e0dd425b84871aae0f1424542b9912a1a7c15c856109aa1c94257c2cf0e4d0f165ac85fd0c06252219cc88d1102008c1ff83c712560d941e6892d1266029419c81f30cf10ce649980a5067224c449785ad118a19dc1e284af09c6199c2d145cb8e9618522d1c18d09961782271c93911d215f40b044af925e19844748938878b24cc05281a3040d0d96486893c84bf32a465d878d06ca3342011c9130045096e40e825a84431ab444f883c82ef1e940c1402d806600b2095c2cb068e02bc19f4127898612ba04bc347113e23a410d835d09f61bcc095404b92721ab444f88e9081500d628c82430a360abc625402392560f1c01186b31259008e011825f125d008e1e5892b04421ffc49981d302ee24ec1df83cd118a228c2c788a703460684497892d014a0c9c0f980350dea025c0c7868b00621354011804b0e3a177c093888f0b6e18a42fc40978442228c4998177114e0684497892b125a0f2c1e28097079a02940e98327006a1bd40f981a9034624ec2c787ff040a0ad410780d509c613fc324837702421e6449c44e38b96168a0e7c8591271049e32484e2812f06a4358885e806b027405281a903a60f141df83cb079a231449a83ab006a1c3401e80970822144c3608415024e049201ac1a9039e00d415a48a7925624cc0e983cd078e072449648a3925624cc0bb893103420734496483d8af620f244dc5170a35224e16583470ac90886495822112660f1c49680a50cf10886110825f125d0886499822103da24b2110c1f311262234440889512762314110889b126203c433088390319226e49981e71259224e1e381a312560f34499892d014a081a34dc6070c120622314c69b0c52) (ReplayFast.packedGroup 6 0xc430e809d1086104c0338415083a08f40fe81f506ce0a6c18383eb01be0d24068418584b624d407a81cf029a24cc23782cb118a24ac05781d3068e00f4068826f035206ac11286cf05360c9c2b483e50e4a02740c2826084df0b2c499846f08a2243421a426180d2122a12dc93501ea073c499846f059611441cc8383125a18a414d892a829b0b2c2288933046624b405b8629029a1c6c130892a829b24ac130814d0bae15a4102414d926611bc0a641cf9266073c0d08471125a079c2da80a51255075e499838107061dc437e41cf9272073c4868d83125e23a4599820103f20a2c4288b7f171a14e45e182031262129c5ca8ba317722f3c138828919ba01fc6a180f5126632cc6b1849f08e224ac55780a903a61ee44268b890ea62f2c134868f0a8a075c2388451126608cc14c82a3053e0b7449680a50d3e1e3435d86b50455075e6308c6d1906212c2a5892d1582029434b83ef0f022d1424b84bf0922315c6348c7f10a632b465f85530a5a1e4c24182090efa097c28d85190c7a096c69681d684b7354c6aa86bf10821e142ce41cf839e31846268bc3125e2dfc05487b9109a2e243a98bcb04d231546348b33040207e41458851171a14e41018931094e2e545d18bb9179e09c4144867b18da150c5cf880f1096152c557892b126a33746598d63121a360c238892d15821a5c1f78781168a125c15984bf10a612446568517197e154c2968793090608243be825f04e6146c0c9cb5716b218b40c986d084af132c2ef41cf81ea24d44958471039e24b2128c471121a0ada0e7c23308a211d40cfc36b0d3d057e38487070bcd053640e86c7029901fe499807f034224ac238878a80ff03d41d18451125e231403f892d04b617cc49c414d833e1aea03fc93300fe11bc16580f507460e742288935125602bc496887d0c52094412b8225038501fe49780f507461144462892d00fe096c2f9893880ff2b040e78471125a03d41d1839d118a24ac49c893107de163c5a28697126602940e9890d1b06241c4858b33040207e4145885116fe2e3429c8bc304062e545d1892f094e2ee45e78271051207843dc884d17121d4c5e582690d1e31846368543173e3134407884b0a96315463486ff19ba11446598d630932180c49788e912620fbc2c78b45126a00f434b8933014a074c4868d83120e242c599820103f20a2c4288b7f171a14e45e18203172a2e8c2538bb9179e09c414481e10f7221345c48753179609a43478c6118da150c5cf8c4d101e212c2a58c5518d21bfc66e84511966358c27d86090afe2abc1598853195a32fc2a9852d0f26120c2648c9d194e32ec0af85bf029a05443df82b50cd62264286805107e21f8c1aa87c70c42034413d850101fe01fc417826f09cd057e64e892f126213ec34b8933014a074c63084a7172a2dfc0e2815f0a120a041ad877d0d961b946968d3482bf07cc49886090b1e12d43d583770f961f4c427864902be193c3974603837e179c3df818f09a222643c781f30cde130424e81a90a9a0ad421c850d05ca32746558cbf19aa1e4c2418aaf0566214c6538cbb19a21df436586e51a5a34d22f9c7e7033206fc27d858d0f320afc4d1850c87e310640af87c507e20634279c4cb0bc5132615f87e905ce14320e7c471125e24b407a83a308a224cc1b5869f0dfe132449a81cf125a13cc49c41cf9256029449c893303a624d43f389310b1e1ab440881190b5e16fc2de85b7088e06fc0e286990346030c0f985d9039d13ce27d87e708a216343cc82bf13461c5a264c92b08eb24cc052803d0fea1c4c0d486c6841b02d442341cf909e141a07ac4f301ea231449d86f50c0624e207ac92b01ea13cc49d81cf0346083423a8932841b20742df86f5023224e20e7c0f5125613cc0e7893308ea074c057839b0b7e24ec37a81191271073e49784f301ea24cc495893b1262083437a81d3015e073c0f983270b7e046449c41cf925e24c4495892d01ea13cc49984751276083437a858f0be606ac0d4829b126224e447487cd039e13fc32484c90f3117ce49d8933015e111c08c8938899304841bb440f89aa0b7214dc6cf1125083649e88dd099103d6489890d127a11c407a820c841f129c5cb420d926624f449581d30aae24b207ac0f509e61bd449d81191271066644f88111029065614c820e8233227c3df40f5921a24f4238892b01ea1acc49640f5927613cc12d89331256074c2df8931121a24f423886f50fce24bc462858f037e13ec304892d014a072419381a903e603d43e98119035a1eac1bb88f908c619242f9829b05320a7c3588939056a163442c879881eb2ccc10081f9051621445bf8b8d0a722f0c1018b95174624bc49884a717722f3c138828909e6127c49d825b037e02a43dc884d17121d4c5e582690d1e1514486893d126624ac0e985bf125a0294193809d03e611c40e481a902f21a5c560858f168a222c6c186f50fce337465988c51ac61f8410687b506da022455780ab092e12fc2488c5708fe212c2a580f506da0a6c14c872b0d62189c3ff40f598c2103c634841518fe06644298cad197e154c2968793090606543be825f0a3614645ab8b590c5a03d42e7882c90b3268c188482d860a20b23ffc2b5060d03d649680990bf2177c26a84cb01ea063407f87fe908705cc474893882e705cc289840a907b)) (q (ReplayFast.packedGroup 6 0x201426880e904f61c8a022c3ef1266074c052892f11d2227c35687e70c7e130422381f3102a0e14022858d0b3a13a421287af100a134407484450e450a46496890d13ca24ac44f86ad0fce16bc267892f1266074c46280a501460a440d1828d09f613fc16a888b0b7e16f40df8829038a1af40f985db03190b5605187e7113e231440a88190d220e52148c93303a6029444f81c90d8e111c0a88815070a0ada146c92f11d21e6c2bf87b30c1909ee199866f088908f610682c50409030648980c0839f110c28c4181830213aa0a4c1e109190306496892b029224cc49a80c1035606a436783e4818305240e78931125611c411e893303a602bc49a8347007a07f403f881d0b6a054437f87fd0a5e09ec2b381a5125e179c06086490f66143c088828d09d509ee0a4847103fa24340c9425198da071e641841283270b2c2a54149989a23140fe807f1ac611c4599820103f2337448689131b0624cc5e1892b03a6202c128848f18c2064c1c0839d0722350c6968d53038e06840d5892f16fe24c45ca8771094e2e345d1883d17721eec3d2848d0cf60fc46368b89173e1d4c40783c718aa31a44968c4d17862ccc10081f916fe2e345d1892f094e2ee43d2867b001614ec19e8c6d0a86107425283ef0d2e2b0455780ab092e021428b814d029209ea0e3c91312660e0c1c0842113ca074c49a803d03ae1bf40e384c10b7e24b40f987fd01920694297893506b224c4148892e832701fc128892b03fa11c40c9892c85231ff447485e70262032c06e84ff0c921ecc287845d061e0a3608280d083273184599880b091e244c49981d3126a00f45e1890d19ba31342528d63040207e400583ef0d2e02941ac8b4512622e5424683f1171e14e45d1833d0c761e9433d8c6d0a8624bc5bf84a717121d4c5cf83c7101e315420e8c6915822abc5bf8b451b06313449a80ab092e021428b814d082a12fc2a78cd50f26120c104877d19a20524654851f193a114422f4149989a24d4599851b03260522022c0450fd20bc421b4251925a244c0fe8935125624cc2388251035611d2128c91308e224ac499893503fa0fa410680a50d8e0942142c20d0915092e49980af068e074c01e85bf088e07140d480e301ca1b3c39282d5067d08f649980af126a0d1c1258285051a0a4419f82dd047909ee20a827a8a97114421a43e983fa0e044998935041a08141f44523925e2dfc2538560843734b429140d781ae03442948079043515063fe83f88a7f24ec47b86cd09dd146649582eb05e2110435b80d28a07330466a44e98fce207c264c9bd09d112fe6608ca708a2117c64e4005800a2d5a25ac771064d12466a987151aa9122e16282b1030511e65ab85f916b1117e4958353008a033c178843887d324d44958385118a07f41c1847107021bf42df881507d20a4a22ec18d05fe13aa0aac66b0f7e24e2060c0c1017e1d8a00ac013002a0552007c011001e1cda144c53f0511080e1018288867b080c2a0426d867a09b220ec84b0a9510564258cac8827212c655423f847e21420fcc1f910a109c65e8827087e32d8c42643eb88b624ec47c845d1261077e11681de87cb11bc44943978dba24f21adc731126907360d081cc86b3155c499434f819619ca061c0c101850c960ee86688147181c3b0402d814600b202bc4d500ad0496289812484bf097c32d420d82a2083216bc5e712710ace28a85c6853f1b8424841fd922607f214dc779127503d607a861084d311e4134428b9272227c356840a84f732a42a78cc1069d09ce0df83270a2a1eaa137c497035e0eca130c7fd100d096e3f58353083108f616b82d504771dc40e142259266079c0d085b4839f24cc23781ce83fb243403f892b125a24f4112893b1266074c2ab89310b1e23dc46286cd03f90896238893c83fb13bc49c40ed8e0e03b20e7c1a11055061e281829c808301040c541858f7221320a6cc8110a504ae237812a80ff244c03f414996fe24bc28d824318ea31dc406874b0cad03d61078bb480ff01fc486893c8153035411d40959582078203fc933039e11bc03f81a1105624b203fc933039e11bc49580af00fe061c0a4407f81ea073c0a68c61166608040fc828b10a22dfc5c685391786080c4978931094e2e545d18bb9179e09c41448185093e151c05487b9109a2e243a98bcb04d21a3c6368c831096152c499892b08de0b2c03f8d4308a232cc04a81fd072e354c11281a9035624b45608697053602ac625849718aa12fc634849118fe145c429851b195a097c65f85530a5a0a74241855b121a08f2112c93308de243421a41fd925e03d40e7814d030a02545e18b7f01521ee44268b890ea62f2c134892b172a24c446281fd121a11446b1822506ce24b2112c2cb126610e46c181ab03522d146308b33040207e41458851171a14e45e18203094e2e8c5dc8bcf04e20a2424f85470d1e31b4641884b0a962abc495846f1966016418882e5193a32ac65f8553125a2b0434b829b0156312c24b8c55097e31a42488c7f0a2e214c28d852d0a3a097c14e848304120a541128358847b358c6c186db1ab6352c6968718844b0c9437341fd926602bc376846f0596114421a844708be227c49c4095926624ac0e980af08de0b2c22888c5070a0e641c083831272227c35688e908aa102c2df84470a26070c19381ab012a) (q (ReplayFast.packedGroup 6 0x24c456081e1091a0fc45c4867f0cde24bc2538b9503f22e345d18bb9001614ec3d282891ac61da46c1875f1276163c6a08c610dfe24e46968339081220443df8c4d096e0e341b241d780a224ec461815b039e24c449d81e9125e1dac3b384d105ad065e499819703e624b40b5892a832f065c1f08933039e056c028893b118624c40f4892b0f06144c268876b01b60ed40d3419782ba11c40cb4103926224ec2c780f10936040c283419780a224ec461815b126a065c0e7876b0ece014449d88c31262056c496892f126624ac052867903e607a426882d6832f066449c416b814a19e20aec1cf0ed224f20adc1cf0b7a16dc06d40b3926606ac05985b4821f318424f889a8207047c0ae40eb8e8e1d22028c91300a102a61c2829680a303ac23880510346073c07588d70eda040c499811b118a1d7c3b381bf08a205ac21a8195070a20543eb87d10cd602a4149892a815324e4498892f037e1bfc2f384d1100e0764399815b0a22043c05486d3048208da0cac2b9086905ae4d3846d086903ae0e78769127901465e18b3304022d145a6880b091a0fc44988b9503f22e3c5d1863b0f4a03ac626867b125624d401e81cf126609943b6800b0a720a240e988c50ebe1d9c3b58769037e360c2288197070a0e641ce89a707220e0c1c088151a86358c6a989391a5a10843ec84710cd6093c0288cdd0912075c63082b1193a05ac1618021078e1b9c0ca419784ca11c413281cf126603ac49a892b041203ac0e782650eda11443b48933086a10e421188c5127224bc3b3876b037e1bfc3af892b126a00f4499893104d6241c3eb87d109a207644038733021e056c11b85d90976106c0ff83730cda02a42c78613109e19bc2828325095a1392075c26508e2073c46287670ed606fc0758385134e0a5a075c0eb04ca24ac49981cf041224c40e78265125603ac13487670ed606fc37688c5032e24e2104c29905460b7410741978c4a13443eb87d109561c4439940eb84ca11c4075419587661842075c0eb0fb2073a075c1cf0ed61d9c46280eb070a269c49c81bf08a903ae5998201168a2d34405848d07e224c45ca81f9171e2e8c31d800b0a722f0c3d28289189619ec24f854504ca073c3af84510ed2360c3b5876719ba1db44958933087210d44978b7f17121d4c1e38c5508fe107413489391ac624bc211849f08a232cc3f38c4b178624cc35680eb049e1cf40ca822d18c231a43458415197e154c2968793090608243be825f0a36145c0cb892d0766143423c82e505b509a63b58767037e1da43b6893303a60f2c1e6872710ba20f40c782dd03e6036c26a832a84cb073c3b4893c841f1db43b4820e849f188c135420f88a210d442e81ab0352093a0fdc1f30f9e16d20facb890ea5057623e815d0b6206320e7c0270ff1065e5ca8523126105de0ee81c482d7313449a8c610f4a19ec63682c30a860f1c1c78611094618b41d940ab8156125a089c5c90996044a0abc0030c02065a07dc08101f5028613280a0818302944964027804e24e2050c933040a207204ec83b041e09a2034c2710511016e06a879d062101163198163075d009e022802707fe008a02bccd105390126452886309a5010e3478c6c804f0114013892b122624cc0e6892c804f244c01340319262160c32380c0804f0124497892b0086011423880231266054c40e81ab0352158c37d809d015e074c1fe84af038600c426d80a101ae01a401381f500ae016c0fd4049808a0124011414f856a1372071c41f02ed028601884db01c6035a024c92f126224ac021804508e205ac1fe86eb134e23a4356840102a6055c0a783c90b7e24cc33a860507f21504240836d03ba24b422882b5095e060c05080830d3e017c06a8911086a142c02482e50db213a42ce8329099601820b5c913008a0f2c0e78045008624c4497892b1266074c37587e70d5a11c4274858d0b420efc44f830f0c7e20640b585130f0d0d763d985c2869b0c1430d84cb0c5d073e4958933008a0fec1f989a708e2114415f892d121a02940e7850a861f24cc2f3818f095e19640e142d586e2252445284d8855b27041bb42ab8af215c40c44291828213c2089c1130bc50a362ba840a8087010c0224285892603d2136c6830afe077403c80cc84ab1b040c5424b84da0952093c93b0b1e14fa022c913008903061bb89c10b65025e2fa85f7129101162388045126224b44998225014a24aa022c0c100fe2314238804512560a144968933125e028c47481ab0346074c05786ad113e1f7c3ea87cd0fba241c485863f01ae025c44f86ad0c7e24bc3a188e91266074c05782ab0496044440a879b0afe049c212409789c20a34088834506ba025c3d885db0cde0cca142c92b008a03040fe8471103a16fc44f88c50dea0d3444b83850325049e09382fe82070e841ce8434820326a421b4045818207f403f8471052224b4238807f03fa030448689e5125624bc474893303a6227c35687e70c7e242c48388c507de029402281a901ae040c08082d50b7e16f40e281f30bb60c3c156879b05fe0a142e8430f926602940e981c503e6176c2c6839304d61744000820d03850b5649981a3125e23a40e9889f0d5a1f9c31f88c5102a0e1416a835308be0ab4225842b0f3615fc3c882ff07ee174216ac8e90d5a227c2c6859d09d210943d787b10fce) (ReplayFast.packedGroup 6 0x3f64988b95094e11f203bc0fd00ee03621ffc00b171e14e215ec2bd08890a7e46283ff0bb9057e23b815e821f043c49a415f82be0a7a26dc33307c61ce2169c76905a50ae6474887084ab24dc15f82b8843308641f0825489a7216c49e442b88561cba1a6c6eb0699133e49784ff10d5006e5ab8b59003618040dd44c98a421a2a25fc729127512de2dc8044896b1dd4374893c834f06242b981a6829b1a2c0a684a10a2d12be1b582b4895b204422c44ab91b6040218fc305063e22fc265858a895307e4405853484ff166c199827e827304e42c781fd8f2e07f2234c80313961c0221eccc70f7a33221f3c153073505b6102846d08cd05065a284bd083504ee18787a48053050409d85e2804b0094014816c856f108c46d843c83ab215c24b41bd8bfa1792008c017002224f41c082b68307075423483e7037901d615f8183040a01d2251c5430a8a1284636449b88a212a2246cb7f061d0dd64058185122601f215ac183056a0dd2245c80b09191226376834c878f11d449b41f592721aa443383ae80fb24cc5e181f5078d01b6036807d0621106e5a6875484e31e9413881f517810ebe20d89388613022428a892d06d60c221adc93504b20d6a03cc937075e1fac03c44818fde24e223fc9370ebe0eba23ecba3177111d649e8451057e10e2232c86f10ea252222fc93d057e0a5a22ec5830aed116e499892b014a24b2153c93d03420a9a1c5c38b1279114e49e82cd086a24c42c782de889f24f42288378889724f416689a106f11116114856a886f19ac1f088148857042439c4427831a17642878642854f24f4229837885070a9c141441f9162226440a441b89a6272426c413791521312099c133026d0bde49b807705ed04de09b8460834f16a40d341b9810a06de0dc81b68507086414143fd92760ff41be822e87ef0afc1918312871711441c5411f8a0e047c24d429389620a4a0dbc4a70cae24c400181b7031507b649c88110eb506d62f784c30bc502ee3ae85ff036902e60f981ed0c55002605d80b907ee00220fac1a1125e2dfc0fa43db83e619d40e2433b92620fac22883db09e903c6498833b0a1e23dc2c7863901e206342b686c510c10c5e22882bf062d034e1a280d2882324f4102810082bb24d43f3815c8803035433e43f9927215f4450816080f3139c03c80ce840f24cc3b8820687e707cc0f6859487d31df418e8cd087cb068c39642bb85761a4a080c93d0202109a1e6c23306d60c4a1e5c5ad01fd0b7e1f5845109dd034e49582df01a6062a1e4c69712590d0e1b38342847f08fc5ab81f904022ccc4c08b58877f24ec22d88fa847324ac01f82388083010449641e983d224da16ac2d51271027604e892e8483090449b419d833a24ca07ac6df01e907fe4f581fe844323a411043b3917a20ca07bc81301ed0ca60a9832881530df405442b38eca0aca024c0491271064e0c9893c8753193449b43a7918a10421bcc93d06f210d21cec77312610ab649882ad0a0d013e167804e84cb099449b439984c61fb200dc01b00321b9a1cac021003a1b9a1c8c5ad08b10e3601f80ce86f713a449b437386660f8c18f432d87d611920dac8b30369070607e8526833b079c0ce81c0864b134445e832c86370f8413f42f786360bda03ac0750e3d088e1f0866684231e8c0c140ff90220c9207bc6a301ed01ce1088222807324ac01c80ff01a10106039804106b90dbe669877c86cb24ac36082df0a51034e03b80d286bb18dc49640fb925a03f407d40158106005209ec123027a06321a5c9350d5a0cae49a889f06dd0a5e49e84510ace10e20f7c2970eae07ba027c387009d0ca62df83259172205218cc933084216d40d5830c861f2e2436a8ba50c750c3649981d30969020600e801901020c8c1864127927622fc09342f58ffa1bfc366872e83a324ac0e8852884ef0af4116850c80b308cc02c40f5901614d45a68755171609dc07a892e813b11dc04e429f972e0a7a16ec92d15821a5c371410f9896043a145c38505150b5e49b876b0b190b0e1a5892a85730c8c17a42a387c21aba14ec6f30186062210dc21b1ab10a662c983e107ad09461288938852f18843ac81ee852724d4454815c850b24d437683a884d30e3c2a641e983d20112123c247031109963af88df0f62193212fc5a712690946474893911521fc2123c9350dee091a127c75f06b909061c982ff099108de27f84e6841f0dec49a42098ef6354a0ffc319084907f649d8451074d07a649a89e70ed6036c1ef82468013113c00441e586c60cfa0eccb7f17120a1449741cf8cf60942011c913004501fe2b789308047073c238802280a324ac55781e4804724c4497805100460ffc03f41d7834616d20e7c05112561acc496407f927a1a143b4807e8047008c238892b00a21acc49640a184ce02820cbcc830839008e49e87690045057e04284a7125d008e01181fc82ab127c626411b8bb213fc2804051839e01443b48471127901460aa893100a218144974051926224bc02881cf02aa046c3b381bf0c0e036c0d18931126624ec461858f09a224b42ee81f30b6a0294495415d8f2a133a0adc6ad0e45025604a848c82ab244c0ae8471039e05543ec8cdc82ab24c40eb892f1786065c0e7876b02b6014449d88c303b224e40cc815f02aa0a4c49541d996fe2ccc1008b45169a))))) (q (q (q (ReplayFast.packedGroup 6 0x3840dc454d892a148c65d44ef810a1254274c17109de02ec274453d8a3605540a64537871a055421345318826138427785550ab60eec1258379085e20dc3c980bb02e205542914525863a069a27ac51f0a7913be18e81b6889b09a422644e98aaa082a25bc55b096d082e2ad820a80af1c140e3861f04f2156c1dd824b06f210bc41b80571976244c0b88bc30c29113620981c70c3e1e4c241859902e232ec3bf860f0abe0eec125837909ea126a212c2bf0899082e1dd8793049620dc217837882bf32ec2128793106e14fc1dd824b06f210bc24d84910aa6190204ec09d02be315c105419181ea06440a044dd891e11dc27743a59aba0e9224dcd5d0a61121e6ae848688d7356c1d2442f9ab614c220ecd350a49104e62b84dc8777358c1dd438f871e104a0cbc1970a99105620e854c834f10742a74143834e050a0a6c14d0829109e0a68ca8871b1a2c6544383871a24aa01ac035085d0db63028426868726ac29b400988d60022191c46d0ab907ee33a81fa85c713a40ea40b1816224f2144c289088900260f88008829f1d4431040b7816e0c8a080c37d08a20afc12984d281070afc22781010706159c0a782e301050c8e3678342861711441b6849b06460dac185872e87df24dc47488088437350c69b8d471aba086c1f74459871611622b0c46d071515761be82a28aaf067c10687128747021c0c28c4c81a7354c6aa865301a50a8e12682a287430e8c1d0850c8aa719443bf404d809a24b224ec2c9093a19bc2f2455199660c7430f4271996609c22a5c31d00ad15160d38b9e879b24ec45c81028107114404183cc839f16940e745438ace113a2a0c9310a1e19241ce442791ee163c33a8426830f2dfc187410799660c740c34047925a1c841af81e3020e011a1f4c51f07d102ee18e8502816b229405d404d816a013202ac1f300a909be010826e899313246534469917a16b4234442f98c210bc121453f8882157c2048d42828303d40a0436f86de243449e453b847e03f21a8c92d15821a5c1a84537870e0e2429b8932896f20dc6b184b68a731b2434d45378842070a1e5c8a107950a8627c82a08a6b1f9419042418ebe0902298cd630a6114ce6ad848684eb24e440c827487df121c1f744f59a5a19021f7c3a50a650cfe1a386cf067d0dbe48983ef12590a960c784d284230a941084331993e24dc3bf836f198e3324328851d066213d408741918322106a299c379049514b665d852d02e112de1dd8d5b049614c41bc443d9a6a10f2222cc610a8e0554254429599a20a521f8cb4d07e1110638c855c887b1c646a644259982335a209ccbf0aa10f7665f8cd68017002c29d43bd801614e21ddcd830a650e966c183a486f3360c1ee426386f224e20a7c00d029d056e37a815a81630afc220400981620022017c263005d0d460d38444857b092415e428d882614ba0d3c1a706a1073e2dc8686836f0e3c2a740d3877621e41de81b6812b02542f640a790921cd200fcc4b126a318424f81ce803b24d449c82d7126e1ab447487e7113e109414684b68033007c00e80191256029c06942c9859210f404b85fa8a5f318402184e082e720fc0b944c998ae31a4264442f82aa18c2010c021003e10ba296c0c5018e0a02070c0dd01c20a02270c1c702aa021a246c4e1126909c649b8c9f063a20c20fcc1f9091a09c217dc2bf06460bea0adc89f0fce056a084c7450a5903be08480ee86f31a742c24161870a205c1bc413d89e2058409e452d8f6a0622293c5090311148e0a68ca689df2d342774521818e032c25941338266048c0c6451b8d1610520dbc6d1036d104e0218412810f315426e80868a172dfc2f6428d927223a43b580db084a0a32226c93d08a20df4285431b85fa0f5a160c31b126906de0db82c08827071c35c841287271d7c1c942f5916e0bd2220c44d088210e2266c0fd17020c3a24bcc55092d015626a8054826f04dc49c43c7884623a446d83c6898306ac36b449598ae1252077c0ef09990a0e141893487ff0ffc2f6810d000912ae21184aa839724cc0e5897f098112866a988771aa901662288058885f10bc3bb4141834e0504599448f968a123a043c1c708261284634404d925a013404341dd83ba198c1d6402f82ce00ba28cc769096a0e2a28bc57d1271144649b80db0831069e0d3875507e21fcc2454459886a24e41c2845889eb021437385ec89df06443aa44e9832217b2273c22300ca1c3202ac0550bb90a4e1498934833f1144119819e86db0db43fe849a81d703ac2ec44e18d5a1f9c270434d8ffa0d32272c6ff0d19123e23b8b4d07e205045998148827714dc09d41d9891e07e429c80fd03b1104e6428412882b321420a441d990a1072251c68f094513763478c6e895319ec25144978cf631ba11fc23f1719124e11f8b8e801708fc00541f983f22e3a247c1f9001511163c0849287ff1e0424b43518f022e2a0d3c80b091d03d64058534813f1a6c0d34009813e002204ec0f5013902864cc80a085730ae449b41c1838224aa19dc457067505ae0b5893283070d440c142b38c120aca07bc6f10ede03da09dc53902750f9e0e983e683c312a45e183ff171e080c3d28b7f061d07663d28202827704ec1014185917a1152034cb33040207e40f0818507fe2abc3c081d9088a01a223bc1e10a6911165c78b8b0285) (ReplayFast.packedGroup 6 0xdbc22e886f10ea160c49a85ad03a6243449e890b120e244c37a88a908e2116c08e8047127224c4486803f126a16b449e809f0309047645e867707660d5c0f983db08ca136c19981cb0606059c1ea84c10fca035410b81ab0421045e49b82d711d21f9c246829301b60a7414583a901aa05d42328357118a11441d840ab830a24d204fc5eb0b0e117443d83fc807f0dbc22e85830b5a242c48389350dea2214413882506ae119449687e503fe0cac10782d70c1200fc0b7874d04da045408b8688808f243449a89390afa11c4023809f048e24344898471115206d41d9404786de011c45e8935121a24f437a8939115215f42388931014611a40bb8155076602ac1a6812706fa109422783c70bd2068c0f4854104d61ea413040ab86de24d449c88a902aa0ecc37a8931014605dc234890d127a242c483857d08e20afc08e836f126a24e437a890d008e24c4051817702aa34b466e8c61093e312c4898bc3168a129c5ca800b067a151c18e8cb30afa012c64f82690aaa24f445483b308e210244968ac10d2e029424784dd099a1e9400f85510f2611040fc865502e232ec3bf843d08d6092c1bc85331aae1074138810f16fe02ac042411d92760df41c58425078e068c2f483f909e207a409e818d0bb209ac3328501096216ac08e87cb073a05ec14241f9891e14ea0aac939126a1bd41b78931014605dc023890b121a244c238888d064220446a1893b070a318449a849f18962f0c5a28931094e2e54005833d0a8e1bd4051817708d224f42be8cdd19660c7422783c71a5a068c07a814103f201f438281550caa155428d85510f2620dc29f83bb04960de42178d531aaa128410486bf10f2209c09182a10a6a07fa023c90d126a24e42be8471008e027c1238939121a011c238809f042624d42d68184848f012c49b4213921a244c238893d0342115c038844b057e0e5c1e980ad03a60e6a0dac93d0342115c038844b057e0e5c1e980ad03a60e6a04fc9350dea0e14408881b12760a9c0bb40478b5a24d449c8047030a24d40238939122624c44968471121a1bd40518177127a027c0da893b06fa0f1c18a893c83d30fe415041b5814a24c42d688a90afa0db41098399031905de49a88a9126e23a43f386ad03d1027e02385ad1272091c49680a5008e24c4486893d0b5a244c49a8939115215f42388139062a108c212893b0426027c49c857d126a22a402384710dea2434444893d122624c449683150846109449d890b120e0dbc2d6813906ae238435184d905aa160439f820e813f027c1b785ad111224c4486893d125a02944898471036a12bc0c6409f813e1a6c1cc893d057e24c40c685d90a1213e42828377065a07cc1e9817709f90e6605c8678862b02943ad80f3009e05941cc81c2854306342ec82a0848f061449a40479896244c5e1836f168a24c42538b9500160cf449c80a3121a24d44548471111a20644968ac1014a123c26e84cd0f4a12a40238321126e23a4356875f048d011e4088d4312760e1449a86f51152312c66e8d2d07be24f4496800906d61144659844f063a11d415f807d08861c5c02c82e5062a011c64f8269010e082a1efc937003a12c40ae432186de24e4408893b070a0f7c1e389310c12242c48389350dea15f428584c3126a22a42be86a90d2a13143f2887310da18841908460898711a40c643df9a5a2b0449c8819111a221449884a7172a244c5e1836f0b5a243449a84710bce12c40da83cf09860f7a285c9310c12192427c85008987123c5e187b716fe17520dac5ef036a130c44343df99ba312c49a86f51152057464f8b451582137424784cd0f4a021c5ca800b067a12a40db855503a624b405288111a8612f455782dd0f0a06ec2ad83bb04960de421788370f2602ec291850b0109091e1ef8246841715542a8820a8b0b074c0a9846707b6176a1c9c7e707250f7e49a87e704be1f6c15983de848f24d43f382ff048e1f9c27d879a86db24c428780dd018a163c47b836d125a1eac0b54579831a1aa40ac84c50d3a05a41fe83408a7701f4233424f91d21f9c356824e89e72f0c3d28b7f0a7511c6238890d1279008628d8021029903ee16484f30809015607d805501f109ce2df827283af24b449888f70b1e143c2a087ab03ad12be49886490272054c0e9846707b6068c0d581a906ee047c12e808907d624b42dd84ae8aef19dc0f9857682c724d40b1837a88f71fec1ed43578cde0d5a1f2ccb3063a11ea0cec1710042148a026c92d014a01340ce41eb925a24c4324850f0a8207ac1f2457782d624b20b2c16702ca01d2271c0a512590cc649a849f193e138c198457590d211722a6c0850a990556630804302a909be264817104de0212177c2ef00450ef624983bc8323064424944dd89ba124a2b9cd570496121c1bc419799660c740aa82af032d152e28f80bb0a95113604380839a5a06dc2264013841a08f416285430106004c3c4404d83ce01320aacc61082a065c0aa86548a7b31842cc853c8ae332ec14a81070aa515be3c98cbb0efe154a2aecc9f0a61154e220843d0aa506e66a081b88a9f156c3c9855c889b15542a7428998c20a2424f844c8ad324e469684090882157641b8553877610bc1bc89150495148e24a85228a9f187c3c981b88993318426444b78ace064a0dcc9391a5a102425b40218042)) (q (ReplayFast.packedGroup 6 0x23841e384290d4610941cf81a301fe06fc2e685cf0c6a0c241b94037927224d4408801f10d2088464f836f1262161c6258b45094e2e54005891317860cf401f8b33040218b420d8493099a1e9425485830af632cc486889f08e22dfc2ea87b7010e136406580c7102222e425f8d4110d2088464f831d113e33740798083127a0afc0d8852108460cb412a83c1006d048649d845b07b60eb40d181210af6222444a888d06fa17941e382908243055464f88e90fce1ab4145857f0c7e011206dc93711d21f9c356834b126e24d437a801d009613142de80e7110a00a2022c47505d6044200fc36f168a24c42538b950016244c5e18939121a24d444f86f5007e2ccc2388cdd003e24dc16b88e90fce1ab412f8045080a12d43b381bf0282064424584cd01b6054c07f893b1a8634b44968b7f19663274625833d0f4a12a41348555127a114449a89370d5a23a42ea87b7010e187c3c988370abe0eec1258379085e006c35f85ed05b6021438b828881b7007c49b89350fce1bd449c889f04be10146598c9d18960dbc5a28931094e2e54005891317860cf435680a311d2011406d8191028213343d284a904d200fc1a580e7031e0b5c3b381bf096a24340e9847119ba025449d8d430242243449e893b08a212d449a89370d5a1f9c474889f0dea11c44468519040a08b40e782db0a1a24b2090cd2d0aaa0484052892c824324f4228893711d2327465983ad03860dd411680870c3e1e4c41b855f0776092c1bc842f0d7e24b416d850c812b0dbc23d8612803f32cc625836f168a24c42538b950016244c5e1833d121a24d449c889f007e2ccc2388cdd063a048464f801f0b7e054c0a880ff1276350c6968b7f047e03f43d284a904d215540b780870aa21e4c41b855f0776092c1bc842f0936006c320877f1976148c042848b0bd9007e0908c9f121a244c5e1893106de24e40518935113e1bd42538b95007e074c2388c4b19ba2d1400f813d1a5a2dfc11f80fd0f4a055408c881103ea05cc49c89350d461aa4238890d16fe34b400f8121193e244c37a8931007e074c1b781190b7a06fc34d812f012905ce2de83af108a21240b980a5125905ce498858f08e224d41ed83ad0346025428382ab0bb21f242d2416f927a0dd43db85430baa005455f848e82ab34b418e8cb300162f0c19e84a904d2155449e8b7f1666350c22d83ad06ea021c2a88793106e157c1dd824b06f210bc24d801b0c821dfc65d8523010a17b40a48ac0812b102466e831d1966312c5a28931094e2e540058bc3067a08fc07e87a5095209a42aa893d16660f6c1d68375010e15443c985530efe32ec291808502aa142423c809482ab24c42c78b95168a0ddc3248479091617b209ec01f0242327c18e890d1966312c1b78b451262129c5ca800b12262f0c19e803f03a611c466e893b1a8201fc0528abf091e137426687a50952020c04387b716fe1752097c0a5125901fe6a0893b1262129c5ca800b17860cf449e84f3075a12a41ba844c803f048464f831d121a24f415f8cb318960dbc5a28931094e2e54005891317860cf449c803f03a62ccc2388cdd1112225400f842508a20e2c6968b7f03520dd40d5823f01fa1e94254808704d215442aa8793027a243449e82bf08e20e2c0d1837d078e223444a890b122624d444f893103a60dbc2c7807f106a208c0978845125a17640528702827b350c22d883707b6157c0aa80e305c21c5c496401f911a22540908c9f063a243449e8cb318960dbc5a28931094e2e54005891317860cf44858935007e2ccc49c847119ba24ec6a0840900fe04f46308141093e151c24984cd125a2b0413487a5014a05240fc801f16fe19542a883310f26183c241855f08d634b4320857282ab350c64f8cb3189624d466e8b4518c2127c32a817119761dfc320821b074a09c4125810f06f202142438d570036122c2f640e38272038c12e840f0bb904f649e8935113e24c41b783af03ea02e4097c935113e1bd431585a50cde160205cc18d095e1fea03fc8951262028c48981d308e21aa4351892d014a05ac05c83f307b6045c0c685d909a2149c03f4121921a24e44898935113e1bd401f84710fce1ab431f81211216241c49a89310dea24e444f848d007e1f9c356863f11d2243449e891303a611c41b78889112a22340a981730e7e0ebc09e893b08b6109417582f1019d048602485bf02a203fc49d845b127a0afc0e98121070205542084121927a114415f8155087101264858907126a24c437a889f091a07bc3f386ad0c7e097c1a588e9121a24f4051891303a611c40b786ad0fce23a449880a3113e1bd408c88110b1e012424084b30b7a05cc27f80db0f36048425c866f0bfa0ddc30b812e82df116c1ed83ad034606ac0b782eb05e20e0a0b7c93b126a1f9c23a845f070a063c34380db09fe1e6c09087c1047213dc25d8417077d055617582f1019d04f62c783710cde06f208ec9350dd624dc35687e711d224c402285a5091a12d4338846305b613fc15c81210676143425a893106ee01fc2c4893b01b60df411682a4822f11c40d1865f08cd027e3bf85ed0a99011e49a87e70d5a073a01fc4711226243449e81d3007e0d64496403f86de011c2f5890d127a16b44858907126a1bd449c88a90afa24c42c1845d0146161c43d893b022e24e40238931007e) (q (ReplayFast.packedGroup 6 0x24f42368457057e01c400f4061927a000c025893708da01840718939127a000c04b846d00a1025e05a83870712108404b40b5927222a440881f5126215d42d682bd0169038e49d837d0545036e0168074816b24c4236836f03a6054c05c84c71079029e10284c10059025e06b892c80c30dbc498804b126e029c22d893d12760df445e84690b5a24e4001851708da113c0808097078e094c0d5816704b2003c26a89391152074c14c83db053e17842e281330246056403040a786de22f449884690b5a24e4454893d0006012c49b851708da163c49685751022029c05281f5065e17640e9803d02a6045c1ed82f90462171427e40a7927a0df449c88a90006145c23688bf1022040423a83c7001e091426b84d50e1e029a025c93d009611b405a404b809624f4001825112760c8c1b7892d014a24f42368931127215f44748251120e16b445e846912721ab445484c508ce15dc0d1843f0cc215e40c6880102b221b443984da8097000c1f0803d046a144c446804a81af08340b6405580aa24b2063cc9d010e195464e89370c3e0f742968404816b24b40e98358812f068c305893d057e1582023cac1091e2d1416e85450d420f1201fc8bf0dd62424498858f0c0a19d41f582df090a047c2d986c30c9619140c6831f07c6218c05a4003800624344898471127a074c1ac892c800f2434003401f927a06841f380ad072d001e49e81cd1259000e0e98939126a24c437a889f120e242c00f8007126a11c449c803f1226243449e801f00a2350c49d8c4b06de2d1449884a7172a002c5e1833d1666080402383f1092613343d284a9113e337400186530c5a15ec1e287b7092e01145bf85ed010a12540a685251a5a15542ad83bb04960de421788370f2602ec2918427193e043c47486ad0516165c23a82ef045d001e49b826511d21f9c356848d049e1d7c23f863f03de14ac0b184e30f5a035c2bd8583012e137c232866f0062186400381051259014644f81d310220ca401b4045927a24c42c2845a800724d449c801f000603141e7836f12262f0c238890d007e01440a885bf113e054c07f893b16fe116c6a181d31a5a0112023cb450915011649a824f193e0f240628c4b168a24c42538b9500160cf411f80fd0f4a12a45998cdd02de021c0db855501b5000e4898bc306de2d1401f8051127216fc49a889f02a603fc5bf823f01fa1e9422d8d431262129c5ca81d31666000c69680470006244c4868051127216fc49a889f02a603fc49d845b008a007a023cc9f008e1edc0a085d480070dbc5a28931094e2e544898bc308e2243401f805102a224e42df8935113e054c07f893b16fe08fc07e87a51a861aa4356818d08f234b46258b4500162f0c19e84a90006327c5998b7f02de02ac04380c680a3007c625836f168a24c42538b950016244c5e1833d121a24f449c803f03a62ccc238893519ba00dc6a1845b09e60eb4254837516fe34b402880c50792093c1e78c9f010e06dc2aa80db127224c4489890d127a11c449a81d3003e00dc22d83ad0346038c02883db0c920ab449d85c11216241c44f8889111a0ebc1be88f10c92143c0d180a30dea04e43d387a90f3e0f1c13083410df204241358115080e051c275405181c634b4489890d127a11c401f836f126a24e40e9801f006e116c5bf83ad06ea2d1449884a7172a13cc1ed8d4312762ccc028890d127a24d444f86f511122254446834d12760df449a83fd02720f1c13180ef0bb901460238045193d011e1408c4b168a002c4898bc3067a12a44868935113e1bd42388cdd010e011c31e85a506aa24b40e0848b092217b427740478502312c66e86bf09d212540428aaf158201441ff4045926a227c37a81d311d21f9c3af80470c1a18fc3cd83850089011e49a889f0dea23a402340e39a5a244c486893d08e200fc1b789351272074c00f803708b62dfc1d6837518962d1449884a7172a002c5e1833d09e612a46a18b3319ba1aa43568c9f010e03c4486893d08e2244c0e989351272007c01b845b075a24c41ed893b121a24f41be889511121a8c07981ab0352068c48586f512620dbc07183c7069a1ff428786490b8223c43d4879f064a0d04135873f0e82101c27c818081e303c406283c9079e06dc2aa80da81e3327c5a2818d08f2000c05580c681b7312c66e8b45155e122c06d80850a4602ec3c988370abe0eec1258379085e126c00d81bb0c821e141f48abf0485036e1718ac0813f187c3c988370abe0eec1258379085e126c00d809f0c81031e66e80bb0f2620dc64f8c4b063a06dc2aa855f0776092c1bc842f09360d7c320810d07d22b0455782428157312c2918085091617b201bc93106de22e4408858f01ee23dc49680a5039209cc1ed81a301e1007e49a8939113e0dbc00f857b01b6312c1b78b451262129c5ca800b12262f0c19e803f1666080400f862d0836124c26687a5095224e43298cb3121a24f449a889f08e2337418e80370b7e054c07f893b1a8611440558d2d02c22dfc1ba8497091617b40428495082a0084105403792262f0c1b78b45007e2ccc100801f0c5a106c24984cd0f4a24c42c189390af6243449e8935113e1bd42538b9503a611c46258cdd0242243449e82bf003e242c48389351272227c37a893108e20dbc45c88110b0e21a42fb85f5006e114429083af0846) (ReplayFast.packedGroup 6 0x4dc31285ab096213443eb815b0052215200fcc9d126e148c04f801f02bd00be00388bd0dfe16b42568938805b0294106823a802324b42388010804f15542a74025926e24e4696839111d220dc2af83bb04960de42178d550ca61afc41382ff046d008e63086551a8624ec0ce85030f2620dc2af83bb04960de4217849b01a613d2008c0231276029449b893d08a20dbc45e86ff0b5a00dc22c801105a2081a011c0070b5a22f437f84ad1271003e059830c800f24f42368023070e0e24210800707ce24c2003c93d00460e1c1c484210006001c06b892c800f009449e802306fa24ec1c38389070a001c00183d107a60f0401386ff06de242c45f858f1272000c28b85ad114224b41ab890700ea00cc007835b09aa03cc2f1817d0be209fc2ac402784461e0c032803b1259009649e8023070e0e24210846d004a0f9c4984025927a008c49c893711d20df449d838707121084236800306de163c013893d00460e1c0228024804f074c01e83e102a60d0c37e870d07b61c7400781a30a2622e426a82e90bbe180408d85f8804b0dbc49e802306fa24ec49c85750b1e24dc1c3838908420e1423688bf08d20f4c01b832f03ba133a011c003127a001c012802302a6074c27383e1007a1c7401d892c8047009449e846d004624c40d0844a8047000c01280271276008c49e82c508da113c053892c8047008c1b785ad000e009422d893d0dfe22f423480030a2e0d4c236836f03a600f41f0815308ce16141ed81a3035206ac17e827d058208542e58725031a176426a82f909fa17142f04027927a009423680270342112a013c025004624f4013893910220dbc2c788b9125a23dc236800308d2049c340856d058a05940f54027927a11b400182f509aa003c49c8101024d0096012893d004e24c423682cd059e0b4436b804c8057148c2814027804a008c001893d08da24e41518126804b24f423680251262068416682cf05a21b5c39681e71259009601189370ebe24f4236800306de030401281d3007a0f840a984670b0a19e427382350e3a06a40d580670636009c04c80f312720494474812900f2066c0ab82fe804b0dbc0608937127a11b401b84668047001c49e846d00060094126802306a60afc15e80b1005e000c011893d004a0af40158165125900ae1b78003004a008c015893d08da0afc1668931057a24e440888b90b5a04e40168101040a134c3968453056e0fac0f981ed079a0cd40a584d10d3500be49d845b03fa0ff4119844f0202114403184c1006600bc353828305f6062c04783d900a60d841b481d08047000c012824d127a11b449b804b007a0f840a98323046a0f5c49d8513009e054c23681d300c20dbc001846d02a609341f083d7127223a4191893b007a08d42898811058e074c0d0802301e612041a78883017211ec3154061839224b2027c9310342115c16982d9004e03cc44084808097000c49e846d004a012c151893a809724dc012893d12722284474857d090203cc0278045800624b405280d6805b00b44964025800e24f40018025008a24f42368025057e0b34498800700060dbc37f85ad117a24e4025858f125a242c408806106ae05941e183d5042a15ac48383ab01aa077c1b887f70e9e0d02030c007004a24f423682bf059a24c42d680b1000624b4052846d007a0f840c1817902d6119c1f981f1035206ac26a831b05fa024410a87248097001c012893d08da000c1a9893b08b6109408082590066074c38582ed019d01160e9803d07c2054c273871d125a00ee0a983e1007a074c1a9846d014a072403b81a903560bf401d4025927a00940e6892c804b00940a981d3127a11b402281c91259011600183e1007a08d42898153126e24e4474846d035206ac18d802301e62234440840a804b24f4236802503420b3416782d10dae1cb40f3892c804b24e42be893711d20dbc49886ff120e16b423488a1127a11b40e981530aee00940e4892c806f24e4474857d114209d423488bd0b5a241c37f81a3004a17ac2c1874d0bc613ec2a440259272068c21f8661031a1aac0ac84c502d221cc43683e30681007e0658404801b090449b40078dea000c025801f004a003449e83231276001c0a981d308da00dc49c400d87c200f411a815303a6139c49b8353127a11b415f802b070e0e241a1812508421bf406d800d005e04b41f3842d0862024c17b808d05f500ae12683e102a600f438e893d0306074c1a9846d07ae0fd415e80b1080620f403382a9017a251c14383610366042c0158218804b054c0258937127a11b401281a107ce02b41a1844a804b24e400f800307c2054c01e871d03a6139c025893706a624f42368931004a049c1be88bd008a116c1a6805d01a20ac423383db0a1e192401581a303520ab4179818b04320bf4143808b00de076a012c01f0006054c0e984e707c200f4025893706a624f423682bf00c20e1c1c483430dfa003c216802505ee086412a4061809624dc49e801f02a60afc00183e1007a1c7411a81d309ce11b41b78061009624dc49e801f02a60afc1b7846d00060f8401e871d046a074c2738183125a02940bc816b039207c40d481ab024a0c6c094809907da02f41d083a680c324ec22d844f0202094c33c81a903560964007829900ce22f409284d5004a0fec094830b03ed007e025893700c2)))) (q (q (ReplayFast.packedGroup 6 0x1a40c881430f4a0d443db84a306a600e40e0835f0a521fa42df844707b60c9c0d180e501be31842cc87fd117a1bfc485893d19ba0afc2288d2d0a62327c173831301aa1004272842b120e174c07582ac804711440128385070210dc007877106ca1b0407280df0045009623a8d2d05e21572011c22707ed006e2c788f703ae006a010c4710026000c496800915821a5c0348bc3155e2ccc1b78b450322050c3d284a716fe0d443db84a306a6074c0528039127207041af803d0a520ac42458007127a33741128b9505c6021420981970042005c18b8c610a7a1b9c69685990aa200d42aa87930a6e0f942a9402197861a5c0098b3306de2d140c881430f4a129c5bf848b127a02941128b9505c6021420989390012001c66e893b1a8222e401080a503a6002449e80030b7e111c19381a901ca037c011820d005a0ad421882bc804306646268495004215443c984830ad1008e49d80071a82002466e853d0aa21e4c2418568802f0b1411e8016803f037c06c401783a600f41588206802711c4496893d0012001c49c83cb1276000c0098bc3127a002415f836f168a2b0426e848f030e1e940038939079624ec5bf892d03c234b4228831d08b6350c2d684bd094e000c1a98c61088a1bfc45e846908b22abc0d0807d006e0b745ca8043193e17b42708085099200940dd81d300710026004893d03a624c423883591259004649880a508e20892004c471125a1a5c1b781d3094e2f0c49e8359172a007c49e81d3125a0d6449b80170ebe242c49c80a311d2241c4f288bd0ffa002405f86090a2a13ec159857f0f961444180879f0f5a1e74265839d029e1cea004c0070022074c001803d127224dc4748017125a0294017836f037e179c013893b16fe241c5a28b330402122c1f881e11786124c49e835901fa1e942518b951a861a5c560875f094a129c64e88bd155e0754042841309c206dc011836b001234b40198c4d0a4600a2011c4a71786021449b80170ebe1294003893911d232740018cdd04c213243ce85030752008a014c0251aa635541db80290772017407c81e300f500ce26888bd126e1d7c485824f04ca1ab4402837b01d21ebc13d815a80471e4c2418d2d189a008a017c9370ebe1c1c06186a50f3a01e2013c471125a1a5c1b781d3094e2f0c49e8359172a007c49c80170b1e23dc49680a5127a074c1ac81d7003624dc00b84a5193a24e40088007127a074c496835900a231341b78b451666080424583f103c22f0c24980fd0f4a12a404381b7014a075c5ca88f70b1e03b4139840911721a5c56084a719ba0dac02a80051a5a2dfc2aa85ed010a148c28187930aa61dfc28f8aaf0485007e3db8aaf008d006e40888b905ea1a04265856c802f11c45bf8bc306de2d1456084dd127a00440e9892d06b203f43d28b95091e07840178d430066114469683bd1666052434b8cb3126e24e447484a7193a001c0018cdd0baa1edc25189071216006c157820d06d6067c0168567002e0b3c12485570e2e016403980f30dce17b4042841309c20e3c2aa801f02be13fc3e28820803f129c5a28c9d02e22abc04e401b8f4a128c6598c9d126e3374630852f071e155400f80850bda2d641ca862d00360b24013401f993a1e9429789370992057c06580c5080a007c1448c4c804f1b44013402f88e22dfc5e1836f168a2b0426e893d0022074c496835901fa1e940038937127202944838b95091e078448580331022163c2288d2d1666052465988e9094e32740018cdd0baa1edc251802f041a0dac0cf8567005a005c1678249056a155c02c8073011203cc373834f0bda021420984e1071e155401d85bf10fe07141d788450f5500ee20488b91966327449b8cdd033203ec626861f0a4615ba017c907121624dc24c84090b1e22e46968cb311d2129c64e8bc319ba3184297838f0aaa00ec2df85bd10fe06fc1ed883905ae13ec626865504de32ec017869b0afd00be659893719ba031c3c98553005e1dfa01dcc610812163c45c8cb3193a24dc66e8199083e313424e86550c3e1e4c2a9877f197605c4070826e80672dfc2388bc306de2d1456084dd091e0c3c3d2813b125a074c253893d06b22e542ea87b7094624f400881d3125a0d641b7893b0b1e001c45c80a5196624dc49c88e9193a33745a284991216241c01985bf0b7a06fc1ed869b05ae13ec626857f005e01fa019c93b1022163c45c8d411966327449b8cdd083e0e8c24e8082805f10141648256804f33742a3828d071e187c013402b872624da008c0111259009666e81b70a06009a008c93d002211c40124029814a0d7c24884ff0f66074c12d8038804b074c1ac401188e22e541b78bc3168a2b0423b848f09ba076407e87a5000e0dbc49c802f0d2e000c00882af097a129c5e18b45155e011c3db84a3004a021416e8b7f0bd90096696836f126e129464e8cdd0826071c0db85550796350c49b875f094a327466e86ff08d222f40148025189a00ac3c9402f88e20dbc05284a7178624f401787b7006608945ca403396fe00ea017c93d014a08940178d4306de001c34b89391a5a00a4626800706de2e542348cb3094e32745e18cdd168a2dfc11f8aaf01fa03d40a087a503b2128c043838f0aaa00ca01dc1410ba900ce5a28ac105ba0754042801e805315f449b88e9117a16b43f386ad05ae) (ReplayFast.packedGroup 5 0x60008938801b06c409a813f09aa02241ae4001801e24dc00489350fce0004001836f117a0b5c35688e900220dbc45e86ff0002003c49b8009126a1f9c356892d004200942d7800d113e068c4868023023a04d4268801c802318943ea87d90c6604c2006c9370fce176c006400f9272003c00080250346002449a8003004624c401088bd0bb61ff424487df0fb217043da87a912720c942cf85e6801f32cc1b78b45004624c42538b9500162f0c0048c4b067a318449a849f0a8e00840128b7f047e11f43d28705028201f432a851b063a069c2ea8003068a00040d581a9015e1bfc48688bd03a6227c00883370ac60ce43e687d51276350c064892d08a211d4696802700ae327c17282f10d5a09dc02f863f003e003a008c003068a16444964001800224e4010802503e6000c057802312620dbc4968c610012312c560848f00fa19545bf893503a60f6c0a88679139606ac37f890d117a0ce43e687d51276350c08982971a5a24d444f8c4b18c22f0c0118b951262129c1b78b45047e11f43d28705093e146c005833d0a8e149400183450d2e24340e980af155e1e140ea81bb010a043c1c680bb04f2156c1dd824b06f210bc41b80110d5a0bc431f80cc800300240128021004624c449681f3000602bc1b381a90632000433c866f0cfe1bfc49c8937126a22f4051889f06720b5c356848d0faa241c3ec893b03120dec1998451064a1f0c02d40278f0a06ea012c009126a000c05786ff121a008445e8467032a114449d81191271002600180af0dfe24340118931117a009423386c7004e0e1444b893903a600f40018347015e0dbc01281fb001204440bf87d512161f343ec892d06ce0cfc0d28937117a226447483ef083210342f3882f09a204c421985e1028a12e2013c93106de22f400180af03f61b1c0c9843512760fac2c785a30c260cfc26881a5076a13b429c810280130084001892d001202da012c003004206a40d586cf10fa24b2011c021000602bc112892c8043243449e401b927a073400182cb02a611cc05780090576158c13380a1035200fc1cb40178346197440e4013926e13fc3d9843a802324dc64f81710a95000e4868913000624f4008892c801306ac00a4007837224ea001c4710042004c001892d00122b0434b806917862abc599836f168a06440a187a5094e2dfc1a887b7094600f40e980a50a520d4c01c893903820d7c15887e90916001c49e8cdd044a2e541718085024e005c63088bd0b32006c6a1802306de001c49c8013125a0294010893d044a000c004803d03a6049c00b801b1a86129c5e1869716fe2abc5608b33168a122c5ca82e3010a)) (q (ReplayFast.packedGroup 4 0x2437f80010b7a0072002c0231262074c00180af000216fc1ed8021002e111c00281b1006216cc0d683eb0112003c49640058042000c057836f0002111c0d581a9068a24b42b285630d2e2d1401185bf09e631842d683750086002449a849f1896195428d88bd002e24c40e983db0dfe00342a88bc3094e2e540058203088a149418e8b7f166624346968279000a008400180af0002111c0d581a9068a24b42b28563117a008c2df80171262074c1ed86ff001224d400685ad000e012464f400781ba03146308021000602bc1b78001088e16b41ba8009189619545a280230b7e13cc0218935093e146c5e18931094e2e540058203088a149445e801703a60f6c37f8345001a15446968279035606a449685650ac632cc18e8b7f166624340b88cbb020e001c18b81af158205242f68085021e147414a85530f0a06ea002ccb3126a227c24f8c4b18c20c145578019158212342488005193e02ac1478570801f0d1405783670aca0204183804100d60812006c931069a1ff432485c1055a1ea42e9872e8013000c0578001088e00840d581a90d9e21f449640018042000c165893906de000c05788bd004600940d189310042002449a8001015224ec1c2829b0b4610c400781f3001a24b4486889f08aa006c08e400f815224ec33c83391271) (q (ReplayFast.packedGroup 3 0x74c0578939113e001c0d181a1035206ac2eb89310dde079400e893706920b0c0c785bd11d21ab40ae85af040a039c1148005126200ac23f86470f3e1e841ce4005800a24ec04a88110651001e00087f9000604ac49a89390dea0d8c057844708ce207408c8151127608cc228800b001a000c3fc82cb000202bc49c812b126a1bd422381191276001c3e684ab113e00243fc80151259002649b86ad0011003634f892c8017243425b4005927224dc474893508a208ac188806d000a087440b821f052e112404d837e8013004c0e74007870a205c0c94005926e24e444f86ad05b6073a000c9130042000c1658939000a) (ReplayFast.packedGroup 1 0x125e24ac000891312650006001800108de243449e40019226000c3fc82cb000204ac49a86f506c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080008008000000080005000000000000010008000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080008008000000080005000000000000010008000000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080008008000000080005000000000000010008000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 87, 100, 156, 158, 175, 207, 219, 235, 251] 0x800080008008000000080005000000000000010008000000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
