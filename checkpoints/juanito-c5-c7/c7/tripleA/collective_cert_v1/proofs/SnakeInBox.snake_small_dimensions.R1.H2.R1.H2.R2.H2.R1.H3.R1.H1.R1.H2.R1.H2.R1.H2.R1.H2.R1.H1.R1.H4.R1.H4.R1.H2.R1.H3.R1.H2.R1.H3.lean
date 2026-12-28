import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x114a27)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x5a09406805)) (.fork (leaf 0x1422744a81d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xec5d1254)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023f46e87d)) (.fork (leaf 0x1a62cc4a893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc216424819) (leaf 0xd7da8248)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x1622b4548a5)) (.fork (leaf 0x1d22a4538a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x108a0f) (leaf 0x1015fb260)) (leaf 0x1fe3846f8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1f23d474879)) (.fork (leaf 0x1922a444885) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xccd92242)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x820fc1c837)) (.fork (leaf 0x1c62cc528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x12d8aa)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x13225c4a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xe05b9370)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xb4561234)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x10ce12422)) (leaf 0x1f23a4648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(conC h 9 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 17 2 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 11 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 23 2 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 8 2 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(prev h 13 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 26 4 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xc5d84306)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x820e410819)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xf1ddc256)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1aa2644a885) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xdbdb035e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1762b4558a3) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x108609264)) (leaf 0x1d239c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x15a27446885) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x16a2a452825) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1da1c43682d) (leaf 0xfb5ef3dc)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x6604c)) (.fork (leaf 0x13e2744d81b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xe65c5250)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0xba56d2d8)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1f21e42c839) (leaf 0x11361f43c)) (leaf 0x1fa3c4768cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 6 2 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 18 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 25 2 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 22, 118] (by decide)),(prev h 21 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(prev h 2 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 60 [44, 28, 124] (by decide)),(prev h 28 3 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0xfe1dc3785f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xc257d23c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12b8a6)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x13a2644a893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xd9dac248)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x104e02262)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15623c45883) (leaf 0x128649276))) (.fork (.fork (leaf 0xe218428811) (leaf 0xd0599244)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1aa34c2a853)) (.fork (leaf 0x15229451885) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf8dea25a)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x2023e4788c1)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0xe35bf24e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x11b886)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xf21dc34839) (leaf 0x10fe18268)) (leaf 0x1f63ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 5 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 11 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 24 2 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 9 2 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 60 [59, 52, 28] (by decide)),(inc h 27 3 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x14e23c43883) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0xc958b240)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x15229c14827)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xf45e13c0)) (leaf 0x1f23846c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x16e27c4c897) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xde5b524c)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb155b2b4)) (.fork (leaf 0x1da2b45288d) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x10ae0e264)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x19e23c4580f) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xd55a3246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2a453887) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0xfddf425e)) (leaf 0x1fa3846e8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1422744d895) (leaf 0x14585a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe8dca252)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0xbc5712e0)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x115623444)) (leaf 0x1fe3c4778eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(inc h 7 2 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 19 4 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 13 2 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 25 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 22 2 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 16 2 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 28 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1e23b458871)) (.fork (leaf 0xfe1ec3785f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xc157b2f4)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14785e))) (.fork (.fork (leaf 0xda19431825) (leaf 0xeddd4254)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1a626c49883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xd8daa248)) (leaf 0x1822f458841))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x1d22a453889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x1035ff260)) (leaf 0x1fe37c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x1922a44c889) (leaf 0x126645274))) (.fork (.fork (leaf 0xc214426849) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xc216428849)) (.fork (leaf 0x1c629c51883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xf7de825a)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1b22644b889) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x12789e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb5d642c6)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x10e615266)) (leaf 0x1da3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 23 6 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 20 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 1 5 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 26 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3105209411021441004) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xc7d8830e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1422741081d)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf35df258)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x13e2644b893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdcdb2362)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x119802)) (.fork (leaf 0x1da2c45688d) (leaf 0x158880))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x109e0c264)) (leaf 0x1ee39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xd45a1246)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1722a44c889)) (.fork (leaf 0x10e1a5) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0xfc5f13e0)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x7f07e)) (.fork (leaf 0x1b62744d88b) (leaf 0x148689288))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xe7dc8250)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820f41c821) (leaf 0xbb56f238)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x114621440)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 2 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 25 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 21 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 16] (by decide)),(inc h 3 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 28 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xae12423807) (leaf 0xc3d802fe)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x720d40c815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xf0dda256)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x16a2744c895) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdadae24a)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x2023f4608bd)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106605262)) (leaf 0x1da394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x19a2744688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xd1d9c336)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ca38c32863)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0xfa5ed25c)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x60040)) (.fork (leaf 0x3605009912c25044018) (leaf 0x143856))) (.fork (.fork (leaf 0xc217428821) (leaf 0x1288a0)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb85692d0)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21d42c839) (leaf 0x111e1c268)) (leaf 0x1fa3c4768eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [10, 12, 26, 28] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [94, 96, 126, 128] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 5 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 21 2 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 2 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 60 [58, 44, 28] (by decide)),(inc h 27 7 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1922a444887) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xcb58f240)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xe21b41882d)) (.fork (leaf 0x1822844c891) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xf55e33c4)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xdf5b736c)) (leaf 0x1d2364648c5))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb355f2bc)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x10be10266)) (leaf 0x1d2394648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x340580a012223044010) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xd65a5246)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1c236450899)) (.fork (leaf 0x16e29c51827) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0xffdf825e)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2a04c02803)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xeadce252)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x11d80a)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0x116e2626c)) (leaf 0x1fe3c47786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 19 6 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 0 7 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 26 2 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 10 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 22 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(inc h 29 3 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1e23bc58871)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x1378be))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xc057923a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x6a0940a805)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd219431825) (leaf 0xecdd23a2)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1a625c49883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xd85a9248)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x720d414819) (leaf 0x1822e4588a9)) (.fork (leaf 0x1d22c4548a7) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x1025fd260)) (leaf 0x1fe37c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x2023e4748d9)) (.fork (leaf 0x15226448889) (leaf 0x125643274))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xcdd94242)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1c62ac538a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xf75e725a)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1422644b889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe0dba372)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb4d622c2)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x10de14266)) (leaf 0x1f23a454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 17 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 12] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 23 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 20 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 13 7 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 1 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 6 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fe3e47b877)) (.fork (leaf 0x18a23444885) (leaf 0x11f637270))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xc6d8630a)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2844f88f) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xf25dd3b8)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x16a2744a885) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xdc5b1360)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023f47c8f5)) (.fork (leaf 0x15a2ac5282d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21d432835) (leaf 0x108e0a412)) (leaf 0x1de39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13a2344280d) (leaf 0x13c848))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x123896)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x13a25446885)) (.fork (leaf 0x1ca2d452885) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xfbdf03de)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xf3)) (.fork (leaf 0x1762744d893) (leaf 0x144858))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xe75c7250)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x11c888)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x113e2043e)) (leaf 0x1fa3c47686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 6 4 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(prev h 18 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 25 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 28 4 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc357f2fc)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x19e23c2780f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xf05d9256)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x13a25449885) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12581a)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x105603404)) (leaf 0x1da3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x19a23445885) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xd159b244)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b634c2d853)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xf95eb3d4)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x42004)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xe45c124e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xb7d68236)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1f21e43b839) (leaf 0x110e1a268)) (leaf 0x1d638c658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 24 3 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 20 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(filled h 1 (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 60 [59, 28, 124] (by decide)),(inc h 27 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x1141f7)) (.fork (leaf 0x18e29c47887) (leaf 0x12263d272))) (.fork (.fork (leaf 0x10914b) (leaf 0xca58d240)) (leaf 0x1722a44c839))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xf4de23c2)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16e2644b887) (leaf 0x140850))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xdedb636a)) (leaf 0x38c3986b0ce18e30843046))) (.fork (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0xb255d2b8)) (.fork (leaf 0x1da2b45282d) (leaf 0x2bb))) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x133836)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e40c817) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x19e27c4780f) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd5da4246)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1722dc4c897)) (.fork (leaf 0x16e2a453827) (leaf 0x151872))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xfedf625e)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x17a2844e89b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe9dcc252)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x1368bc)) (leaf 0x1fe3c4778e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [84, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(prev h 19 5 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 13 3 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 94] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 28, 76] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1e23a458871)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x11e88c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2744a88d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xea19431825) (leaf 0xeedd63aa)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x1a62cc49883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd95ab248)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x10a139) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x1d22c4548a5) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1e21c436869) (leaf 0x131832)) (leaf 0x1c236468861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x13623c4688b) (leaf 0x13b846))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x122814)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x19a32c2684b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xf85e925a)) (leaf 0x1b23244c859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023f4788c1)) (.fork (leaf 0x1b22644a819) (leaf 0x142854))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xe25bd24e)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xb6d662ca)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x1348b8)) (leaf 0x1de3ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 4 (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 120] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 5 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 1 7 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x139842))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x120810)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x720d414825)) (.fork (leaf 0x1c22844f899) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xf3de03be)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16e2644b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xdd5b3364)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb0559232)) (.fork (leaf 0x1da2c45682d) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x10a60d264)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x19e2444780f) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd4da2246)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d232454889)) (.fork (leaf 0x15229c51827) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12f82e)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1762744d81b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x129822)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0xbbd702de)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x114e22442)) (leaf 0x1fa3b46686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [18, 20, 26, 28] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(prev h 19 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 25 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 71 [72, 103, 7] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 28 6 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce12423807) (leaf 0xc4581300)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13a2540e815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xf15db256)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x13a2644a815) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xdb5af35c)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1a2334648c5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x107607262)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x15a2744888d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd259d338)) (leaf 0x1fa3045e89d))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1d638c35863)) (.fork (leaf 0x16a2a452885) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xfadee3da)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xc3)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc216428821) (leaf 0xe5dc4250)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xb956b2d4)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21a42c839) (leaf 0x112e1e26a)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 12 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 24 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 3 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 2 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 60 [52, 44, 28] (by decide)),(inc h 28 2 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1f23d4748d9)) (.fork (leaf 0x19226444885) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x121812)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x820f41c835)) (.fork (leaf 0x1822844c821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xf5de43c6)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1ae2644b817) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xdfdb836e)) (leaf 0x1d2364688c9))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x11a884)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x10c611420)) (leaf 0x1f23c4748a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023f4768dd)) (.fork (leaf 0x1a626c4a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x124818)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1822f45089d)) (.fork (leaf 0x1622a4538a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x130830)) (leaf 0x1fa3744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x9211404805)) (.fork (leaf 0x1ba2744d895) (leaf 0x14685c))) (.fork (.fork (leaf 0x10a163) (leaf 0x12a824)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xbe57523a)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x117e2826c)) (leaf 0x1fe3bc7586f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(cycle h [26, 28, 30, 32] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 19 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 26 3 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 4 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 29 5 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1e23bc76871)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x13783e))) (.fork (.fork (leaf 0xca12422805) (leaf 0xbfd7823a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x9a11406805)) (.fork (leaf 0x17a2844e88d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd219431845) (leaf 0xecdd2254)) (leaf 0x1a233464891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2023f45e87d)) (.fork (leaf 0x1a626c4b893) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xd7da834e)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1722dc548a7)) (.fork (leaf 0x1622a453889) (leaf 0x153876))) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x101dfc260)) (leaf 0x1fe37c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1f23d46c879)) (.fork (leaf 0x15222442809) (leaf 0x124e42482))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xcd593242)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xf21dc1c837)) (.fork (leaf 0x1c629451883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xf6de625a)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x2023fc708c1)) (.fork (leaf 0x1b22644b895) (leaf 0x13be704de))) (.fork (.fork (leaf 0x10815f) (leaf 0xe0dba24c)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb45612c0)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x10d613266)) (leaf 0x1f23a464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 4 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 126 [128, 94, 62] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 11 3 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(inc h 23 3 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 20 2 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 13 7 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 1 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 5 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xc6585308)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x14226410819)) (.fork (leaf 0x14227c4d88f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xf1ddc3b6)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdc5b124a)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023e4788e9)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x108e0a264)) (leaf 0x1de39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1fa3ec758db)) (.fork (leaf 0x19a27446885) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x123816)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x15229444885)) (.fork (leaf 0x1ca2a452885) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xfbdf025c)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x73)) (.fork (leaf 0x13a26c4988b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xe6dc6250)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0x11c808)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x113e2026a)) (leaf 0x1fa3c4768ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 6 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 18 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 25 3 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 21 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 28 4 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11402803) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x138840))) (.fork (.fork (leaf 0x107145) (leaf 0xc2d7e23c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x15e23c1780f)) (.fork (leaf 0x1ba2744681d) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xefdd8256)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13225449885) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xd9dac356)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1d22c454829) (leaf 0x15587a))) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x105603262)) (leaf 0x1d638c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x128649490))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xd0d9a244)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ae34c2b853)) (.fork (leaf 0x16a29451885) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0xf8dea3d2)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x2023e4708c1)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xe3dc024e)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xb7567236)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0xf21dc2c839) (leaf 0x110619268)) (leaf 0x1f63ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 34, 66] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 18 2 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 11 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 24 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(prev h 20 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 2 1 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 60 [59, 44, 28] (by decide)),(inc h 27 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004806) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x14e25c47887) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x10714b) (leaf 0xc9d8c240)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xe21a418829)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xf4de2258)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xdedb624c)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb1d5c2b6)) (.fork (leaf 0x15a2944682d) (leaf 0x2b9))) (.fork (.fork (leaf 0xea1942a835) (leaf 0x10ae0e41a)) (leaf 0x1d239c648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x19e23c4380f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd55a3344)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1422744c895)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xfe5f525e)) (leaf 0x1fa3846e89d)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1422744d88d) (leaf 0x1458da))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xe95cb252)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xbcd722e2)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x13683c)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 8, 12, 20, 36, 68] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 19 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 25 7 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 10 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 3 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x2023c474871)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xca13422805) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x11e22c0780b)) (.fork (leaf 0x17a2744a88d) (leaf 0x1478de))) (.fork (.fork (leaf 0xea19431845) (leaf 0xee5d5254)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1a62cc4d893) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xd8daa352)) (leaf 0x1822f450841))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1822f4588ad)) (.fork (leaf 0x1622a452889) (leaf 0x154878))) (.fork (.fork (leaf 0xe21b434851) (leaf 0x103e00260)) (leaf 0x1c237c6c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23a46c879)) (.fork (leaf 0x15226444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe214426849) (leaf 0xcf597242)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe21a428849)) (.fork (leaf 0x1c62cc558a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf7de83ce)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x2023f4788e1)) (.fork (leaf 0x1b22644a889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xe1dbc24e)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb65652c8)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1ee1fc3b867) (leaf 0x10e615428)) (leaf 0x1f63bc758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 11 5 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(inc h 23 7 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 20 4 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 14 2 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 1 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 59 [63, 51, 123] (by decide)),(prev h 26 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1f23dc5b877)) (.fork (leaf 0x3105208c11021441004) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xc8589310)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c628c31823)) (.fork (leaf 0x14227c4e899) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf3de0258)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x13225c49887) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdd5b324a)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x119882)) (.fork (leaf 0x1622b44682d) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x109e0c416)) (leaf 0x1ce38c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x10ea1b)) (.fork (leaf 0x12223c4580f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xd45a1340)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1b23244c889)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xfcdf23e2)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1821041e839) (leaf 0xbbd70238)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x114e2226a)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [72, 69, 7] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 10 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 96] (by decide)),(inc h 3 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 28 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x11de34466))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xc458123c)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1322540c815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xf0dda3b2)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1aa2744c895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdb5af24a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc608bf)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x15687c))) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x106e06262)) (leaf 0x1ea394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x19a24446885) (leaf 0x12964b494))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd259d244)) (leaf 0x1fa3045e8ad))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ce38c33863)) (.fork (leaf 0x15a2a452825) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0xfadee25c)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x43)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xe55c3250)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb8d6a2d2)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0x1358ba)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 5 6 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 18 4 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 9 6 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 21 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 15 2 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 2 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f23dc748d9)) (.fork (leaf 0x15226444885) (leaf 0x13a844))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcbd90240)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x720dc1a833)) (.fork (leaf 0x1c230450899) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xf5de4258)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16e2644b817) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xdfdb824c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11a804)) (.fork (leaf 0x15e2ac5388f) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x10c611266)) (leaf 0x1f23c4748c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321641c819) (leaf 0x2023f47a87d)) (.fork (leaf 0x1a625c4a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd65a5348)) (leaf 0x37c3f8600bf1742b84f03e))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23645c899)) (.fork (leaf 0x1ce2dc53827) (leaf 0x152874))) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x1005f925e)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x10a20c02803)) (.fork (leaf 0x17a2744d895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2c41c8350660c818c21022) (leaf 0xeb5cf252)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x11d88a)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x11762726c)) (leaf 0x1e23bc5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 7 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 19 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(finish h)⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 26 3 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [28, 44, 76] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 10 7 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 22 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 57, 33, 17] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 29 4 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1e23b474871)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x11e21c07807)) (.fork (leaf 0x1422744681d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xed5d3254)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xd85a9350)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1d22e4548a7) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x102dfe260)) (leaf 0x1fe37c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x2023e474879)) (.fork (leaf 0x1922a448889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xce595242)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x19231c24847)) (.fork (leaf 0x1c62cc538a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xf75e73cc)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1b22844c897) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x12781e)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb55632c4)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x10de14426)) (leaf 0x1f63b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 11 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 84 [83, 92, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(inc h 23 5 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 20 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 1 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 26 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3105209411822042804) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xc758730c)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc21741081d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15a6ad558))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12c828)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1aa2744a885) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xdcdb224a)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1da2b45588d) (leaf 0x18c711620))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x10960b264)) (leaf 0x1ee39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3ec7587b)) (.fork (leaf 0x19a2b446885) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xd3da0246)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x19a31446885)) (.fork (leaf 0x3483905a0ac14a28842024) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xfc5f125c)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x7c078)) (.fork (leaf 0x13a26c4981b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xe75c738c)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xbad6e238)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x11462126a)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 125 [126, 117, 61] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 10 2 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 82 [81, 86, 90, 66, 114, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 3 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 28 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x11d633270))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xc3d8023c)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1a624c29813)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xf05d93b0)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x13a2644a885) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x12589a)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x105e04262)) (leaf 0x1ea3b4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x15a2744688b) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xd1d9c244)) (leaf 0x1fa3045e8b5))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1f23643c859)) (.fork (leaf 0x15a2a452885) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x12e8ac)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x5b036)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21742c821) (leaf 0x128820)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xb8569236)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x11161b268)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 5 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 18 3 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 24 4 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 27 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x15226444887) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xcad8e240)) (leaf 0x1f22e44c839))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1c23045089d) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xf55e3258)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1ae2644b887) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xdf5b724c)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1da2b44682d) (leaf 0x2bd))) (.fork (.fork (leaf 0x108175) (leaf 0x1338b6)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x2023f47a8ed)) (.fork (leaf 0x12223c46889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd5da4346)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1822e450899)) (.fork (leaf 0x1ce2a453827) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0xff5f725e)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1201c02803)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xea5cd252)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xbdd742e6)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x11662526c)) (leaf 0x1fe3c4778cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 19 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(bitC h 57 0 3 (by decide)),(pinD h 26 1 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 22 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 29 2 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1e234458871)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xca15422805) (leaf 0xc1d7c23c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x12223c0880f)) (.fork (leaf 0x13a2544681d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12b826)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3b45e87d)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xd95ab354)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d22e4588a9) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21a428831) (leaf 0x1318b2)) (leaf 0x400708de1b8360680a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x19623c4688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe218428849) (leaf 0x122894)) (leaf 0x1fa3045e8bb))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc21742884d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xf85e93d0)) (leaf 0x1f23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x2023f4708c1)) (.fork (leaf 0x1b22844c889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xe2dbe24e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x11b806)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x10f617268)) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(inc h 5 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 11 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 84 [88, 92, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 20 5 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 27 2 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x12e23c44887) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x120890)) (leaf 0x1f23045c8a9))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x7a0d416825)) (.fork (leaf 0x1422744c891) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xf45e1258)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x13225c49817) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x12681c)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1da2f4568a5) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x10a60d418)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x11e22c4380f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd4da2342)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1736df5bc))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x12f8ae)) (leaf 0x1fa3846e8d5)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1b62744d81b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1298a2)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0xbc571238)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x11562326a)) (leaf 0x1fa3b45686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 19 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 10 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(inc h 3 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 28 7 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x11e635468))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xc4d82302)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x13225c0c817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xf15db3b4)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x16a2644a885) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdbdb024a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x1328b4)) (leaf 0x1ee3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x19a2744888d) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd2d9e244)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23a43c869)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0xfb5ef25c)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x64048)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xe5dc4386)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x820fc1c831) (leaf 0xb9d6c2d6)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1f21e434839) (leaf 0x11361f26a)) (leaf 0x1fa3c4768e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 18 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 21 4 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 15 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 24] (by decide)),(prev h 2 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 60 [52, 28, 124] (by decide)),(inc h 28 3 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23d4748b9)) (.fork (leaf 0x13222442809) (leaf 0x124641274))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x121892)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xf21d41c835)) (.fork (leaf 0x1c629c528a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf61b435863) (leaf 0x12d82a)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1422644b895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xe05b924c)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xb3d60234)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x10ce12266)) (leaf 0x1e23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023f47687d)) (.fork (leaf 0x1a625449883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xd75a7248)) (leaf 0x1822fc5e8b1))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3745e89d)) (.fork (leaf 0x15229c52889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1308b0)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x11221404805)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x12a8a4)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xbed7623a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x11862926c)) (leaf 0x1fe3bc7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 13 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 1 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 26 4 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 11 2 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 4 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(inc h 29 6 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29627a7cad915ae248c53e4f4d95b22b5c4948aae9e973cdc79d8dc31e6a2b645538aa9152e2a245398f471426289451a8a4514aa13c45274f47952e2b642798a0c9e8b3c347a28ad49e1b2b1c7868ac89e8b3d1479f8f4315862b145578f4714ae29dc6df8aa71e932a544928a969b7f36fc5464f47955e293448e8a4e9e873cfc7a18a5c9e7f3cfc79a8a469e7f3cfc6e18a369e7f3cec79f8a269e8b3cdc7a24f3b9e6e3cec50a4f379e6e3ce45004f379e6e3d0479989eb13da278c4f289d5138226ec47f89bc9e8b3d1479d8f3f1e863cd46e18aad1b7e2a345558a97142a289c51b8a4714ba29dc52b8a59149e291451a8a25142613e45064dbf9e863cdc79c8f3b1e7e370c79a8e4b1b7e3cf452d89eb14ea28045478a1514e2289c52b8a37148d3d0e7a18f3514913d0e7a18dc314713d0e79f8f4314513cfe79d8f3f14313cee79d8f3914053cee79b8f3b13e13cde7a08f3713ad3d064e78f0713a13cf679e8a7c9e8b3d1479a8dc31e863cfc79c8f3b15222a4c53e8e4b14ea36fc52d8a49147228a450c8a0313de3cf64f1890913c936fe53e8a4d1236293a725ca7d14c6247c5324f459e8a3cfc7a18f351b863ce479b8a7914f6298c5328e4b140628645148a391492296c52e8a4f148e28dc5138a15140236fc4eb89eb098227926dfc9cf1b7e2742725cf3b1e6e27bc4f889e513ae392c4e84f459e8a3cd46e18f431e7e3ce479d8f371e66297c5308a4d149228e45148a171432282c50189ef13e2278c4ec80151376270279fcf391e7e281279cc9f91e1227ea7a2cf351e8a292a79aca3d1e2628fa7a2cdc31e8a28ea6e1ca2d1e1628ba7a2cf431e8a28aa7a1cf431e7e286c50e8a0b140a27e46e189fa9e8b3d147a18a1e9e8b3d1479a8a089e8b3d1479c89f69e8b3d1479e89e09e8b3d147a089cc9e8b36e46db89b89e873cd479f8a069e6b3ce479a89f49e733cf479c89de9e7b3d0479e89ca9e8336dc6da89b69e7f3cd479d89f29e6b3ce479a89dc9e733cf479c89c89e7b36d46d989b49e773cd479b89da9e6b3ce479a89c69e7336cc6d889b29e6f3cd479989c49e6b36c46d789b09e6736bc6d689ae9e5f3cbc6bc4f319aee3cbe4718d749e473c8c61c4f2d9e4630da795cf2318693ca67918c329e4f3c8c6184f25985e3c8e46d8c2c9e4300244ae800a9e3f00244ad800a9e3b00244ac800a9e3700144aa80069e3300144a980069e2f00144a880069e2b0024495800a9e27001448b80069e23000448a80029e1f000448980029e1b000448880029e17000448780029e13000448580029e0f000448380029e0b239446e88f49e07238c46d88f29e03237447288f09dff236c47188ee9dfb1f540054efb8fa6002a77cc7d100153bde3e7800a9deb1f340054ef38f96002a778c7c900153bbe3e3800a9ddb1eac0054eeb8f52002a774c7a700153b9e3d2800a9dcb1e8c0054ee38f42002a770c79f00153b7e3cd800a9dbb1e640054edb8f2e002a76cc79500153b5e005879300113b56005879100113b4e3b080069da31d7c0034ecf8eba001a766c75b000d3b2e3ac80069d931d5c0034ec78eaa001a762c753000d3b0e3a880069d831cbc0034ebf8e5a001a75ec72b000d3aee39480069d731c9c0034eb78e4a001a75ac723000d3ace38f80069d631c740034eaf8e36001a756c719000d3aae38b80069d53001c38a80049d4f001c38980049d4b001c38880049d47001c38780049d43001c38680049d3f001c38580049d3b1bd40014e9b8de6000a74cc6f100053a5e37780029d2b1bb40014e938b7a000a748c5bb00053a3e2a5800a9d1b15240054e8b8a8e002a744c54500153a1e2a1800a9d0b15040054e838a7e002a740c529000539fe29380029cfb14940014e7b8a46000a73cc48d000d39de24580069ceb12240034e73890e001a738c485000d39be24180069cdb12040034e6b88fe001a734c47d000d399e23d80069ccb11dc0014e63800611d40004e61800611cc0004e5f800611c40004e5d800611bc0004e5b800611b40004e59800611ac0004e5788a2000a72ac44f0005394e22680029ca310d40014e4f8866000a726c4310005392e21780029c930d240044e47868e0022722c3450011390e1a180089c830d040044e3f867e002271ec33d001138ee19180089c730c840044e37863e002271ac31d001138ce18d80089c630c640044e2f862e0022716c315001138ae18980089c530c3c0044e27861a0022712c30b0011388e18480089c430c1c0044e1f860a002270ec3030011386e18080089c330bfc0044e1785f6002270ac00905f2002a709c00905ee002a708c00905ea002a707c00905e6002a706c00905e2002a705c00905de002a704c2930009381e14880049c0b0a3c0024e03851a0012700c28b000937fe13580049bfb09a40024dfb84ce00126fcc265000937de13180049beb09840024df384ba00126f8c25b000937be0028259000d37b60028257000d37ae0028255000d37a612280009bcf090c0004de5848200026f1c12f0001378609680009bbf04ac0004ddd818200226edc0bf0011376605e80089baf02ec0044dd5817200226e9c0a50001374602b80049b9f01540024dcd80a600126e5c0510009372602780049b8f01340024dc5807600026e1c0390001370601b80009b7f00940004dbd8046) (ReplayFast.packedGroup 6 0x2152857d0af11fa3dc2859c85511cd42c67f183c711cd42be46a8dc71b9a0072856c84d11cd42ae067811ca153034c06b88d5214f10ec2ca50a591d2230441190a38cd622ca850c04320f1427e4708249213b07ec11b509b8a36259428c509991ce1eec426509786ba047284ac8e910be199445d88b2a127088c46f50918a3625c428f508f8fea1fc4782508d8ffa1ffc7824ff38ad63fca845c45708ba23b2844c5c90d21421e46a8463210b1a8c213508393461f043e288df06ba04dc840c24b072541fe09b835b072541f6823839a9feb235c7fa8606a0f7239c40b88c7109941e60e0813706b6047283bc28911bd41d647388bd1ec13d7e47388bf1ebd41ce46f86a308821f0437f86bea0e31dec80f5063a0c6337a837d06319b93c7e78f8d3aa0db3c7c69e506ba0c63382834d06319c5419e78f8d3ea0cb13ac28c506399b23c6466d4f1f9a6e3c7c69c50178b46405a816d02d19ed41868168cf4a0bf40b467c505da05a33ea82dc2cf08260e5a82ccd090576342a82bcd5f06fa358282ac393072e386c8235053853a097a828c5150a323acc7348f00a09f07340fa504d873a411c825cf1d06214126277876b0a31411e1b883691e05411611588dea04b23a420d902506e23c0a821c8d90a621a42820c39d12660e5a81fc8d90a6e234c348503d8452237a81dc8df044e252c11550398c96198c34c50378cd61a627b1c8e711923d8a81ac57501ca235a819c5310cba1a42818cf1d06ca0c42817c7650ede3c02816ccf11e3633ca815c43b0aa2167a814c53b0c5a1a4271ece3d1c8e0492813ce3f1c920492812c41b1c86107a811c85311cd408646a806101a6006a80fc7eb112140763b587771e01406e40a87750e41406645888e8a02f168478250158e8e3fea809c04311a9404642889a710993fee3a5874f11be3ff612782e49fd707340e581cf1fd63ff43db8ffa9ff338dc7814ffb91d222e440b88d7104621647fd80af016e126432f8ff910ba1db44588ecd0a353fee47488d7104622e440b885510b2255c3a38ff90cbe3fea807c4630dc13fee474885d1ff622c43c182e6a01b1cf43998f009ff723a442e88b10f063b0c175889d129e1f9c4704fc98056110c46a4ff18e623fc27fecfeb039e072c0e688e91172235c4118ffd03be3f244af87c11ff6237c42d900111653f2647488d710463f2445c881710b2403478288e91172235c411885b11661fc43fe8fff0e96237a806c8e91172205c46b882310b240343fa87ff1ffe1d2c46f4fff86663ffa7f8c8e911721ce47f8500d91ae23a441188b9102e216445688b31d963fe2805c24f07260b941ff889120131fb41af88e0a00f3904723839aa00b399c7804ebb9d763c027fec8e91172205c46b882310a621547fe813711d222e446b88231166267c46f87c520023fea801c77f1e0140063f887fd1fff093c1ca4ffd91ae208c40b88b910a621747fc4ffb9f921ec47824ff991ae1d0439b8ff79e02176425686049feb3f247f9c5731e093fc6780877f1fdf21744584fed8f621edc7824feb8c4a184c46c81cb11ad3fa60e581db1ee53f9e1ad8fe5826a0e4a7f1c82b104a235c1e688e89fc30cd419b84490b293f7e150846911c13f762ac854d1e093f6e06d811c9fb304947ebc0f301f23c0a7eac04b11c13f4e3ec886711353f4621088e89f9f09e41388efe9f9b127c2684fcb883e23a27e4c8d70ad6175c3034fc791b214f43484fc5815e02c47e1c69111b13f064738853134621427dfc22d11bd3ef66d58dba9e233c446594fbb9e2232c27dccf11195d3ede7888cac9f6b3c446554dbf9b7e2dea7d9cdbf16f13ec66df8b769f5f36fc5ba4fad9b7e2dca7d5cdbf16e13d167a28b0c9e8f3d1c57c4fa99e8e2bda7d3cf4715e93e967a38af29f473d1c5784f0d9e1a2b4a7d0cf0d15a13e7e7868ace9f3b3c345664f9b9e1a2b2a7a1cf4315813e667a18abe9e7f3cfc5524f979e7e2a8a79dcf3b14dd3e5679d8a6c9eab3d545294f939eaa294279acf3514853e4679a8a409b87370c5194f8f9b8628c279bcf3714453d467a88a109f1b3d445074f399e7227fa7c5cf3913f93d067a089d49f133d044e94f339e66270a7c3cf3313813e166d689ac9f0723944194f8191ba1ad270bc8e311b6385a7bfc8db04613df646d82109ef723a41b883c908413de64548371079610827bbc8d5003623dc00e4f75870a10441764f738d3223627b8c02111a93dbe127835b026e0e4a7b6c0b3089212642684f6b91ce189440b88549ed31edc42a4f6791c6239c40c83b49ecb127403184d1087a23527b1c81710993d86473861f1ebf208c4274df585ca37d41744f5d8ada15dc7824f5b91be07ec12482229eb306040c188e70e8e1ef44264f578ca6217c44a4f5386de0ddc7814f11994e3c446544dbf96da3c3c5b74f439e7e2aa47a18dbe9e7f3cec79f8f529e873cfc7a18a769e773d5479d8a549e7f3cec79f8a589eab293424e8a4e9ea729cc5448a8b1c9629b279dcf3b1e6a291279dcf3b1b8628d279dcf371e76289279bcf511e6e284a7a8ca0b141a3d2e232804911a93d167a38f4515f53d1e5768f1515dd3d167a28f431e7e2ba456c8f4f1e8e2a3453a8a7714ca295c25f8a4e9e8f3c347a28f371e76370c79f8f3515d23d3c5758ad31e9a2afc5538f47142628947a58a35148a)) (q (ReplayFast.packedGroup 6 0x21327edc55d0aaa23540218fdaa3b715942a98f04a3b315842ae901320f1475e2cb8e830b2947563de91d38b9e16528e8c8232165473e2488f00a39b1db488a51cb8876235287ec445086e23b270bc5970be6136a7bfc82311d137967a580430a3225cc28b51c78ef6471a84fcff31e0a15442cc51c99e96012c28a51bf849e46fc1fa91c9111a220c09b83e711d239c40ba88d70c3a208c0c090b29ce31ef43e28392a39346fc1fa83f312c20fdc1fc87470e821d3c31987370e963ff417691c105ca02dc70380a9239246bc738849d0932125c261849111aa3c043b685191da23b341f383e911d222e484f87eb113a204c41c910901a605a40f68175028e235c3018ff30fe21ff41cb4dc18196464284fc8e121da427c0fd8dc11bca3dfc11a8233058a0e0417e82c3058237e47df822b064e0cbc00b91911c2d39c631985150a3e1dec3b688e11e023c34789843b089623540fd914d045637e477f51c987ea0fdc09b817d02ea235c8e48e710a2a3d2c83c80c701aa43c489a90fca39312748e450fd918a18cc1fa896107ee39c428a851b1e9641e406990a907ce2354402843b21fa3b3478651c987ea0fcc1fc8499092e235406990eb032a05a2738c6330ef61db447091b31e02235421d84db1e1a39c428f8f4b20f208dc06b81fd0851471e3f0889ca38b072c0e788e911ae208c4584e899d123c128e1c7e111c1470605982e4a37f06044734ffd815e3ff28dec55d0aaa158446a8043023d46ee1f388e8a373186c85351b780b63bfa8dac4e509d63c028d9c8e1008e427a8d8c0d311a946be7a5846108d2427c46a4f9983a219e446b4f4391ae3c147f985e30c0d3e1e46a801b11f2007a799c4d109a63d3e24d91149e1b134426d87370e8239bc7804f398282051c46b861d10463d467f986069e9b438c4744f3d9e7a2a127a2cf451e8f3d1c7a68f3b1eaa3cd46e18f371ea23ce47a089e913ca112c4f14f4d9e9a3cfc7868ae51e9e2a127a6cf0d15ce3e845728f4d15753cf679e8e4b1f2a2a1a79ecf3d1e8227a479c8f511e6e370c79a8f551c9629a27a0cf411e663e144d589a91f0e26ec47d89bc9e1b3c347a18f97152e2a547cc8925155d46b65be910316fd46ae31a8bcca3532fcc0da8bf4a34f469c46c8c05039e300a8d3cc05219a300a8d2cccd1e2e333a8d1ccff0efa33f28d0cd2d1e3a34ba8cfcd43228a35028cecd4b1e4235328cdcd95216e364a8b6cd7b22da239c1d48d7ca2db35ec40c8d7ca2cf360c6c29167216342c44745167a2ce45b44735199925a05a28cbc7c121e5465615282a71129464e781904706520e528c8c14302d13af64278ebd0d85463e2498f00a31b411c7e84e4d87c20b9272bce571c9a23b28c5c16907b2206442650ef872604941cb8e1f018e43ba8c4cfe310463f2a8c2c63101be03442e290dc9dfb30ec3528c3c9de3313462786b30d5e23b2899c00d11d5461e8c3824d11c2094c8998ef11dfa3bec87d9101112a3d2c46a84692309461e126877b11c1461607d835b038a460e069811ea303235c6fe8dfb02e545fe46c80b703e945f689d81f4a2f715547f0517992860f8a8bbc60511ad45d60fa88d8a2e7238437585050dcd45c678d8f00a2df176c0a788d6a2db360c1df8d84a2d7032406c9046a2d3368c6d251679b063f8c6c251658a6223628b1c8e9214a44e446c867903e945863bd8894a2bf0874475515d86c63c0a8adc8d71072131c302515986b6049289cd13911d1455e0698043024d455653184bb14c9454e7898f00a2a30e5c7158392a29f049c4868124a29b01a412f514b961e15d458851498ae223b2875d0eb0249451619b833b11ce1f0c46f5133a2661a2c05b8ef71df645128a3c18111cd45160da8137030207d489d88e6a2872384372899d0dc5450614c829f1dfd44fe15a9120a27b109c46a513b839a072c0e788e911ae44e6411912aa26f09fc473513583021ef4473513392fa2362898c22511fa3efa897cf391ea144b60a28168a25722cc474512984fe0b9280dc6a92035449e61d86ad187944966268c4f042e08844755123a23e0a5c14e90e31dfe448613782e6a23f0ba4172827721c5440688090faa23b051403e81a4a2370a7c87151198236044c1cb511780b6019c8715115895a12e4780511387de3bfa888c823116d443e08f8939024d44367a5804b21f5442e137827721b5442645a88e8a20f050c0628168a20b208481151038272174446c510191c2259c37550ff91d222bc4c988b4a1fb23a441188b4a1f71b9447050f9915e23a287bc69912fa1a4a866c1db219943d624e862f00c214c485c50f38aae11042ca50f1872e0e4c72190ef9c563c0a876c8e10472240c11f50eb92020482874c7c50f7a0e6a873c66b0282235a872c06900ba438e15682b31dfd438646b860712ea17fa86fc0430192047286ec4490f8216527f0c3331fc2237a86dc07d01023bfa86cc8e70e8e3f8c42950d7833e373c0d150d591b214f43118696a1a71b2c36a88eca1a323847618ec90dd5433e0eb81dd11b2433633688d6a1971cd439f8f00a19323343f18890a18f0a5415682eca18b02140438efea187084c1c083b6a183199434b50bf83620682858d0b11062235a85ec23711c142ee0748f02a17311243a584d0a14723a4418908f214542de43083f111d142d647387bd1fc6) (ReplayFast.packedGroup 6 0x2eca6dfcb551b7d3d167a28b3c9f433d1459d4f979f2e3e8279fcf3f22d944be8978a809e6f3cdc54051679e6e459a90ccda11b493e264de8f88a3df26f48f7521fa43e356a8d0d1a11ab148169029218a467481468b5231a40a34428d2d1a51a1d48668d28d12a447488c6864f379e6e29a279dcf371e7544be79b912ea3e736448f9519b9b1e466a797cd731e5d485e6b88f2e9e6335bc79851f79ada3cc28fecd2523f948a669191fca407330c90151a79982480a788cca51e21489e6518f109f7732847dd5209993e3eea7dccc9d1f71481e64d8fb89f6f32647db51f5992e3eda7dacc951f6941be8378c529f1f3e3c621506f9f1e30fa791cc2b1e45418e6148f229e5b309c796506b984a3cb2795cc231e5541a66108f2a9e53307c7944f27983a3ca2830d0611e4d3c9660c8f269f1f3e3c79250619f1e306a905cbf1241540b65f7920aa41b2fb4906505f97d64832907cbe9241d41765f3920ea4572f9491551a997c648aa910d221235148965ef91a89f1f3e3c91252219f1e2f82908cbcb2421468e5e49210a4272f1c9095201978a484a90acbc3242948be5e0922ea3572efc91751ffa3fe46aa916cbbb23553e3e7c7922ca3ff2ef47c7cf8f17413c7e5d28f8f9f1e2e42836cf8f172936fe5b58dbe9f672da47d9506796ce3eca7d8cb651f61467e5b18fb09f5f2d847d74fad96be3eba90ed21d1f5946b65ad8fac9f1f3e3c8d6521d96ba3e3e7c78b42a3f72d1c7c7cf8f165146765968f8f9f1e2c4a90dcb171f1f3e3c5804fa59f1e2c127d4cae31f513e9e5708fa6a3f347e47d24fa395ba3e927c7cf8f1f4547e67c78ade9f432af47d0516d95763e827cfcab91f3d3e7655b8f9ea3e347c47ce4f9b95663e727c7cf8f1f3547c655a8f8f9f1e2a6279ecf8f15393cee79d8f3c9f2b3e5479e4f8f9f1e29fa8b3ca831f1f3e3c533512f9f1e29aa7a0cf41225d3ef66d48fbc9f1326a47c451ef93563e22797cf2f23dd3cc679891669e5f3cbc8f84f319e6245b28fed1fd23f1487e90f921aa34346848ce51fda3fa47ea90fd21f243946868d0919ea3fb47f4833521fa43e41b28d0d1a11e3d47f669591fca43f34a490f51a19a4e4682901d20323fd48169029200a34b46948d15223a4464882901d20320b94816902905ea34b46948165223a4464182901d20319dd48169028ceca34b46946755223a44633a2901d20320d14816902906aa34b46948315223a44641ba901cccb240548166649204a34b331c8d25223998a488a792cc171e49482e90591f4a41b4834903520fa41e4822915d22b244d46a68d491a6a44b48945ee9228a45b2ee49164dbf9b7e47da7d9cfb3242d3ec67d892189f5f3ebc9184fad9f5a48ca8d6d1ad16b23eaa7d1cadb1f453e6e5588f9a9e6f3cdc7aa4f8f9f1e3e4a79bcf371e693e3e7c78f909e6f3cdc6e14f8f9f1e28847c689e71f153e267c48f85137d4a8e14192a18e9a237a72bcda71b523ef28adc97b22b53db605b8f6c9ecb017c7b2524386b2490a8a6cf17229947662aa91d8a38b07348e251e38fc6478a854c0cd2151406e78b901aa1ab02bc86a50c98cb6432281cd03911b140a681488d8a0a73c5c8294f79a19e3de2748ce911cad45e68bc88e6a1ef43dc46c529f9e26016294ecf1501854a6e0b988d6a533106c47452978d2e2362787cf0f0b7d4a5634d88d8a5271a5446c52918d262362947c23b11c14a3611288dea51722b44745289803e2352943c01d11a94a1630088d6a507213c473528190ae239a93fc60911ad49f630388d6a4f7180c46b4f099e12114a93cc6e911c149de78d8762a4eb1b8c47052739e421f5a938cf13091d49be36188dea4db3c64136526b883a23a2934c42311d1499e37388e0a4cb1bac47052639e3a1e727c1cfe31f0549861f188e6a0234044473525f90a2239a92ec42d11a9496e21588d4a4b308e447052579e2e097a92ac23f11c1494e11e88e0a4a3006c46a4f0b9e1611e2927c6c711bd493636088dea4971b1446f4ee78d7e237a77bcef71dcd492609b83570239491e0dc80d302394916090811d01f203cc70f8f02a4870a842005241849a0e4a91fc6e111c148f63dc87b31e0948ee78b87209d13380470290ec9dcf3b9c74450b18c1e3fcc2ce4fe39fc642c291ccf0f026148de1509235849a0b927a0cf4113d146b68d68b80a46746b45c15231a35a2e128d5d1ab17a148be8d58bd2a45b46ac5e751a9a3522fe2915d1a917f548a68d48bf6a34f469c6045227a34e302a912d1a7180d46968d28cd2a447469466851a3a346340a910d1a31a0146868d08d30a43f4684699519fa33e351290ed19f1a8d46768ce8d4ea43746746a8516da2da35fa8b3d1671b0d466e8cd8d96a43346b45c35217a35a2e2290ad1ab17a9484e8d58bd6a42346ac5ec520fa3522ff2906d1a917fd482e8d48c00a413469c6065207a34e303a902d1a519a9480e8d28cd6a403468c68251ffa346341a8fed1a11a6947ee8cf8d48a3f346746a951f7a35a2e2a8fad1a7182147ce8cd8d989e8f3d1c58551f1a2da36028f7d1671b113d167a28b24a3db17242e58392a3d744ac15d88b69fc70efc7f188e6a3d303dc01f910ea3cf239c3a3861f10a547967a5804b0086238446a86a30ee21b828f1c7e50fc23f5408e51e180960d9c08e51dfa1b606828eec3b10742))) (q (q (ReplayFast.packedGroup 6 0x1eb43da8f049ebb2c447ae8b0ea783313c10d8c4ca77f183c46b53bd9fe6235a858c60f21623fcc9ddc96d0b3d4cd61d39334a773166c4c18594a76f38ac9dace471e054ece49280a2a763167c4c38598a74f2e9c9d353afa1b606729d6c85b26e14eae2af854f1e094ea67a58514a74f46ac8d44f1989de3c629d2c891132e226a9d1c85b1e714e86411861d21654e7e0219246a06b3d747909034a7174e2c4734f19a18a139c78c8f00a73b209c8595281a15a2644940539b867242029cccfdd0b394e5e1a58f02a72b411c93553938f624a0a9c8d00320314e3e3b68890a71b43140d0538ba046262494053898fba1fa478253879fe6209c93e4f999f3223a29bdc57b26f54e1630e8ff326c94e0e63e822f18f54e0624a84a71e0139ce42e885b1fe649f49428e731d723c029bfc8e711d2235c411902321663fc43c587b10f6e40647a1c85b1e853aee7668ebaa6fb342468582af056a3bfa9bdc5791e094de63bd88e0a6ef3d2c08e53758eda1de478091b5092a147a9b9c77111c14dc60e688e8a6df3d2c231909711c14db61b9836b1e054d5e0779356a6d74da427781a0a6d346d4780814109ce06829b3c4ef09ce3c029a5d34b11b14d962ce89630b2d4d8e7a5851ca6c3050c07981a2a6bf1f643ef8ff2a6bb0d74470535ba5ea3c0a9acd2851ce649f29abd15f25194d5691991f2a6a7137c27488eca6a330ec0fe8c3ca69f2d0407d8b3ea69b24848ba534b826e45d29a4c1fb268f011c928534591ae3b4c42d8f011fe639bc93d53438f824b329a0c413072d45262b79148a5b34a0c77488df25b22674937533f84a64b8299ec8d7222a3c042f0927ea677411c7a990a4a67307e48254edb9db642b299bc43b0892235499988dea66b07dc92b5131a262237a977c59523ae4bba999c8e104964bf2998c32704960e6297dc05f25f54cbe230932d892e1452995cf4b013212643be85149bef116428e84e309d23c0281ed03d1bee424a994ced122854c9e86788e8a64b229c1be88e89ba7374c03888eaa647237c1259092a64307cc7e1531f8ed63b3428e531d8c9a46d428f531b86b64c5a98ccc7d18f64c4c36984a909663c0298bc24f22a14c566b08f531abd4c4e63e8c7b25ee1b3447653119622038c587530f81e6052c0d2530da2be38d491c530b875607fc82552bf87564afa8afc21522bd400e3c09002a17701cc0368efea06b40d485d5309802a0064849530781d238c471d859708964a32982cf1521194c0e07b80f311d63c0c6dece371c6a4a6c6de928ca60338cc78152e3849e4b8a97fc7c1259a39c297ec8e1008e427297dc49d00c6472c26852f9952e020c54a52f798fa1b6463d52f5989e087c626509da13a2382979c93b02d14bc62ab855b11aa018c0b452ef9dbe423a976ce851d0649f275dce6f1d754bae3dd9074a5d33a2c94252e7904645da972cff30b2d4b8e129824d25c22382953cf4b254d4b8646f843d0d463b9a96fc2e505d2381c7e752dda15a4a0c40a88291e014b068a283949beb4af41278e0705ca37d496052db9046235a8c7c4a1231d4b0e13892c2a5b3237c47387af25063ba492652d7864a0cb478152d59a124ad468552d39ac242346af52d19e96012c02192d0a10b421446a4ee1a15a3b8481152d1a27a1a8c47052cf841e412a84cc8e70e964262966c24f11bd421621e9084a56b1e1495a52cb88764752964cd610ff2357a963c2eb080a4982962c20b20954b0e1758dfb24c14b0613b8efea57f07fc92b52bd85d6252417452bb8e823c0295cc203209547e646f874b11be1a8c3dd843d23f14ade413925ea56b1e0c78052b389563c02958cc7d0da631ea7c8cc5f18b63cd47c852af903e42ca956c24f06720e4a7c8cc7318de32246429209240e32fc65e8f912462347c91452ab9d5e3c028ddc66b23754aa67a585b3023d4a9e2d9811ca253093c89452a59c6a3c0a762d23f24ce3aac7628f00a3f31c047734fa5805e10fc46a521ba1c63f3c175519d850e1d244735007a00e0d3409251fb8c361124269521d88be23b28dcc56323713ed67da8cb8a0db31a46414f1f98d231fa792cc4118a13ca66208c56a44348847945225a44a3c92917cba3245d48b65d1922ca35b46b45c951ff96562d12830cb2b16953e3e5818b149f472c0c58d4f3d9e7a3e8a7cdcf9b1f4541be8378f8f20c2488691091ff1e3e41b490e91fb233a486c7d28f3d23f147c631a818a9ff71d1c7fd4f3d9e7a47c279bc17511b13d067a08f369f2b3d047ca4f3b9e823cea7c6cf411f1941be7a0906e9f1f3d047c750619e824182910cf41244147fe7a091fe9e3f3d0478f506d9e8241b290ecf41243947ee7a091faa33b3d048ce521b9e82486a7d2cf411f4947e67a091f8a3e33d048f8512f9e8244ba8b3cf4122cd3cf67a08f3c9f0b200435b4f8b858a00d279fc86b0cf93cee79d8f3e9f1b3cec54f4f959f2a3e32897d12f1535459e8b38a9a9e6f3cdc54d4f8d9e6e2a8279ecf371e7947ce8f98d9e9e5f35a47974dc39ace3cba90bcd69242d48ce6b39216a3fb47f46ae5229a4523572901d2032465469e8d392329f23480c68a4f11991e3c42913cc8f244d3cd664692269f27318c63b4f5598c231da905cc6318f13c8e7918c4aa0c7418c6255211a422482a816d2112059468e8d1902c9f572e745d8516d973a) (ReplayFast.packedGroup 6 0x4fac92388e11bca1bdc9a954998c6642e4224874b09a6399c24e87c1037a526488185c50b821734344835b1ff2518424c849b11aa034c9f5924723ba4bcc4708f4b11ae1bdc25a84b9222a4d4ca4dd01d0a313fe61ad8633273e3fe446a5499a93205d446b54998c5e11243a584d30f8205f40c094978b2e52562fe92829ff31d2ca304dd99bb23fe2829c3af20a5524e3e0934321253ea68a283d7215936fe46c862f1f8541be31990a6a78b236432692969f23217c80c4e41824e390408e5447855a0baaa22d445288e3e42902d4472409488ea2392229d5b3ab49e2906e9f433e846df4f41a78a3d027cad3c51f2944be9e2912ea2cf4f148b34fa39d5a3e8a79ed3c51e793cee79d8fa89f1b4f147c651a7a88e469a910cead278a4882901d447240547f6a2291fc9f1f3ab47c75229a88a48a290fd445243d4686a2291a0a463511c91851a5a88e4692a48cead160d523e7568b089e8f3d1c59151c38546470ca444e419c82376c781548d806218cc2ca548b9fe6072c46b5489854e0a94448548786ba012c0909097018e4fbaa42ce6f1d8e3c029f7d3ef0725520e31881470282439c46b8823222a45daa40c7e30fca0472a3fc8190752239aa3ed0cf11d219ac7f488d6a8f7127403185330a35500e46f86a328053f267e480290b2d51e68da851aa8ef1c0438283929f83239c39b861f10523f029bac65326e951d67f188231fa151ce88094718da21b24476546f8bee134aa36c63328c151ae474882325153fe67238ff8a8d3235423485ab09f216cc47085950b3a48ec2fe820d09ae3f248105467a08e5062a32c5892509518ea0c92b9208d518624b9460a5133774944546188761342a2fcf4b08d20472a2ec37106520e6aa2dc2050d4a237aa2ccc7d0dae31eaa2bc8e9253249ac71683e51e0551562cc85fd24bd514e1d692b8a8a34a1c7bb8dc511d5513e0bf88d8a5730cbc95c4fcd88763f32a26c5f309a5512e3528ee6a8931a7c91d4f97a78e3c7a7a4c76d1e8b21a444a5333a6ba4cca7d0cf471f422c9c7a28b0f12622c4279dd3c51e762abc7a48f96a78f32449e38c92a88f33949518ce6a88b355c8048d549e8f3d1c756cafd01ae2bfa9e2c9e50896278a7a2cb211e893e5e7c68f96a6a34d449e288de9d633ac4756913ca8874c1489c5441889213428f1c43b0aae165270ece1d026e478a9e6c8e70c66475c2cb93cd216550fe41092829c3b40540dd81371c394fb641191e69c3b0d843be89a111c20934025839322a20e5c85e811d024238749f6543d8e8e1d3c7ea5015826e4052a1dcc3b040a30f2a1cc203286f03748254e459c8a3c0a991c8df089610ec99181fb11a950ae2ce859726ca035c46a8045285550d6035806f1dfd50ce331869ca31b46344745431809610ec8d8942aa85f1f84470804b26be186c2cb90a92857112446f843b285550b63a59282a85723540319429889610eca06c8d503f64942735d25b1cd644f280ad01523c71f940dd87e323c650349cf80d711aa50a40c088e6a85310ec31a87bd0b324d7ca13c17511ad3f5612482a305c9420697988d69db3112446f5015830240543f787eb11c23b640dd824d072645140be86350fd21f7484085c502ea235c7f993ff2731420694188e722ea05d446b8823039a23a276cced911ce50743a2908111bd507695192349db31d1c3a79234a80b0a947fd5015837640540ba88d70302239c0be817f0c6a45d41b0940525fe3b649cf88d5087606ec94193ff283a1a3c26985fd0b32035c2a8811d1faa3c12a02c361273e23540dd901502fa10ec0ba88d70302239c31a91750e8e1d3c3a58ffb246a237c15292ff11c2093ca0c87e70fb60e4c8a88ff3283a0cbc2cc868901ae3f6ca02811d024a38f440c809d1e0650966ed8168a02b060480a5423818e4ed68a893b5072d405680a88e706c205d446b92ff1ec207344745421872e0da4877501586c2060480a5235854648d2a0fc82d1e0950769b290a91fe604747eac7db1fa9506e1999163849e0e4a80ad2a30376239c80a86370e8e1d2c15188df11c2093ca0c87e707260b9c8a2832f082623a4982916302ea235a8b1c8e911ce208c8b1886d216550661cb894b0735505e19988dea82b44542f1927aa72323a49ac9390a827445426a54119e2a3c12a07cf15208d503606691e2a81742cc4cf9022a77b1fa43ee81cb2779502687884009db70aac4704f99a19e3e6276cced91db5501e7f985df24f9501644b90b31dde209c84f540388823b9aa00c61d1ebd4ffe473861d27fb209c94153fb9e9649429fcc35101f204829fbc0d527eb031c82353f3869a3c0a9f8c0f3018e049a9ddd3bb0b3939a628a8e690a314fbe8a88397065a4ed29f6c0c727694fae0239246a6030e4c1ca8357069a4c027fac5630d56498a9dfd3bf1fe94fa630785d51fe94f9e2708a94a7cb457c89853dd8f6e4f729f1c24b06ba0e4a840c33321014f866b093051abd42c62aa90b0a7bf32dc1298cb4a60b4c147a953d38ef64f4c47053dd8c3a208c4098858a7b703e40d153d9989e251c62653d79876083461e53d5952e13b454a5035962240d458753d384924f2a9e8cd091a164f3e15f82bd1dfd4f367758f04a7971df43b982e4a79349141a88f0301e6032409353c798fa253463d53c598761a9c61e4f7d91c223543568f7ca787)) (q (ReplayFast.packedGroup 6 0x4dc84b558591ae560e88a84d6a11712d4258908aaaff3d2cabf5581919e3f0aabfc77d01421452abec77d2af73f7c1528514aaf3319c9ec8c64aaef06042e788d8aaeb205c4739165830245929dfce43033952a6432885f29524efaab9c18111b155c685b81a0aadf24e41ce556d85ce37ec8a054d980d25362ab5d10328be118c06988d4a3ab11048ea55699de64062ab3cf9922e95596a1488e0aac717cc2c484d4aac320dc2c2927caabf50a446f555d9ede237aaadc36711c155663be94789e5f1cdc25c84d6a7e7411c1ca9419064e4fca8d0d1a11ac551a67a59468a607378c98153e585ae4f9290fd21f1e5d3d1e7a38b38a91f3d1c59b4f3b9e76523a9e4c04727914c1e07093069b7b38ac6de4ebd8e663af2986ce3b26194b0e96188e6aa5754ac4745493a28a524a85dc6272175541ea8388e6aaaf05fc46c5089a1122362991c4492645514e1a99452a66b09f499a536f88c24dba978c55525e14b2e31892caa993157ca6452b786aa4adaa63c863298d3ea640c8fa8a553035c95452a781ae4a9aaaad2830bfa166289ec8d5092e44f2a33c13706b6519a9f2c8df015202d416c93e4a27b10ec46a846322793dbe8a287bd1edd554e85b889aaaa31f84448552598d631b4a928c66aa9f0b2c9344eb5a4963ad477353e9a7d2235aa95c1d92a55553646a84a50882421aaa5c3ed1e0553263f386a129915526252954788c6145277ed3d71dfa2382aa2c53109321452aa0cc930dbe32429b9d49d26e547b61c991ed2a81550ea3f83f3216e2262aa0c13f11b154fe2998514a6e70e4ca3f83fb06ba4dcc448553d91b214eca9dc8d90cc64a5aa9cc8e70f8218bc85655359fc654d2a9bc54d271154d685b88a12a6154ce46c853b0c623f0aa98c8e9219e3f2aa97c8d90c2e19ac94b5351a6a213429f6d3ed11cd54b613f88dea00b2e340a38b8ea9ef53dc802927eaa570ef47e855299c1e0cc4a4f552786d20d2c820552598ca4f647925523856e23aaa60d4c122820b9417482ad1f9d548646b911524f5547e9b08f02aa3b42dc8ca551ba4de267492655199fe6538a9efd4cb27be32f491455178ed22252974c8d710464ba49734fe99fd20692a8ac8a12045544e7dd9229197a54469038fb9278e3202a87c7b11fb9543606880df0b39542e0a381a0aa13093c173525d897e131492e550790421cdc8115505926e16e2a81d1152509540615a9500a5cf4b9c46b5501855e4ad47898efea9ff42dc0d154fd90ba3c02844c8d1211153ee298849709a13f961ae8fe4a9f314c4997500f91c21a8c8074dc99b923bfa741c24f05020b9276fcedf1d063c12a7bd27d1d8249faa7ad0fd29a553ce31984d0a9e31dcc44a52038a6e197490154ef84a60b92a76cfe302e249eaa75c24b06660e72901c7730a293cd679a8c89241232fc6429207197a480c64091f5197648148fe8d2120b24692841c181210553a61d38279053608248a650c5952e431454a54e79a3a524690f8d649f4f3e9ca4852b7865a0e94a1bc20b286d5046701928ea45332fc90192312451537ea6f8c4ea9c3126c78050838fd6238447390830c6a21dc47388c7117223a4a7087e30fd62384126887d0fde26343f487dd28224adca13817511ae3fcc2ce8fdd104e497ca0e84cf29cd509e31a85971fe6509a95bc7e30fba1fa44c687ef10ee21f447388c7117223a43f588e1049a2324a7094110c6a260495b85991fe605d446b52b7827e1f8c3f588e1049a1fbc1c983970c6a239c22488df02ea24f419788d722ea411c2098f1505ce4e2495192b6a82318d447381ed015e02dc1cb839302ea235c7f994e7130216a42cc85150892132c46f925f065e209ca089046a9cf239c2cb859d0b623f7428a88270996497aa72ceeb1fb9538e2cb89810b3153863f187eb11c209343f7813d01da0e4aa6fc6b11899537639887391e01536e14a82ad05d14d464ba84d8a7af4f5c9a888d4a9b3017477f52299a3e48a29bdcb1126f62c3a733c4d11cce134a92acb4102022cfa940d28111cd496646b927f132649ea876d0ed24b249547a5913d0d4e2352a6bd28329ab17f426954d389a625cc26a54d19a3e485e90b8d1d243d39ee2588e7b09b5533e2b7857121a63fcaa66c7e71fe5532e6b59057246553263dc881d24c5531e3b486cf24ed53164a088d6a93314c4a4c5171895e45c2a61c04311aa157496854b5894252d2a60c271297f0acc17354bd88260e52a4cd4991192060447354bb8972235aa5cc863112552de7f98598a96b445426950bb91ce205ca59549983025264473540986b650228b8c4bd22e242eaa59c8e70f821d2c85654b186ba4024a57d4a711c152b6474866b11ad52ae331866511ae52a61de88e8a2bb0d3c8ae54a78ef62242a52d3530a31528e1aa832d072552861a58396a93f0e541c98355208d3fe628a94850a3d525e84b81211baa4fbaa11c11d02420354a115499a93218cc224874b09a61f040ba817d0302525c46b5499a9323fe2a4ed00907254e3e47084b509624454476876908aa1b448a14f7b9ef645027fcc5cf04a61a242e685c10b8a440c31990b908921d2c2698e670f82518424d88d501a63fe4a3f88591f523b041c98f0120124e3a7fcc4990372126c24e92f30302078c46b9283096a44547b08fe30eda3fe41ab9009112a42dc6e0918c9ff3) (ReplayFast.packedGroup 6 0x534691891a529a159fe0cf8ddb034159f68818fc2acf70324079910eacf359147d7934f23fd59de7608f00aceb3bfc871826f05d942ae02190aaab6b02acada567386f2091c1ce4f8991aa47bc7c4800f002223aab38cf2918e23bf4b37cc8b1e22544a86fc99b25293ab60218ead21bd42ae09a90aaacdb0ee416e9260acd747d4b2054cba99645a2b34c35d2481550682e93a7a0d258e27f2c24d1fc958ae46f8c651de258aa793c7450dfe1e3aac0c53b2b013eb67d68f272c8a4e9a9efc5c52ccd537e78288df18ca112491e94df1f26165c62e8eed1fe631cc5db8c89242a3c4482e90692c7231646378c851f764f7c9038c912a821b6c925562b98de58aaa91c2b92a45599e46c88c90a623f0aae7c7712b9d528e12694a2accb3eb4b22564da0d23c9cb1c964cacc73d047cd56619176217caea54fd91ce22e4a7e565f86f648e2b2ec3b924c1596e8c683b91e05437e86f907cacb33c9cb2156579e02432c75f5655871210241765653928a49a28bdc5c522f559467eb964f0192443ab27cfd71e060d3409054fdaa0e53f4aea564dac8648a2b25c34d06ae3c0a915d22b245a4d3cb24d1ff2359591e7f994f6ab7b56f446a516ba0121fac1cd916b1f57010c08e4ead81b20472a8dc8690ed2224a75fc8df09a63afca8d4f359e5231c477e8c852a223204b1a91f52462590468f91a51a3a487e90f905729213e9e88588deaa4b239c3de95ca9dfb3bf4a92561bac363e9aaf5d5eb1e694016802961b1dfa3ab27dad5eb1f693cf6b0d8f3c9f37586c7cd4f239dfa3c8a792cefd1e49469eaf591a6a4434014b0d92209e533bf479450639dfa418a8d6d00523593e867d090051f5545b68028fa122d959168028b96ac873bf46225641abd632ea7a3cf4716a13cee79d8b1eac7f3d1c5a9563da00a2e62b1dd005173558e677e8c46ac6f3bf46245635abd632f2b19d5eb197d58c679d8b1cac5f31bc62a9629991658a2ae8d1fb0be6165ab00c2752c0142be1dc832b24c1373646a8dcd215d511615d878eabf323a403e95f89baf37546eb81a2a0e319848385229abd6317c62d8c75191248247889229288a32f4abc95d0ac5b54e43a188e6a05718b4815562b98aa58a66359513abd6544ab13c04b024158960e180cd2b21544e6439512a24f051403e81a0a623198423485169e93194c7a4548fa242450488f5121856644829ebc7e311961984a784f519ea2235a7d0cf47269e3e827a3cf3b1e8e2c749eb88d7291e4c4459353d79e763d1c8a58b1c9dfb3bf446f93d7224e23827d0cb511f41430646c864f2181588e46685cf1f89588605788d90c5a196c2e28fc4ac3f239c3a592830bee47eab0ec11d024237549da4f3b9e76586e56c853515ad50ee7ca8f9d1f3e2abc97c8f40a24f449ca1d88d4a6934d2446a56199e321472b0bc5f109ad58568a287bd27c5584e3be8771266558460239586ac1f575444b877d266558367f59174ac1723240579174ac1312740b454cba99647cab03c3331ffe093c930841105cd58167cc866322e93bd643288949df33be477a912aa8273a7c7529412a92f011c1ae824d292d553646a855d2a9952e63b494b8ac073f3cb00c3bb24c152de91e94b6abff4d3c5a453d998be31cc63a8c6527b23162a09d0cb282557f63679264abf7440c7ec5449a196512478054e7a462469468f94e6abf302048718eff2bef0eec7e54ef39de62252afac3b91fad49ce3f99272abe721749b855f1818e03547819047064a0e6aaf7c4ad21953d9629d87451ec946de03391b6abdb10f4a7d55938ef6564aaf5ccb704a632d2af4c8d9077a52ac46b95e78c2e4a52ab3d1032ace5582af2cfed27fd50ce2e29432aa1f1f743f48ff329c6543c2cf54e58b2a5394a7154338c9650caaf1d0e324d557860658f02abbf3f5c87755ddab2223827c8c8e90ce63e42aedc8e70f7a5002aecc5cf0c2a1a72a00d40111cd556e231955aaa07235c4148ea51d3e187ca8155d7a6b23c02ad7c8e70c3256baadfc5152b7e4242777c8911dde225aaeac89713422262757c5151d5e3fe2ae9cf6111ad574662a920718e2321283bc74d20ed573e4678890ab9b172432a869ca13b092c84e51d1917a47427bfc1cb039a3dfc46b55cb91ce231cae4c7472159571e7a5846920f15716163926aa8934074a2455c3801a4a7aa5ed5a52979570695182ed049e1d2c46f4e1591d238541f2918cab7f1ddc8da55bd9ee223f494355bb8cc64d82adccf4b0a3d56de208839ca817502c473539d91ce1ec49ce5159a20617148ac55b5849e0a0415282e4ab671ef48594dc986b650626fed3eb11c138267048dfd1b914c9e85985f50b394c8629a91032641569e31295a32b4e4c9aad8c08b033956be47388231182408aad6c1db219e235c33c88e8ab5723a41f395a9a6c2463280fc77d05460a9480f88e0a81f45147f6940f0739569e31288c12b4619e40ed88d6a8fb0794881947d1ee556960f291031f864a544cd9326ab4714d40f39296ab433d2c02584970a29567e30c88292505567646787711129566ea8d88deab33128ca2454bfa32a0b1c85b926aab2f02acacb914104e652faacbc2e905ca09ec87155958b8a18bc7b9559388d21452ac8c04b212d563e32e85310d395636823918d1bf649aaac5c27f0892237a90ec459243956260be88d8ab0f)))) (q (q (q (ReplayFast.packedGroup 6 0x239c3a394d711c258ec1ab92ff2dbe197434e54d5887653549b256dfa8de587c21d88df2d862352a6bc8e72c6e50c4a6b942aac77070c8fe861511ce1d1c29d92fb2c72572ca3f91912c765b7c7b08871228a1f0499d963d072958ee3b891fd0386185447387470a7658e4b1d961b03e2405485b865d1129464606391909f67411c7d98f02ac37239cad493611fc64a0c8a287c1260258f612788deac7747f44738615207d572e473861527da572c86c963711c21dc497f900906ae226c85b95a8ac7343340f19290ac6f1f04b0a88deac5b58b447391fd0c2a14ec3a3817502f24a442fc85fb09a6408c21d947f2de223528fec8d702f647f2b1ac6ff28055c069b688eb06ea5c029b9c24d2c6547f68fe88d72c5b239c4c2853b0e8e58b4b78817928c22352b16c65d11ce1d1c4c2910328fe3ea4b169373049e237ab19c04b06ba5872b21c39522320c9cb274fb3864e0e529c1cfd7221d4f4677f93d12705485eb35921723e55906aa181a2a3fb235c0bd88d711ce18bc0ba903ea4470e7408a83949f6b3ed491151a7a34e47f27dbcfb72c813d1e7a38fb2ac7f58fc7d950679e8e419a7c7d63f20cd3cee79d8b349f473cec5995631ac622cca7cdcf9b1f453cf679e8f8ea4434884b214fbb9f7658ca7dccfb92c693cb679696369e573cacb1c4fb39f6658ea833d0672c753ec67d8963ca33f467cb1e4f9f9f3e586aa34c4ff28d1391e7239302aacf20fcab353c78c3e4f1ab03d60711cd52a67f194a8a55f4abc47355ab838a56aa6dece331b793af675e88e6ab1b563447455638b0e558aab0c58f2ac14f169e288d8a07f40fc46c56df91865b7a7c1c7bd1f0545ee311917a9d4f3a9ca0950afa15e239aaccc73f2b31567eacf88e6ab2b565446c548d805a52329eec8b927b94cae29a932a9b9b035c2b35293a526236280dc4a120355b0e1ab96c2ad5b5ab446c4dc79b8e3732ad1d0cd2b45514e06e94529fe31974aa8c77b2aa1471e85b91c6a6ff23a446b866b11ce18bc9bf8ff12521537680496b2ad1b1ce4b464ff1904618bcad790b31fe216149ac4f43ad22226c7a194dcac5f237c63393c12c5d5c263319708adff2174b7f50699dfe4f04835cf4720ce58ec5d6920120be41acb1b8c5d18e658c45998b4d233e58f45d4921520ba41a4b1c8c5918de322c7d0902d20c63e4c9138d192d125c1ca1d95132c3631ac58c8fad18a95c363da85630b295c2e047819cae13193cb5652b3a5624acab5ac8e100960d74b5a57079a12540468557058ada40aab81c56b2055459e47495011bf2459c80c570186da3c0ab7fc7691135406e3a0901aa78b14c49e256fd8e8e53caa92c8e70c665492b70d6e109a21cec88a564598e64f646334faf9f5e5912b7dc64f1de95be6a8891f7233540fe32e903eadef4654b55556991d2208cab4946aadeb051c87392e6ade7035c0668598a79f06549e756f18386034c03192f2aa2f2174a8b56efa0120472b76c0d325e53fbe47484ad222a400c7f756eb828e05bc7a85393903e4e4ab74c5c723c55b9e0a38168adcb540c99e5209a41258cab71d06b2c6d4c6604e811ca78f217442d93c6a5674acc98c566f98d659bab70c4d512f2136ab6fc53b0c2e392aa73c61f0cb614c472553c7a22a4ba47825113a226477a8b3d0b723bd3b0e42e88951d864712725c66b0d3944be8978e4b22cd3c4629684b109ad3eb65978facadab5b54b1b5227a44e3c449e38c88a70723846499382a3eb3d2c85e52eb91ce1d2c9755037a06e2362a88cf291dfa31c46438c812a2247d4b1a964129cd40de30a9036adbb23643069036adb71ef49c256d9836e433477f83eb23bd4ace25b92b2adaf216c3f890fea87f239c39b943eadab417c83556d38ed2463a7d6d64316923eb2b53d6a723513e0e8a287c11f06237aa37d46f25053fd64098ff4a7bf2364316865b27bd5b46a3f92f2ad6314ecb589028ad9f216c44a541fa83e3d42b4ccf412d315b363ed87e71e094a4e9498985252d59863279660ad9723642e2865b1ee54abe7828fed255d5b269d19018ad8f06c403f80f703495b1604581a4a20b239c78094dd2209485e8d29216ad87036495c56c19fae5b047814ff58f6e1f9c7fa56c187da068a7d5c0d31f555afe063964ead7b051c93d56bb8bbe3fb2b5cd0b72ba95a5e7cd9696ad6f0c9c7eb56b5849642f2b59c1c32206034c7d54f8384960d741cc4ee9a506237c473926f1d7a3ba47c14fc791b214d47e396b1932a4a42b57c08b033d5ab67b9897725253e767ce961aa7fb239c3d793fca7074e0c914569d91ce1864b4e56ab824e064c05156a9841251429e7c8e9028a063c9e78fcaacc7598c7c756a7a3562d24b328ba6ad4b23643128fc2ad4723643128f72a7b70fa49ed4f458eca3d12b50c8d90cd6183494b569f81fe3c0ab4ec823281543e647490f9251621744178f00ad1b40bcb468f00ad333e6cb4c4e159c1a3852b41c1d92d05511e14c9446ad37010cb3d5649ac924892b4cd2252d2f3e3cb24d64924594f569ea8f40a40f481cb1a56959f363e3ab14d62924654f7e9ef88d8ad231d94b48569390c6226ab48c85d11355a3e88185cf22e957de47483e72bed5a3642e8896ad17483c9d3568994c645c45325687a1c60bb2ac0d58111b15a0eb4191dead0b51c48a15683829a3bfab40cd9d1cad) (ReplayFast.packedGroup 6 0x58b68138e3d1fa154f631a81772a7a235a77ec5c51b7d3ca67948efca10314ec3189296aa77185ca9d56e18a76185cb705015ac4a05f446c5625ac4a40548fe864f210258b42e79028a10306ecb1288e7202a18bc8fe864f0a761d1c97d962d2a4a173c3de947f0d3a42a43319080acef399cb3b501591b202bc3b988d9202a05d446b5015ac4a239c30e91fd11b240549d28815102606ec0ba81372c0a500477a8f452541500632991fca997532c47452a19fe65b92b12d62502f6235ab12d6250c2a47f432781812a7958960c088d8a3fb18d48fe96250b9e4a840be88d8ac4b4a840be88d90cba5602a17d2e111a95b460ca8fd0a54347f40d786352542235c0bd817511ce23643de87470a76173cae492fb21525b42a66c35d03f20354197904a9de7196c7799398a54347f495085cf0c6a14ecb1c94cd285e5894473874728024a0c7f192e511c250ac2fa929102fe07bca6b52e591d21d1c29d85cf0e0e1dc4408878f06fa4b92b12c5cf0c6a060432e9580a04b010cb619382a99b4a848fe85cf0c6a44d432e9580a22706bc033805b02a6444ab00d60111cd4a8646c91fd0302239c3a39135280223a40e681af254202bc8ba52a1826e2362972c2bb25314f0e9e192e4ab93239c31995c8a3fb47f4950817711ad4a8695091fd299a239c30f874702fa236429d92faa99b061c8fe52a1a3fa4a840bb88d6aa2b54547b952a1a3fa06bc95088e7299a18d40bb817d125a061446c853b0e8e4094b1288e10ee23fbc474968d28fe441c8cc939111be1bfc79382bb1e86411cb2991e51fc60b8c96092829e870cc47a151e591d2411cb298fe3250645141ca839b05b640248f296aaad1b23a48fe88e7030a1d1c0be88d9125a18d486c8ee1250245147a1968c9d5b25140ce4f43ac4a23843b887470a7606bc70783571e860e4c756811d11be094c46a8f4b1e4e406c351843d24f2134c7649114ad1b06bc8fe892d228a401cb4688e923260b44b29568da3fa5894470877102fa236429d8635035e554c2c996389fdf5894470877111ce1d1c29d81af2b5e19ac411947f102a4664a4196f50efe3fbc793939111bd40969ef88e6aca723a482396532049533609a91fca543061c8fe5635ac6a23628fed1fd11b24a840ba88d6a5434a848fe853311b206bc0bf8175299a04dc0579174a7333fcc9cc5303a3f61124af8c5fd29c53d9633b867521f9533647387470c660734ad688e92802208c9f688151fde51942694fb791ce1ec49ff4f97acd63e5c7db55cb91ce1edc4099280a54347f40c088d8a3fb47f430a92a12b9614ec97d56358cb6171481455cbab96239c0c091fd031214ec49f92a1035e4644b1a91030b8a589ca66926105be0e4c1ca8357208e23a432e952ea99b06bc8c896270c2a14ec980824d11c21974a9788e9077253341ab8ead28c22352b13c32d2c4d58d6ae588e70302197481456278666237c0d79145064a4b5c7eb834d2c4e455c470963511a94a86ae591fd254246744738615093a018c033805f00b6235421d853b1eca1cecb7084db11be3c6c1998eff2be258ee49f9260abe33f8c1dd88e90cd63fba950d5cb11ce4a840c0865d20514a868ce95cb11ce06bc881893f23221d1446f833324c2093c98054cda08e53328ced19d254153360d78f031fae593c790834d22ae049488c94190736235412988df228a11048f294cd2de5572e3a391fd2b9619acb1686150a76060432e9296ab9758b48fe8615035e23a4ae591030b8a14ec97d95f111c21dc432e818107b60f5494b9191272256b446f963b1e4e0aec81255f1835e012c1ae93f92be25642ae5c65d2b95513621d944d26c9572eb16853b030236fa6ebcdd71c463ecab16d62d11ce47f4ae593032d1a44143a3885f2206193c33188e70c2a4e4c7af96372ac223842ef96cd2b395a3629b88e70e8e572c32791fd0c2a54ec473968d102651fc47493030b8a440c97d95e511be1f049418fe32dbe58ee2e29103038658eab6fd1fd0c2a4bec47481c3039a4644b6f55e5838657943be877111c25ad4ac8824b1c5258caaf2c8e7049e5094804834d06ae3bd47d98f152bca3c12a12c39328420cbc9da80c728494e460e191911e855a368fe95cb2606440c327861511ce1d1c473961b215a1dc4b1b88e0a607193c8fe86630c2a14ec34e55cb8a7658b48fe95cb11ce1854981866b220a51fcb46874711ce2054409882327263d7c2c293c727215a3647385c5220618543a381c311ce3d7c97d87c123223d0c46f51058cd6239c41191030c2a56bc85987390e6216143db9359220a5a3481790032d221a249bf90e8a607239c3a3865d0ee623a4ae585c52206070c47391fd0c2a4becb0d947f23223d0c46f87c125063f8c981900906ba0d5c44a88e1208e42dc37f944524d14c0e2e2910303865acc46a907311c25644b1380d5049a4ed2b0dc8e7112242b480492feadbf1a244749047204a463485b96df2c7b40241ae959d11c15b7e88182d1072d58ee06a83572b225acc470907311a93d0e7a1834d06ae093c7d94f43838650649fa832f049e0e4a9fac37127ea3f62ae5c8e723fa1854ae58137207d4dfe33588e7104618549ce937f1e860df443a9110a1d340248745533869a3ecaaa9cf1526c25b34aa955cb91ce572c0bf865d2a65572e8fe81c30c2a14ecb1c95cb28fe)) (q (ReplayFast.packedGroup 6 0x493e151804b0145501e46b86632df6501aae2c389032606540c795c5014541060ca9474ad3b23843bd900ea4bb232431a892d02ee061c46b925d11d204d4ac888e12d3a4104927947f102a466432e8e6722c1493e31a88c9125a061c0bb88d7026a5644470925d2d3a410447495af1ff61974a44569d826a564446b88e9104619ac4648253049e237c3a5969d27fa51fc4098815278e466480c81472dea438488a8ec9249e235485580430cba4024b7b524f91c244543b488df0d46493c93c900926ed497609a925d29aa47e446a90ab06ae0d34b4d9192a3f3535431a88c9125a061c0bb88d7026a5644470925d208247e480d915328fe4dcc46f874b1ec245148838393072a0d5c8235153ac4a5a74a8396ff22a6237aa6ad25d23f224b409a959111c205dc46b818711925894a6a92eb11aa237c021948f2b7a3fc46e8947f02d149760bb88d723f2208c335892d026a5644470818702fa232431a824f11be1d2cb4e92eb27fa3d84a3f8813102a45148cc93c7028e5bd487091150ed2497432e8894a49f238488a876911be10f4351924f220248fc8688e9708b622dc749938ea4bb40243ed916b110e5b3408e8edf2a5e3a347a5925ca3f304d48fc95c911aa42ac1ab834d1ef65a6c8c94f7bab9223548558357008618d4464892d030e05dc46b81352b2223848fc904102fa3fc4a3f91990cba39042989161252e42dc86681451ef65aaaae4d1f929aa5724a9e5373a33204d4b128339291e5094803814926e554f64968135220e03b4803839326e70d5c8c955c98c6a2324496818702ee235c09a959111c24104a3f95c8a9ab24b409a959111c22324a6a816928fe3fc2820c13520121f84a4e904122a20ce41988e3d1e06237c78a874b27fa5b328fcc92d026a5644470817d119218d48fc88d52156010c80483852b9251fc8cc865d0a62458494b90b7219a5714b5555c98cba529a8fcc92d026a564492088e09f0b523c46f54d58c6a05f4496962529aa440c7c288e123f20514a4754d5919240ca7c2c2a300965aaa727c8df0e963d8275fd0a9220610ecb7980d5018e400c47493f72a66508491188df069a4b5c3a586a31e064b6494184d31d7e500cacd8e2f0bfa393c37b8ee91f033e047c28834a007042c08193b4aa6754cca124e6790ba520aa0ed625283a14c4a304eeb9dd65b327afc24d2c6547868719652a89f4334945524184a6093c9a1940321b31d2c46f5627a1ce3ce2844c65b211141ce05785352522439c0a28f4ca597035c06680d3259623527b3ce251f7d430e7358ec49efb589432796612baa23a44349153a2a6523a712ce251efa430c7b356b1a166475c9e6881f2d9a216c44d5081adfe520ab33c8d90c62196cb33569f969a58fa79dcb191e754e1e3288869112556361f38143028a563276ac8d71daa4e1ab12d625118e233c473818111b149565a08b3f24aa5a7ab12d625038e4204473818111b25ac488185c506b641cc196832506663f6446f80c70e8a589a839d08111ce06240c088d92d621714b12957706b65acc46a843b220605ec46b83a1038e0e4c8398401216e46ec1f388e905be49847f190190efe1e0486c5073854a589286cd18f2dc15ac6b1281c72102239c0c088d90c6a5ac40bd88d7252246ec1d0835b054a10028f3c4490f7e4ee2b56c64b29565ab2b58d0812d62239a840d08123ce43642e29572a1b3479cab99625038e4204881835b1f5623548f387470b9e4364470941b20e54366b12835b23ce420488187470c66071cb5892fb21b24644b1385cf2481479e8f385332102440c31987472c4a071c2e288d9289e3cdc46b91e127da3d7c2c884d11cce3acc80180af10e647148ba51e1a102440c2e2962511b2071c47481cd015e45d28f3c6330e8e14cc97d908122064364b1281c706b646447d588d523ce23a48f088e120e64bfc1278f6111ae4bcc79b80d50b9e53528f0d1e711d242048819625038e4784ae480d511b2173c9b951e7ac4a071c1ad90d907ce0a9420056b18a7655caa6ad0f1054a1002ae4d081220618cc3a396371ebe05d446b503f8fd21f747825081ac4a0d6c840903f026e4bfa840c747210218cc86c95c9207e53548f188d52de2235c0c08f5ea9ab40fc84086330e8e14cc97d90d92c4a071c09b8fab11aa4bfca6a503f8c6640fa8fec17511b1574e46c957302ea574aae4c8e921b258940e383e7054a1002a6ad0a925e605fc0c088d729aa4a0a723cdbd1e054db69b081a326da391a86cd0d911b258941d0947f2b92237c3a386331ede477286cd625074251fcae488df0e8e18cc8ee87bd1f524364881835b22c54366b12874721b247f446b81750c6640fa86cc6330e8e58948ee90d922060d6c97f50d9ac4a14ec1d0947f2b92237c31990d90e8e47741d68f6f25225ac486695aaa80f235ca038f04ab1b563477f5015a1ce56a2840c17d11b214ec84090150c3e58940e3835b054a10041f391bb11d24a5c411888d030e479a840c17d2c4a071c80a861f21020eb43a391dd28fe0e8486c93ed11d254f4a2e83e7075e2364814929713164a42814c8e9219a54c489390e2a8bb23a406695ab026a0d6c86781cd1fb24a44406945caa7b14ec0be88d8a103562480a86630c9e05f4840501582ee235aae4c7c12b9147f6a3f83a12b5d5896b12817d23fa4054327953d2c49) (ReplayFast.packedGroup 6 0x4904801901b262a35ac0af9287164e2d5c4648d9b173e2edcb5896f52a6648648f992332d92319c9d192a310723fec1738299053e5404a6e8bdb2c8641a47a9944f2239537642f866520314e8e06988d50c6a10ec0bc94faad93034c46a863502f210ec3a594faadeb3adc31a80d311aa10ec46f874b29f55ac67de8eb70c6a42a40ba8c1302f229f492e80d52862238406988d51fea40d46c5934f203658949659241018e4c546b5815f250e2c9c5ab88c91b362e7cb3094b320222f6c46f8c671ff654cc14c829f243247cc91996b120d13ade943943111c2232431a96251d6e24fc0bd83e102d2235c0a390e7104643842b9856b2d9a5bd417282e70efa0a7c84093dd2d924e8c420889aa10323243a0884321015b2641193dd10b25b240a290e2adeb235c8738823028e43842b9856b2d9a18d4b7a88c904a64d0c12788df0e9611249ee8ee727461a7c88a87690cba225275bceb711aa010c94388c90c6a537446b866b221e393cb7d91450f821ef43d887b711be56f46ee916728fe2054b6193c72676399e1ce89390729459e46b866b2b5e1d049e39166adf758944648e4f104619ac7b090b30e964a8c7fd881311be0b9c14f8dd12d91393e9a1824f1c9d537675b88d528622384464863502ea4bcca3f865d0ef6537275bd2872862238446486352c4a406c7fa92411d6e19ac41196fb127e05ec1f0816905ca0b9c0a38e670efa0a7ca808ed51ea240643ed8419081e438ca039126adf74a1c75b88230cd65894a1888e124823fd480d86352df645143e087bd0f62237c7ae93c722ce51fc0b481471ea20514a4790a50ffa55bc8005167904619ac46496252b5e4a8c7fd82e70efa0a7ca8091eb113640641be900907393d76b7d87c111be45149438eb7104619acb12943111c2490480d88c90c6a05ac0b692f328fe56bcb308f5d25463fec173829f22ce3d9ab7dd2871d6e208c3359625286223849208ff5119218d47b090b3254651fc17282e702d24bcc3be829f2d92051c7a890e30832103c3ed96fb224d3adea1888e120364a1c464863511ae05ec85592f328fe3adc88d8f130cba53f288dc8d702f6451447096252482446c9518ffb05ce0a7c8a08df91ecf44c47b3511b91ae05e421d863529f53d76b12948f2d633c4c32e94fc9d6f3ef492e943111c24a1c46b92f328fe59849a78bdb02f618d446495072156319c46f81751826362c0bc8a7d176e58949208ff50876406c5938b571b362e7c75b901121664864951881f23e60b943be8299053e5ac488185cf1ad65a0cb7f889b1e02216c44f8f5d1ac248cc7899068ad074024b66949d024a3c5419793b4a50f232431a962511d24a1cb4188d501a6010c6e888df0f82446c49f94c1028a05a26f7c6632789374646a804301a65894a4795bd1b8e374405181690cba51fca4490091c3a5acc819511b91d2232431a874b29664a0c887947f1fc605a40a28193031e0654051911b1f955a0e94388e92862238431a968301ae4b2c0af80d301aa031c8239223228a42a4a9988df0d4644f2b41d28711d25894b41893f298205140b45683a50e23a4b1296830f82237ca478def28fe05140b44def91d24a1cb1296830f82237ca478def176a3e2c0a281689f173ef492e943111c2406c47492872c4a1f0446f948f1e264be47c68d8b1b361ef4a658c670f6245145cf8b57164e3e2c8a596311f1e2eb47d092012422455482c8c91119234640aa94930e6e3fec7be8f010efa2f6c958934f00fa417c5a6929f1e46467c53e8ba91e8248547cf905d16323cb45978f93169259945d391ab23523cac9149659182607bc0f192ff072a554c712c357208d524e0aa943111d24a1cb1287c111be523c21d863500fa53ec94fcdeb00ea01ec03c929f2926004c7125683a4ba50c44708f8b250e23a446486352c4a5a0c46f948f1e264a04a3f814502d14a067fa843b20364e74940909f0e6e1f6c78087692d255a0e94388c90c6a52cca3f81690e9610ec474863529f658940a295969bdf50c4470901b250e23a4464962521564bcc46f947f2242523c6f58def2d0618d40bc843b29f53e2e94388e9119218d4b1288d702ea3e2c46a80d300865bc4855947f11be523c6e380a30efa1974a6ed03329ba22427c5c8d702f64a1c474943111c2232431a843b1f164b2c0af80d5018e411c9119119228a42a4b7991032a66587446f834d0e961a8c78192e125b2566c7748ebd1c5e1bdc7288f809f1750c4470901b11ae4a1c47488c92c4a42ac97988df28fe4484a478deb1bde3e2cb41c7371efa5a0c85b865d2ba93e2e46b863502f210eca7d4eb7ac4a523c6f78deb224242cc8568eb71efa5a0c85b865d2ba94a1e92e943111c22324129934304a2093c92088df11aa1d2c22480d300863b9c88786a5250e49447bb8ddd00f200cc7c5818d23e224fc1ea81692b8a3eac1c2818f2da147c6855910f0c6a52cc94191f128fe3f8c0f1924902d206548c650ab8c6a05ec979947f296550c646486352c4a0a8c02594310a62493c32e824d05ca0f8403d92a329f6235406990ab11ae5bdca3787c11f4d5bdeac39296a1574a8c464863502ea24ec819918b220658da7b4c8131ed14e16411866b119242cc40a95012ad251ac9c28f532206173cb2156c9a8fe20540b495012d914666880851324cd54ce88185cf2a65))) (q (q (ReplayFast.packedGroup 6 0x4a4488185cf072a0e4ca4e94871c4a0d5c470933b1ea6217442d946b0f0a589c0b480d311aa10ec81c5627ac4e42049ee55d1a07e061caca9287015614d446495d125963afaae8c8e9207e24fc46492870a6a07c4b1280ab2322565449383e105da0f7c31a8169028a438cae88e25220640ca712c3951c4a0e4aae8c3e1127e495c464817b11ae44741ea81870c6a1ef42e792912c72574446f933503fe080447095a911aa3fd421d944d2db6385c39b88432da63f4a81fd595250e07c429a88c90c6a40fcb6290c120ee19aca9792912206461c46f95af02a2034c06a80c711aa400cb19964311c24cecb7a901b1fea21c49ce93c6ab5f2324b12928701565b1483b918711be07c431a85350cd64a44881952f104640fcaca89272b222384ad7947f10262054438816923224bcc0a394832c4e558479092832b8247ac3c187fd200255a41cb96839c323ecaad7c8c9230e237c88188230cd64e74ad7950721665a0c3a085850b225bfc88a8f0109b639b430551878e961f047b0507791924a1c29a863503e25b14860903f20ee565405680a70156235c49d918701a6035406388d520065ae486696c70346069485b808b21ba440c33f963321e2593c4709009112a1da498787c1217250fc8c750dd818e035406b80ad014e42a486e914511be488c88597011c86391ab5cd28703e2232429a86350cba4a5a987c8df2c86442c6de9700a30f235c49d88c9250e14d431a81f12d8a4304979947f230e4334987959111c2023432e96b903414c3e31a81f1220640ca8c3d28703e2232429a86350cba4a5a837c0e711d55b1681f90772b2a4a1c0f880ab0a6a232431a88e91d7e5b1488e906f219a026c32e910f264203ccac8811d11c240241ab9161208e4e0c85b83951c5a56a2b2fc1332cbd41be31a865d252d597e077965e9d7f23a431a80d702be4fdc06980d5244623548a28ebf20de23848819632ad8b235c49d88e9207e565494381f10a6a232431a92f32d8a43348c3808d0cba4c3c0d0932120aa4024aa15187a50e14d40f896c51192235c979947f0c6a193c990959111c21904aea56c5919218d432e9296a07f4a1c0f888c90c6a173c8195077ab2a4a1c0f88535119224b40bb80ed01d6235c88e9077072a0e4c8038357207e433433588e906e2464c9c18fd702865b1281fd28703e2232429a86350cba4a5a83bc8c9250e07c431a85cf206557463a584492ba142ae31a90ab2c3e235a81cd01b222a463c26d544b869a3f62acad287012e4a1cb129343059e094c05680a7124e565446a80d30086093412782472b82443c47088df01de1124a259450a23b193ca9d54e79fae0672943d2871232018ca73809f1ff5539e31a88d5087653eaacad241230b09344705287919218d4b1292870a624614aca930311ae4f7c2e287c1286607bc0f194e711be4bfc474948f02224472981c17527bd56569a19185a50e18d48c285c5215146168c292872b2a14c432d88c90c6a589498193df0b8a05d40c081e30d3a235c33586632c3e23a446f948f028a449c0b4947f2a864e74a9b9326a6074a1c0be85c52ccd461694395950a62232431a824f11be1d2c97188d5230a4f7c855817d0302235c9819282ab2b4a1c32d88c90c6a58940c4817f02f2061446b85c52b2a3bf481c9037219a23a483b903f2686565c086911ca07f035c47490cd0b8a196c46496250b3a4c9c2b585730bea204c81f8f0525064a8c8c3959705ca5474893518781ae196c464824d230e238423485b8a0ef23240bf92870cb605e446b85c5206e23a4b12907726861f04acb88df028a3a0c0b4947f203d41de464817f250e196c0bc88d70b8a40dc474863520725654866962520ee23843f591972b2e0514893954302d1465e9438635119205fc0bc88d70b8a196c81b88e920ee565433390cd1dfa093c46f8635030a465c46a825311c21fac0bf817911ae40dc4749595031258940218e7d25464ff4a5f846901465704838877b00fa438ca3f923f0d4a4532a5fc8e9203e52fca3f9191208d4ff6b1292a30086238447493fd01465704838807d21c651fc107914ca7fb0d5c12988e10fd61df480f94bf28fe0e1c1c4904b0d4a517c91f4e7da32e235402188e10fd639f494195cb27fa17d49cc94e31f92111c21c925121a61a948b9507791925894151824d2b2e0b940a2907723154a1e4649625286223849438eb72596034c06a80c711aa490480d925d02f60f7c1f08e4d11ae488c173829f0cd64fdc7a9950128d5497692e943111c23adc06988d51fea406c9659241018e03549438635262a235c3359385228a1ec491193c726754e1606988d508764b2c06380d51192589485496f31ec2440c9c253159f7a362c75b80d524ba50c447080d311aa3fd49a780c725965894920900320364c546b58151250e2c9c5ab8d9b173e05e40ba903514fa304cb5891450f82488c46f8c6727ee3d4c90c91f3246659845ed90952dea2edc83592f527823c0c86d93beadeb05b4a7f933aa12b589414f827705c95986b30883721295ac692e943111c23adc06988d51fea10ecb1292cb2482031c06a9287119218d485496f322065ac47b093859fe61d2c9518ffb1e42237c173829f1f664e12b58cfbd24ba50c44708eb701a623547fa80d50c6a42a48818175182605e453e90351b164d3c06392cb2c4a) (ReplayFast.packedGroup 6 0x54e44bd874b11be093c85f8dcb214223626e5c8d906b650ba85fd15707e642faa1ac8d7253650d46e588eb01ea4a7285fd157054a071c85f835b080142fe8ab83a1075e0eb4a3f95392c4a49043a588df049e0a94ae0897b015e236429a92a3038e23249488fc7216641cc86690bf1fc6068cad48e091fae19ac94d930711ad4906a9c940522ad54e6b12953911b202bc9208fe722ae0a946df960b093a016c02f806311aa18cc2ab843b09aa55cc0ba8df511ae237c3e09454ac1754e48ab960b220636fc1ad92ff07ce23a445c95d29ba322e47b0560ba2ae54e46df960b1ba2235c30e88d9015e071c1ad813722ea4bfc854819102d137460ba88d8ac17455c1f98dbfa2ae0a940e38dbf06b610026dfcdbf2a7223648ab81c7026e582c45c81cd11d136fe8ab8dbf11ae1874a9c88d923ba3ea43de934320fd36fea9c817511b154e67f3865b119254e46df88d6aa7354e44748fe70b8a18bc33585310d3936fe7f385c50a6205d46df5539aa720f9c8ab5539aa72455c15281c706b61002a9cc8c922ae0e84a3f8fe70c5e4774a9c88df0b8a18bc7b790a0a48349040be88d8a48323249205185855e0ad48db52419fce17147f3817d0c6242829cfd0cd0cc6449a8f0c14502864782a24cf0109365122850c65920853f9eb129157054a071c7f388d9015e42849cf82e9248222e4474835b2696103420052419fce23648ab939f248245148c252419fce236405791570302071c0ba88d71ec223a409b81cd22e94e7e8ab8fe711b20d6c1268137273e238492088d4a14358947f388d9015e455c15281c707f642841748dd1118a22e4474934b026e4d026e8c63523ba3ea48c2d13520fd42867f388d902be455c9a192e3214223527f3d157119218bc7f380af230a0d6c97f9103206546168c28fe71ba218bc29a92fb015e455c15281c706b650be4648401285e1004979816911ae46ec9489103250d374631780af1192455c1fd91dd25fe440c8194fe78c5e455c7f38dd1286214c497d4dd18c5e23247b7835b25fe440c8195431ac4a455c0e382a5230a0b947f3943107c218bc4648dd125960354063940921513746b1282a505ca0a040e392f311ae3d844748dd1087653eaa18c62f11920fec8ee8f6f25fe440c8194fe78c5e3f9c29892fa9fcf455c46491852c4a0a9417283e111be54e4446862f0f8247740e38fe7286223841ad84010a6242aca17d2cb01aa031c854910321e142ae46f81c721564a4ca4c90a1285d3f9e8ab88c9230a3f9cb1282a505ca0f8431787c12506071c0bc88d7104623a4acb918b01ae034c06a80c711aa11048ea85952006440c1ad9420a31723240a2918aa813440ca044fe78c5e4614464915702fa03b47f385cf20654a1e2008195024946164649157054a071c129862f2686093c8ee88df230a235403180d300865bc40b488d7250e14d405580a7015a42e48fd84c1049a3b9c47086a51eee0d6c12391e9221e23ac6ef811ca50f028c0c9835b023d4616127934304a6500c8c24fbd875a05a271ece3d24d5455e0e19156a997532c7de5169a2d23ef290cd2191f79455e8ab9625250e2364057948f0e96237c9518fd511c21fac39b8741030205d446b863525e223a445c8823049e0b943be90950f6e20f4b7f889b1e02216c7f99415255d4256b1288e911b202bc46f909505ce540446b8823117242cc4098f851f324714ab49486abaf3fccaeb4f8591b202bc09b9174a5e34a1c46c81cd250e2364057934aa91f455c94388d902ea235c0bf817d030258940578635291e127402d806302c6054c46a92f108761354a2a93430f823e1446f88e91172208c8118815222a3c6c42e91b7227e4064ab185ed2ace167aa2ad555134a51527c2d62526861f047c2548fa50e23640c0817511ae02bc31a948f11d222e48c388231ec24e4c9ee88df204645149a187bd28fe205499d917525fe0e547cc93c722724c148008e232dd605a299dd287026e2362a47d28711b202bc0e6934aa2af4a1c46c80af22ae22e447481cd26955746ade8ddd1f65455e94388d902ea235c0c09625015e18d48ab806700c62354ae8874b0e821cdc95188df1faa23847fa948f11d2208c09b8e4f22ea0b9c7cc95012ad24064a43cff310ba575aa21c7f10fea427aa47d15700c6235494388d92c4a02bcae8874b11be4a8c7ea88e100b64904a4755d1a50e23640bf915700c6235421d849d02ea235c0c09625015e18d4ae584d5095a5744474918710463d8446f9023228a4d0c3de8815222a04dc97f8f1b22ea0e541ab91b71f324c1489f90f8aba34a1c46c80af039a4d2a8abd28711b205d446b81812c4a02bc31a9157026e45d47cc95d10e821cdc9518ffb05ce0a7ca2188e91046540480c956910ba3c0488a935925d23fcc7f688132165510e94388d9015e04dc0e69174aba34a1c46c80af026e45d47cc915702ea235c0c086352b963edcae888231ec2408c8a287bd25fe20541ca8357278e105ca2155d1a50e2364057813722ea0734474503f8bfa534a8abd28711b202bc0ba88d70302094c9a1813722ea0944727824d049e091c47488e111be07540e992410e96112446a8ee701a6010c8ab86a528a1565626493b0a50f4a1c4649621250e025caca9625250e02ac49381f10a6a232431a903f127e05ec1ef83e111ae0bb48c895d10cd6)) (q (ReplayFast.packedGroup 6 0x239cb158dbd02d255dc64888e1028a304c5ed817b176a2e7c5ab934f030e2c9c46b914b25f23e3453e91551e823e7c58c8b2f169259945d391ab235259648338bad2402417cb718fa1205a418cb188b4d233e2ea490a905d274e317c90591910a6a443c07c865d20664a4c2e785c10b9a3f1a980d1572c5649848c8824f2602589482d8927049e0bb4b15816922ae239c0bd88d7015e58846de862d0a6a4a44b1c90730cd6495c47481ff07725abe7eb96af27054c0688185cf260155deac89103206552d695194b51f9d36f629a911d02f6235aa5ad3511e3652d282dd15711ce416c6de862d2aee0604a9c96caaaef36f482d915711ce55dc196832502ba054cb855577a0b62f6c5cf8fa1269e2d5c8338bad205a36f402f962b0c5a018c46a941d11c210ec53e805b25f23e348ab88e72c4a05ec0c381812a72057446b8bb5164e304c8a59155240258c48318f4120be2d347cf96e3233e2c645d48b2f242a2d2482e9665274e2e9c62f91ab241646a4b2c8c5b18ea489cabb85510ac6421c9308fe32ada094c12788df0d464df41759117230a23a480c928b10b648f484f8ee524954df602d962500ce4df48ab8d8d11ce0a9404e96d92282366c1ab83bb023a23a490c92d31bfe47ca843c06311aa017c21d92a329f555de470806311aa10ec02d849d22ae55dc930956d049e421c46f557780c612748ab88e7254609fc97d88df0a0e42126decdbd22ae171431688e7030240ca6ded05b2c56455c47396252322061c3168dbd228a0cb4199832525ae237c7eb8f21069a55dc88185cf2d663d7cb27944b11aa23847a580d708821a8c735925b0b323a347a9819d02f60f7404888d729de37eca014f5391be2384351844122ae239cb128141028a235ca5b8dfb24c6206ca018253072e53047a988e90cd643e495a82e905ce09c48a0540391be2384351844128063ad47625577a2ae239c8c892d71e420c941969145215246e68ab88e7030e05ec9c188d7008623548dc93649b7b455c473962b232236f488195772c52237cb5580d701a6035446a8f5f11c21a8c89e56aba2ae58ac9b688e7030e36f4881905b232255dcb1488df089217342e0818118262f6c0bd8bb5173e2d5c9a78b2711ae452c97c8f8d14fa45547a08f9f16322cbc5a49665174e46ac8d4965920ce2eb4900905f2dc63e8481690632c622d348cf8ba9242a41749d38c5f241618b40b49591200e05144708c91202649847e3865d22ca4a4a7e3d62b22ae363447396251a324334334866b11d241641dd965b27b245041ab8fc72995404e0a2915711ce4a8c138914129f6404cb554dbda2ae239c0c0862d206546664708253049e237c35187b9299e4662b63c357069a596a7e3c4011b3555b6b12956d05c94db60c488e6a0b7455c473863502f606046f788d6ac53239c13f824f260249826fdc7db0fce52dab15d157127e239a97bd0cb11bd4d569aa9218ab633f5cad8964ea75f455c47382dd04e2400c9d7570ba7063f5cb8553d991be4f649138c6518b648a463792f7191658aa6ffcd191bfe37ec62682e718aa093c1c88c7118ca35acb1451b9a3723fca7fec38724d1512e708944aadb3016c8ab88e7228202741e09382a4834a8c9715539a2ae239c0bd88d700ce054ca9c5531895a124c26d4f4d9e9a54c2a9cd15711ce433433595f90341455eb129157054a54e49519241133e237cb6c8ffd11b15b66a9c9241133e237c127914522ae0d6cb6c9103101a0e4ab6cd15706b65b6482d9625248254e44248845133e237c95182a51ffa093c172853526da46ec46b90b707d2433405680a72b8220ec8a281c71f8e0f9c0a088e92d8e1edc3de8e71073a04cc6f488eb1b7a5bc49828f03221246148c856f1a2ae0d6ca9c9241133e237cb12824f228a416c424884525460a947fe82e50a6a4db48dd88d72db205dc3de839d0f6e0f9c47481412de2235485b83eb219a1d04ae0883b038e035498592f32a0246dc88491812e0a4232b6cd15707e6416e8ab82a5038e416c1ad8400a0b758948ab92412a722124422899f11be4a8c1528ffd049e0b9429a936d2b82071c1d78f4d20b54db68a29291220620341ad91629e9b4e7c3358f4ca0b7455c1d783ad2c4a54e495182a52482267c46f824f05ca02b405385351ffa57044228849228a071c1ad905b07260e7488192911f8e41cc86691df1bf64db282dc7bd2483490482d85c52db2416ca9c962522ae0a94ae092412206071c1ad94e70a6a02bc167897b285e02542e79422a9cf455ca029538adb3455c1f9905b22ae0a940e396d906b6100282dd53922ae0a9446c80af1ff55b668ab83a1075a51fca9c9625054a57049209103038e5b6447488c120b614d405782cf0e9625ec46f90b31046235c2e285cf06b64c6cb0e90c101160504a73505ba2ae5014a9c56d9a2ae0ebc1d695392c4a0a94ae092412206071c15c82ad21c60adcb6c8535015e02b4167874b11be17142e7835b1b92416c82a942106f64fdc20888c9224e05246ec911d28695b66a9c940522ad42fe0a180f32b624fc2920d5392c4a455c15281c7248214d405780a7015a23644bd90bf00ce016c031808911aa570488b88e911824a447e39073219a19acb6c81a52302235c1588de102ba05dc8f1936523d241ba85fd241015e23644649157038e0a949208535015e) (ReplayFast.packedGroup 6 0x46da980d30101ae455c473862d1bf617147f0915720b6233445d962b2602443446b80d52a9d37ee82d88cd2c564c0488688d701aa18b406b88bb11d2455c473818701a6031c9fb88d52a9e451419992d711be0d3422093b92de6440c2b58f5f072e23841298dfb2d39553e47493f7018e239c91193af1e060ee4aa79260a21b455c0bd88e6a60358ac82d88bb11d223344cc915711ce05a497986350312061c0c08b2726023f8c1e983d107760ee488685352b22171494a90cd02864be48238f0324d60b3c1a6839ca5f3455c473962b0302304c0c4905b13324c048868535117623a40b492f30c6a061c5938fe307a60f441dd83b92b221714af48bdb176a2e7c46b8a7d25f24a549cf86690cce4334b1280ad014e249c0a388cd1b1a3c744748d19269e0d5cb39904b08024acc6cd94cb1f3e434eadb82ec9f3f452c593963122aa3e547a08f9f16322cbc5a7963f175a480482f96e31f42468c8318b491f622ea490a905d274e317c90588e10fd6324429a88e920b2094c12782cf11be49ac352837b21a63fcca2c92292cb246a48d58ba71f5e47fc79e969d1f11434e22488e129c6167ca7687b30b6612d47ee8f0b21a6499aac8c8d7028e564472090cd0cc65aba720c53520b6266494a910301363902ac8cc13173e235c8a5963116ae3e3c5d68fa1176a480490890632c4a02b405389270a6a29f48aa8f9520b622ec4749059119a455c6c68d1906ae59cc82584011b36532cac88681219a198c3338669273e2f6c97c91e9269e417c7a08b4d2dc63e7c8cf8b1917522cbc90a8b4920ba59949d38ba718be46ac90591a92cb2316c63a9671244a48b48d691ff1e7a02340cf80ef11d63e24783843b092e136c9e884632566324491492b1262644547858f1704a65a1a959c24d040e5a1a9e8c8e1040e4f42ac8d05b119a0d5c7078f1d11ae22ec474899922ee438494a8f510972440c2be85830b0a5acc8b19591023a389446a88df11c23d2c12986a3267e1f6c861510da2ae239c82d88bb11d24c041dc83bb2c560f4c7f192f311ae05a40a386352c4a48d4a2388e1221a1fac9599199273e53048a08eff0286094c12784691e2e495c78188df1e421a9491f88790ed254842b585731fe648f47ee9262a333416c8ab88e7221a17140c086351332459494a52b3a0b658948ab88e72c564c041e9923511c244343f585c5117623a4a2383bb25e6235c0c3863513324acc3428669273e53048a08eff04a6093c2349257041e237c46a84490aae478c78591990b3d4ace2e2915711ce060431a9165252944368ab88e720b622ec4749301077258ac1e883d31fc64bcc46b81870c6a23344cc9625221a4acc34090cd0cc64e7c9b094c127063c0c12780431e420d3446f88d51b7a57ea959d625246a23848ab88e725e605a40a381810c6a45dc87092b3252a440c2be85852c0e401c72088df1e063d2c0218149210a2354a6084c3267d4ace8ab916511cd44368ab88e72c5606046098b9f25e6235c8a58187164e58c45ab8f8f175a3e845da92012422418c82d88cd2c4a4c041e9923511c222ec474944707760f440c4863520b245a46c68d191e3a0d5c825910d0d021a143318667273e2f6ca6091411dfe4d3c82f8253049e100478b820f169a5b8c46f8d9b11aa467c22491f32e062ea423184972d3a3c2c26d87db2566537a886d15711ce58ac98083d120b623341ab904b1e3a58941e9923511c23f8c97988d702d2051c0c08635117623a44cc917721c23d4425887db221a533c2e6853925294436b12923511c244341ce8253049e237c35292670a264992886d62508220b9c175825307121df4886811ca60358ac97988d722ae239c0c481810c6a05a482d88bb13324c0429a8f4d065a0c94ad885c5252a43340a1918cab6314d482d88bb133256c494a90cd0cc656a2ad8d10301363902a5ecd9b29953d3629a905b117623a4466899922ae239c93082792b160b3416e8f4d24d23f2c94a83712b4a17141c983571c4a39040a48043296a2352980d62b02d2050c8ab88e72c564bcc46b81870c6a05a482d88bb11d223344cc9301208e463493490cd297a4514199832525ae237c79084492b621714a728fe10ab25baaad8cf210c6a0d34afd54bd8c6a239c93082cb22ca52f2980d15711ce58ac97988d7030218d482d8999065a498413c8f4d260217148b292949e9b416c45d8f4ca603416c8ab88e72c560cb4930958b0312060431a816913324c0494a910320254c068ab916511cd4ebe79080d7019a488c069834d049e23541cd88df0876440c9dc8dbdae0648f2b15d157127e239a7fec8e922ae239cb1290e31ffa530282dd05b012e416c057962b22ae239c31696211b7a46449d788d526024514196832525ae3c841a695fb02a242a488195b0abf757ec8dc53afa2ae239c0bd88d720b65884b1580af232218b429a804301a6443c0b480f9031e1974819952f2d6623a41ab965aa603416c057915711ce58acb108dbd02f6235c8c8862d0a6a4c0406b80d301aa05449d792612bea440c2e78f5f11c258a446f86a3227957d694896390cd6068cafa88e8a75f054482d80d52c56455c47380af1b7a4644316853504e209e48ef93af0b9e58e2980d15711ce05ec46b905b0a6a02ac316843b2c5605a40a294b524c24c0404d905b015e02ac316962122ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5772880cecf22013b6e3be87db1db63bba968c77d11ce533412582ab2c2a3bbc44b9103281e54544744e3f912222741ad905ba16e100292dc8e72a4a1ef417292a32159387e3be83fd11213bae2cc8e8b1dd5476e0b391569dc3070c8ab88e7102e40243ed8fab023a3d2c46a88e722ae12643a590851dc2476ab12c1352559455e8ab88e72c4a060446c50a786ce2252b12c1c32c49579e33195e6ad5b5ab4af488bb11d15896b1290a701ae387c92d806311aa127482d915711ce440c2e280c708760ccc96b88df1c9238fc9688120a14f589406b8e1f228a496c03188d522ae239c19a862d214d589670f925b00c6235402f849d2c4a4b0c45d88e9222e18b421d91e322061714346924109a2249c04a92a31ee5478e03188d522ae239c19a8325065a23a48a291e3248202549c15241a28a018c46a805b22ae239cb1294c124824c62961ce1f24b6416c8ab88e72586440c2e2902725ae46dc04a93f0a36f46dc70f915711ce4b0c2e2910324b60c94196805b20b6589496f838b1fb146de961915711ce387c82d85c52206409c96b925b013a4fc2961d25b00c6235402f92c3087618b470f9145093a455c47391b70a6a02bc9488e1702f6235a8dbd15711ce416c92d8e1f2586018c46a91450c5a478c8db805b2c4a5b6496f51b7865a0c941c7838b1fb15b66961925b00c6235470f91450c5a478c8ab88e7013a0cb41929382a587455c0c388e69ee70bb41c5811ca633589488b805b22ae239ca6082eb071e0e2c98c4e1fa4b6057492d8e1f1ee6025c9614f739ee617148818e1f24b6016c8ab88e7053202747e7811d24c20d5cb6c52c3a4b6018c46a805f087618b482d91572c4a4b0c8db8e0705d64a8ca7d4f73a4b618b470f915711ce3dcc4cc88bb11d24b1c29a80af25f64a5495190cd24c20eecaf49112a58f3dcc45d88e924b6018c46a805f087618b470f805b20b64b1c95194faa58f455c4739625258e49841dd91409ee7387c32e925b0c5a016c82d915711ce05ec0c088d71ee65c2481b90cd11d20fbcb0191129c3f455c49f88e6a83b51fc85b95d52a862384126949ca4b7496ca0e8e1f01ae451482d915711ce061c06980c711aa18b421d90a92de6474c88185c51ebe0ccc96b88e111be392471f86a321e20484129924b25c5507692d915711ce0c94196941d0c6a451482d924f0cb6464496b8f211c7e57ea927d25b22ae239ca0e8169249e416c75a88bb11d2464491f4eb5ac423ad292dc65d24b552f6474905907ce59c4a5e525ba49e455c82d80af283a239cb11817b11ae496c06a862d11ce031c6fd88bb11d24fdc91193af2cd937ee29a93212a5e23a41f68eeca4b7455c4739625249e416ca0e892702d2496cb1088bb11d2050c0a283ed07de3f3c9308dfb080a0ee477f82ed1e06495c107824d11aa23842ab86ad2279496ea0e816924b6493a776c8e71c4a59b6b368f02a4b7416c0ca809b221d3ad6316905b2642065404d8126a4973d2c9258eb524b63bb474690c2a47f0fb496b541da2ae24fc47356238c5a588a6e7c8bb206d493e8ab88e70c5a493c06b96251b9e44a446f80d311aa4db4a0e88e10d4644f26e7d24f01a6235406380d501ae455c47381870c5a416c3be82a311c2373c8a2833325ae237c7248e3f08821a8cb79859523a6440c2e290f10242094c7a5924b247e496c7768e8d9d1a5b326e7cdcf249e416c85b915711ce18b40bd88d72e06597447488bb0cba455c473818102f6235c8b2952eae07035c4738187119a173cb8191e72a5959769fb80c701aa239c9d792231e060b54b2e524fa0b6373c0b4915711ce061c3169625249e44a446f921b228a0f74172838f0716428c2e290f311aa010c0cb80a2a147409c851521ba2ae239c6e792f311ae060490d88e9117619748b2952ea437373c8ab962520b605a447392c704f2486a927d05b216e493c6e781690cba465445d901311d1428e0928ddb25ad404e14c915711ce05148c891411f9e37ee47383ed07764b5c930524fa012416c6e78169249e23848ab88e72c4a1fac3ed87e71bf622ec474901321464b1c13c921aa147455c14c90a32601404e8ab88e70c5a451419683252bf54c064739261028a3f3a6fdd1571b9e4bcc46b8ff302d2051c3168dfb260223a4873927d1fc6498432e915711ce562c6e7818925e6235c0b481810c5a40dc8819012a603373c82d915711ce05a4b129301258e09e490dc14507de486a980d1570532428c9804dfba2ae239c3169145065a0c94afd530191ce49840a28fcea147455c47383bb028a45026e7d157127e239a927d15711ce5894151824d249e373c96f570381ae479c46f80d501a642a48c888d5228a1ed4b81843b24c24f0c7908f03215e428a82dd15711ce589482d88bb11d24c0424e805f00c6445c46a862d087637ecb158535124e134426d92a305da093c46f873f02f6235c88a8f1b236e0eec934838724c158ae980805b00ce416c45d88e922ae239cb12962b1ffa0f3c1dd9446ac57416c45d930100b637ecb1588d722ae239c47496252982018c46a911700be12740c3815d296a0eec1e99446a96b093c46f824d11c21a8c129843b0c5a22ec473926924c20e141c492a3296a3f3c99f84d50d1a3c6c3d991152e061dd4b66923f1e96119c08e562ba2ae05ec4734dfba2ae24fc4735447a88e) (ReplayFast.packedGroup 6 0x5a84aba96ad22d6495c45d88e922ae155424c86570c4617ac0a385c524b658ec86d88d721a63bb447081871d4e237c1279607023256dc1ce892708220bb2753c7eb0aaa17ac2ec84491d4e5664a6490b129723c0292bd1570c46495c83888e0a1b758ec0e191570cae45e41de83c3078a0e9c1d288e91fae436c45d8fe8ad5b455cb5085550932195c31195750bd617540bd88d6aaeb070c2e291570aaa188c24c925b0cae51fc40b95752d4658ec8bc81870302055c46b8dcf252a5ab447490cd2776237c127960702320424adb839d2caa068a9ddd3bb0be63b82b50d6a12b9a507c45d88e91192070c8ab86230932496c32b916b2c760ef486983bb0772235c4708eed030e05940c0816102ae471c88189392ce656dc842824f216e237c22494c3221e03e407985312a9a5694afc5673a4b623a449c9673026604ec88181c323d245ac8ab86230932195c29a80a7252a569447594510bd6529c2f688df09b640948e55451927204cc09d88e90386455c24c855d237a235408280f901e63f5ca1c94512bf2237c10783ef03323b8477f84bb2b85421692d90d311c2455c3118657210a56dc12788df0a62529aadbd5b705cd42160e191570c46126432b854f0aba46f446a8fd7287214c43bd88df252a224c22487db247a385a776c3b90776070c8ab8159074e0e9486d8fd7033a101c0d251c7ac76434c47083b90386455c24c8161127e3d64b0391c71e96010c46f8eed2109507e45d88e91192070c8ab86230932195ca0f85d50cc617ac06b855d11aa05eca5488e106ba584429896b3252952a68ab84990cae188c2ea85eb0abe198c8b5963b1fc652a49f487db2a3652ec3ba8892a83f05ec46b55cdad42455c311849924b6195cae685eb283e17548b5925711c2575485b94b711be5304474866b21aa44a43be94892016387488196dca983496c12781c322ae195ca609321217e3892a60d25b049e455c32b912929821df4893947d201552deaea9157093217ac2ec85d703861124a6194c92b323a9c780876910c62244a5b9009019a04d408e541f82f6235a8b5d1570c46126429896a2ab9b5a848ab86230cae17942a7855f02f6235cae6925711c257548b588e90cd6216ca0f516ba2ae195c311925711c2496c2ae88d522d6455c3118657220604dc82156a18386455c311849924b6195ca3f88170bd255d4b5196a122f2498445d818111ae061c0b088e90772529c46f90252c0e2354881843b0b3e3b6c94a54a7a2ae126477084492986529c881859f29ff17cc94a56a18386455c24c96a322f2498446b818102c25a847e188e922060ee4b0394feac2f585c81150d3854609341ae90d2ac0f581c4938f74a58b0d54962537ba0ce2eb4900905f1f462d348cf8ba9242a41747968fa123463c8c9d38c5f24163e6c5978b492cca2e9c8d591a92cb2316c9148c752ce25164912937b2d2d529e0d88f58acab249cb2a4f759ffe3dd4a0d55fd8d7a57f28b5c1b122d6529a92bd25b22ae195cb349321246957e60d0965b2bf2083c14f83a300ca495a8e3c1b122ae12641dc960729ff3d6446f844929853bb60d8915701ae15747ed900711aa0d5cb4d8eecab9b455c31184992546562c29884d0ad474a8cac584d0ad4b228c4744f59823a0d5c9c14ff78192036478154bb9fc60ef48bb94bb1fed3b6e2f984daac470f9c2005221a44248a2943c363250d496e8ab865724b6588c76d51c3a16e0f9c44c525ba2ae155492d53fb840a4fea92dc8cd22ae496c473881723863d64b5251c3a2ae496c4738625102e1f8c2e488cd0cae470cb5195cd29fe16e428785130bd618ec44e54ffa2ae18e431e85eb0a222272b51d1570a0e140428485b90bd6190c44e51c3a2ae195c92d88e7102e23348e196a5015e18940e196a329fe1a1c8e393b30146126484c88df22164f4c7ea852108d223828e3d6a524b6239c8ab8feb102e070c3f185c9119a195c7a5804b0126541447091c7033d53feb52925b11ce455c7f58657102e233431281c30fc61724a7f869cad4705948ab56a5a2ae496c4738625102e1f8c2e488cd0cae5a94b51916f22ae141c28085b90c7217aa8b7c8cd0b92496c47391570cae5a8c86686252d4a205c0e187e329ff455c28094ff22de17aaa7fc5070a125414a7f889ca4b718d492d5601a2f25804a56525b830223342e490329fef3fdc46b4edba2ae188c46691db0b9e06048194ee189ae25ac26d55998eea56628edd15711ce476c46c81bf026e3fac8ba51dba3b6455c47388170c4a23247708edb2176237c92d8ffb1ec645148ab88c90cae205c0e18e3f287a0d743bd88e0a87b23243129163220604dc819525b91ce2324127925aabbb17dc26b505b9122416c44e4edb9dc2455c473862520123b6c8818ffb25fe3d8a76dc8e722ae23243128e1d20653b8647388c922ae195c40b948923b6239c46491571dc242ec46f88170cae3b6c80484990c4a070c70e95dd287a23843f38e8b22065acc7ed92ff11aa17ac859843b1dd53a2e4738fc3099e4f347f6854f0bd63a2c2cf55ddabba070c47388c922ae42ec46f84990c4a195c40b8f6320464b447f68fe311c24bfc2a7910328fa17ac2ee8e8b20560a9446a95d52d8642dca8a95a89dc3402477088df2c4a577647388c922ae195c40b91c29dc3455c4738625019a23240e181351dc2)) (q (ReplayFast.packedGroup 6 0x23a446b91e1272e100cadd4ddb835a376aa4bc7350972534a6edc35d1ed655d429886351bb6440c08e94971e963ac26edc35d1ed614c431a893f0b2a167c7f094ff2cd2127424b8499026e23540b4929523064adca748ddb272d3daeaba85310c6a24fc06b80cd1ed624bc06980c701aa235424b843b21da23840c095e31c8a440c854859f1fc253faaf1c5cf2bc53ac646a84970a2a3ac428f50ed91aa125c231932d1d624242722d547049a0d74b0e8e45283655fc87688de9ed718d4a7c80d311a94766405913520854e5e12690e723c223a482383b9272e0e72a7fd6a309b613444259179030253fc46b548589fa136ca4284d0a9f355d429894f908c2125c21d94610a3e136ca42ceab29093ac626d84d11d62521675c9484a7ab46a49158bdb27aa5a52ad1c1ad1fae453aaa3c77b2a8d5016ac988e0ac43440c2e293f5072d42ee7a5846927053ab675681a4a47b3c8491e55b591c21dec28a50d58ef2126c28a50658eda4192799c5310c2e3ccab70c8e111aa1dec99651019da614628f0d0e723c223a2b0bc24d073d460e0239182a65b118c99655e98cba14c4af4963b1192585aa24c4ad097251228e6c7792399477e23084970a3d585e32e8531206657a4318963aad3706e49494dcf8cba373c8c655818b9a111c381845f1e15554632e88cd2aa1584e1238379072d573e3169032ac8b317cb2255e3919a3f0a86bc8e91fae4d8486b90472bc54f8e46a849d01a64d22990cfd7008e047a9e4c44911be10ec46a877d0ef646cc4708365279258d26fed0090fc61f846fe53c38892237c28a851b2afe394ca1490fd0df62382b86d70d0aa24f0aad0c04711aa14c4ad05303834224d40cd4e1fa8fe387a722d1511c8a0e5a9aad3e126a95806383878ea82f10ec01888d4a33b198caec51dba5623cd293ace352261437e86f8fc2acc703dc093522f94fa46ac9178bb7235a4554b3191feac6b10ec22488d511be00c47ad4e499e824dea92dd0cd039a4a52abac6352aea496c0bf8e49119e58d2aced1432b3a49d2abad25b015655d48ed4fcd9eb2031c83d54aba16e46ec44a565181b25942abac18924b541ee06a964ea4b7455c724925b11ce1d1c467907b0cae55d4a55525ba4b639247e68747233a455c24c853b2882237c19994ab119e195c1ad81c90742505c0f888d72c024a5a92dce4924b6455c24c853b2882237c1999303119e195ca55932127c62384ae7900928353f3692d8e4922ae126429d944111be233c32b94ab26423f341ad941a9f9b392429d91571f9a235424c94ab24b6510446f9303119e195c990961311224024a0d559d840a237a981ce49119e52ac98181f12c694c0e724853b22ae496c24c944111be233c32b94ab2642506c1ad93032b3952ae72491570cae52ac88181372b0152ae72494ab11ce1d1c8ab88172d3614ec24c88cf0cae1554b1a85eb02ea585c46b54abad36392446781812c695a6eb4d8e490a76455c24c944111be496c1ad941b23b558068ab83a124c243348dd960129561004154815723bd5a6eb4d8e490a76455c24c944111be39248ab925b0cae476c19993e311c2573c804941aad374c0cacece4924b6455c40b88e7093214eca2088df06664f8c470877111ae06c4a3f86572c52093ca4e959d2d3623547e6843b0f1a4404b7054418e8a5102981d1570932392429d947f102e505c26888e70892237c199827f22f1505e473919d0e8a505c8bc4e499c92455c473930321aa56d446f88c92175435672488e711924354b1090d522ae39244739303280a239c46486251ec6195c1ad853125fe07bc77e50d5a2ae4c0c15281c906b643540b38400a1ab455c32b8e4911ce232492d930323b643548dd88d707d21894ad19321015a14d41ad81c90932205c15290bb23b24bfc46f85eb1ed642b412791631b920cbc7d590ef028e3f8cae090f11bd2376446a8de301ea4a6c21d8dd309b5392698183a126060d6c72494c3117623a415283e7080139260e49302a98718d40c494c322ae195c2e2853103023f0aa61d1570cae14c4a619103026e3f0aa61d25b2606455c32b83a103920a941ad85310802506c46f915709321124b5190b92986048408e8e491baa4b5c1cd917924c2235c20181812a5e23a28ecc35b0392455c8ec967d1fb54c0e981914522ae195c31091bd0b8a45ec4738f63102e232480f8fc51ff545ee8de915722f64c0a8ded1570c424c0c8a2925b0cae46f447391db1ec6205c46495a7124e4c8486a90b32b823f8c24c90bb059e237c0e1832f2c662384aea90b7114256a47e8863b07063f6c2f551bda606455c31081c30666237c8ab84490932530c1968325237a4e0c49c96bea37b0ccc46f915708921264a61832d064a06c47eb9245237a440c7f053d99a3223a4a65905927b14c0e98196a111924db2b50d6a122ae188498180ab0cae45ac40b901f1d06237c3e09257246a41c44705257a5460a147b1516ba6da4c0ab50d303015606248ed5303a6065a8447388c922ae205c32b90bb11be093c8b5901f2c420b928b5d6a111ce23248ab90bb23b6496c46f824f1192455c31186572642205ca4e93e311c21dec4485303ad42239c4649157102e188c95190231ec6126432b957523b614c42e284d70d3a17dc98188d6aaeb455c24c85351f8a164426856a1ad4255d48b592571192) (ReplayFast.packedGroup 6 0x93cb639381216e22849b088e9231a388482a5381ac1e225c46a876d0ef24dbc9c08ff8ac833f647eb90092c815b1e1fd83ad262e3f6299ec5c521414aa647082a125f94a4e32e9292ad333e547ce8fa3169a467c5d4921520ba4e9c58c8b2f169259945d391ab2352596462d9067175a480482f96e31f4240b48318c5f24165914913962f2ce24314b4c52ab9e9222649558894aadf43547fc549ba36a526a949d2930c6a14c40c095e2a5274a4cab792a9267a179c0c096c70b8a15f40d6849d127e3dac0c096c7220614c431a92f311ae198ca9d88c9209a438299ec635252655bc95481810a625b1c881857d0b16136c2688eb9267a232488e817b11ad4cf6aba85310c6a24fc0bd88d70cc64cf439f88df066658a299ed4790eda4cf2954c1ad25515b1e29895e702f6235a954d2930c6a3dac49f9668a753564c3bd93a9221d55be94986351ed624fc0d6956f2cd3050c07996691bda55d429888e106ba4aa4b04877d266e521428f5669835a12742f391909bdb384c707877b1bd955be0c081ad252618d47b595750a6224fcab788c920864a5c77e91030b1a162c8269669200e23843bd96c7265a23548258f03202a237c13f824f24ea3ffa80ad0cd035a14c449f90b921ea179c0b483d52029412eb6183572096237ca3b86a50e963b9aab7c1ad252618d47b595750a6224fcab79043220617142c6858b209a59a4b1488e111be1dec99688d52c76382c1ab904b1eb255aca3b86a51bca435473492791da2595ab1dc6352ade410c881893f1ed606b42e2904d2c52237c298963b2a5e05ec46b556f8c6a55d429888bb119e23a4ab788d5092e5a8caa388e106ba40c4823963b29d6237a818c24d218e0d740d68f6b2aea14c431a893f065a40c4a519261073a081cad283bb0806104477f82ed028a1df49c6909aaadf22ec4748d8d269e06b494986351ed655d4298893f2ade237c0c3963b1e3a0cb41ab92c52096083c47086a50ef605ec94a857d0d0255ac8708514a52b22ec4748c1317b64a4c31a8f6b2aea14c449f929524b65604afb8d9aab0355d446f853111c256043bd8c91164e112463288cf11762abc53e88d7176a452c8aa86670cd258c47ca969f169a3e748b68b1923462cbc8318b491f622ebc900905f2dc63e4ca6793ab173e2ea490a905d274e4f64b2c91a923562e9cb328faf16ae47fcac984692d2a126c28c8f411e322a529d5c7b311c21dec22485e70bd24eac26d84d128921f6cafe55f791d20f9cafb8400a99f23843bd859723ae15cc2b894cf2d9a450c93286f7243958ee31a85311ed606b4224818711d24a4c823963b228a4b5c79083ed2a56235ca8c944b220656941e88dceaa331564a8c563b91d2411c0d68f6b2aea14c431a8e67049a23843bd963b07720ef47eb8f032176235c1f6834d1cd241f4ad2819f2092432ab1dd63b0596594aab7c333049e5b0cb1490472add4a4e31a8f6b0a6224fc949958b089210ec46f88d5282e0604199824f2c6a424c470820104061deca0d90df1f864a5447488c9219a06b4af490af21ae37b4aa5541ba526562c22488df0c6a14c40c095e3066658d4470877b08762354a0b824f2126080c9468f6b127e440c7ff941b1c6a0d347818ded835a42ec0a19608abef1df414e95f71bda01740a28169271a126428d55f7853a0a5c47490e32bee3bfa929c77d0ee60bb49298df91c0a5362949c181252553fe6ee8f70a5274a4c86681ad29fe476431a95750a62376c47090ed1ed624fc3bd817b11ae19a433588e929ee127424c8dc1030e16542cc91030b8a173434085730ad64134b6396cd200e596c78e83572096533cab5959ca9ef136c2f981870b314a4e0bd88d72aea14c431a92950b8a440c94981ad23b2376c47090ed1ed624fc3bd88bb119223a4a7b84d11e66127424c8f1b02d246440a28fcf209a58ec80383bb07724b3aa7bd2a329ee14547a58f5907720c9493054f7893a126426181692322051c8bb8fe324c24136196944b25ad53fe0c381ad228a476431a95750a62376c47090ed1ed624fca7f91030b8a16148269293108e4384b5190912c76521428a8f4b117623a41dc8f58a1c3127424c849b25e605a40a390e129ee3f8c78d9261028a3f3a826c5c51ed618d48a29103200e17342e088e12aea14c449f8681219a4134b63936122f21274248849925e605a446b90e711d2596c712877b1c165b0c1ab904b04a63d6446f956b0d4a379493c8ed12197432c7995179a28a2384b5184db09a2424473f884b290a39bcb1491790a2a237c46b945f0d7a1ae486584b5201251c4932504d8cc605ec46b56c7927e42dc97b8195247a55ac3bd9609aaea14c428a95452c1148f6804835b22c14bde2e2910322b204948049160a9ff45148ec86352aea14c46ed88e121da3dac49f90df1f864a542cf88e9108e4334a7f849d09221264979816911ae198c2b585f329a6050c0a292a324c20eec1dc92f707da0fbc967cf031dfe0d5c96752f7a54623a48a292f7247a4534b63904ca47b23a410782012cb648f446f52f79dfe435c78d96c325ed4136474904d20960b1c9ca51d98c6a14c4af14ddb9bb6173c31a91d9030e16526edc1871ed614c431a893f1bb61714a7c85950b3e3f8446a94ff256e53a424e8499049a18d449f835d2cd20e74ad28137022e437c94a92f302d2))) (q (q (ReplayFast.packedGroup 6 0x50cc22488df049e58e431a85310cba3f0c46491cf11ae53e494b81ef1cb953e6a19844911be239c12796390a6251b446a88c90cba3f0c8e7863529f2410c0f78e5d835a397472c88e72aea14c4a3688d501a6232432e96c32c22512c4708ded08b23ecc73485190f7a4d4c96e54f98cc606b433590cd11ce093c46485cf0b224a0cb618fe32c4256a480494aaa86758e472e8e591f86239caba853128da235406988c90cba18d4a19910329f2235c79993530a32379490e88e1212e58dca37969aa9f3239c29894f309321274a3688d501a6473c0d692f2ac7318d429888e728da235406991cf21fa534ca79849d093250cc2e688ed096a235c0d692f2a867239c29894f309321274a3688d501a6232432e91cf0c6a410cac781eb03de05d40b488d728de45149a187bd02863892b1ed63d023953d69b0918c9f87239c4648fc2a117115c84594f49f8718d429885c50cb21a747e1817511ae587c46f943302fa07bc0f5963929f223548e788e72aca4c9c8e887bd26864514a4e86590ee62054a5588171c4a3704b3f80691e3251ea993c8e70e8e3edc29885c50cb21a74b0f88df1c9653e446a93272b3e4a0c7f185f70bea135c2ce849d0922126c7ee8dc11e021d9ca9b886329564634a2994f0ac3f239c3e0961eaacb14c431a85c50cb23f0c0ba817d03de07c40f591cf2aca55d4298865929f2235446b824f224250142e2869d11ce034ca14900928c64bfc9938dc0a85355d432c85c529f2235412780d30a62235c89094050d3a239ca1488e10ef611a4ac996090a3243547348147028a448c8b08ed31e9e3c0439b88292b3e534c2c49520a8532354a1485551b82518c1aa834b1f6550a646a804711aa07ec9289429291a167c8a285f3293e136c24c8dc0aacb55d429886350b8a19647e1817511ae05f40f881eb2c7253e446a91cf226a093c890940501a65592a02c49d29b2536ca025565aaea14c432c85c50d3a4c9c3f194f911aa05a46e08145223e1df4ab291232192474c24d84910a62051488f877d11ce19642e28e4b0d3a53e446a94ab27865464a3792a30e6e0b9c78090e310c60a7444a53c3828e1964473857f099613047db92dd29da3f74431918d28a62252ab2ce172afe564cab251d38efa1f8c29885c50cb21a74334866711ce474c2ce85f50ae64a0c265957d2786204c7798810a64f239c2aa8817264d392e4608e4a9bd737ac6f9911ea3a31964473874723a20d6cb6351cf91ce473c464865d2702235c0af815b02aa51fc31a900b2aa2426447088df04963f040f881ef226a42b49518ffb2796387cad094809f8351fcaa888e106ba239c464909911be3f04aba865d0a6237bc8199089252e440c4068809023a4334856954311223d2c3a081a10eda5bbc78084e70a3d402e8e79381176a235c0b38b9f02be056c0aa86352016239c46490330a62197494b952f1bde590486688e92206239c46495750cba51fc2988e1b11be1d2ca058fa91fc620a42fb8fe5283a56a426b88e103423884248849b2ad641247804e1b8672093ca0e93611c495906aba88e7119237bc9a785310cba4a5c8668d9b1b1654bca6588e92066440c5ed8c1322aa51fc5578a7d164e452ca59933d23a2237c5ab8d19049e4164b4c83b3289659047098fb2a017239c8e788c90cba4e0446b815f02b651fc298863503e207bc0f194b311be4744127961b25464f2c44b900b216e451470d90b31fc6208cad494332c1d586e47390ad2c3658dc9bc51d191ce1d1c3b9961aa39f473c2e791d0a3bb5c1cb4c51d191ce473c46883ad2702235c0ad815528fe14c431a96390f7a42d48e888e907ce47748ce93612d814676298864d23394776709918ca39f473c46f863511ce1d2c3e088e7119247728e7c35b075a057c0ad91cf2206171498b8fd8a39f473c12783af075a4e0446b815b28fe14c431a88e72c72579c8598f6f1bde43dc33590d6abcf14c48e786352c720ebc1d6938111ae057c0ad816328fe239c7f188232bce56aa8e7c8c911cd435e47483e72b56435c7198e2d1ccd579eaba85310c6a239c32695e703e2078c7b791cf28da56fc92f88292b79473eaba864d0a621cdc3a08ffb236a56f43be909aa703057c0ad863511ce05d49c088c9239d56f6127835b11aa56f498e92a8ab7b23541ad824f25523d2c234945f023e04ec09988d511d2093cade8ddd1b8a411c7339457056e0ae489990e2ab7f51b446a835b1d3e126c85c94f311be093ca0b92a90eee56fc9fd923aa63b55d43268531263a1244a4d51cf8c9a51fc29888e729664cf482188df2206473cb0790ad271652bc2c88ec109a2126cb77560faaea193429887370e8246d4b779091263a23847a59096a39f55d4326947f0a62239c1fd96c7023a1cdc3a08f4b263a41948e756c791ce42b49a18e70a70305d4298863511ce4e04464865d252d4e060ba815f02b6058c0aa8635219a51fcaba853111ce4e0432e88c92066578c77e94b32206237cb6394af0e6e1d04b7784db0876505c46a93492c1e238485b936b21215bbe24b849111aa3c04b07876d1da622446f296eea95f42b42c894d2a7034e04a3f95750a62239c32e88c92066578c77e90232966440c26187370e82237c7fc96c71e96047484b9009295d4e06866947f2aea14c44738fe31d82197446490332bc63bf4a59910311be) (ReplayFast.packedGroup 6 0x173c0d695d70f621f043db85850b1a164446f865d21ce05d434188d72a06585441188e126b249f4876901d028e034cb0495c72ad6402491e93c7102a2242873c7c111be2304aba85312a5e4a5c46b90cd21ce093c9ed96ed25461d0441e94b11c6d5bb6a3684d111aa127424c96eca78b19949e255d791ce39fc47488c1239e14c431a95d70e9642e4af69187093a126446a96ed11ad575eaeb88d7208605d460955d78c6a39fc47488df11ce2304a1f88231ec242cc32e87410cd6173c12785c522062304aba85310c6a54bc0f881751ff61df4aeb916322a20cbc75855d7904640241ad889510ba216c40995d6a087237c82185cf0c6a473c73f88e9049e239c460943f0b8a440c59392192aea14c446b8bb7127605d486092a30e824f6c32e9297219a38dc804835d11c248f4a8b90b729c24da48484e3791be38dc75880d5065e4ce4b6196e09c6f235c46f8327073238dc71a8e3325364a347df9131282e235424b954709b623840fb91709d633f647eb80d701a6048446a8f4b08763ac29edc24f06b64c6c8b1832f0cba4a5c866866527b6577a860c8df0b9e440c473853128da235406996c32182456498d8fd6a183171446f85cf11ce55d4298946d11aa5b0c06988c1215a4a0ca1f8d6b16ae440c5578a7d1b16366c32e90c11ec6205440991f3252e2f6c5cf92f3269e40d49f088a1093a01a491984d71d5e5a248ee8f4b2c7a3462821c8e71cfe23a4460853102fa05dc46b865d2a5d5776aee9282a8b7239c26b95830bee2054811526591aa238437d87e10d9243ec9328f4b28b64942a70c49129c139fe47388c90cba18d473f85c12086563c0ba866711ad39fe73f969b11ce232432e8fc30a6218d4a31963928da235406993252b4206b484b555f8892557a992c8e70a6239fcb1c946d11aa18d47e1865d11925a6c8e788e1264a3c8c81992972c3e235c49d81ad2c3548a67d091a320c6317c905964518ce4d3c5a49665174e46ac8d4965918b648a46378d192bd61be4635878f18aa3a6c627561b91ce14c4a3688d501a6197446494632c1255ac1ad923d2c36205c0b4849d21ca1344a9a85912505587e298865d11ce232494b80d328c6587c70681ad28953c8eb4d8e7f2c7223849928fc311ce14c4a3688d501a618d432e88c928c6473c0f5817503c605f446b8bb51e4645149a18ded1c493c8e47088e70a6251b446a80d30cba2324a31905925063d8c7b08fe32c5a587c34e8f23049e237c22491fb21ea55540b496692096463497bd0b7032a4bda825c357209643ac1c390409e4755d429888e71192197434e8b5722962c9cb188f8f155e29f48aa8f951f3a2c645978b4f233e2ebc8b6920124223d8c5cf8ba9242a4834791946d11aa034ca318f6125063f8cb1690ad102a567c7db8e5b1cc2398c47093131922397c6c5961d11be3194a4c844923f63bc49268f332aaa3d5474b8e9b2cd23c9c9a78d19169259945d391ab241e3cb4b1092491e964c7487d904917b62224b668a952352366c7438f2b299647bc91056218cba4634b1090b724795876069865d2d8637b47d9561f81a6197447388c928c614c4b0f88df1bda093cb618fb2a64b239c464865d0a6218d437d95e30f7a173c3f0817503c64a0cac7881111ae3f8c4c9932529563f42b1cd69b11ce2324aba865d1f86473c298863525461cdc3a587470e8258e4b0e88df11ae2384127932d11aa034cb61967b2ba21bec3de85cf0fc257644088f4b1d3243eaae8c531265a23540f882e721ca07acb61863528c657447a58de52a8a39a4a128f011da648f2b3dc65d28c614c4af1967aad37239c46495750cba14c431a877d0ee61db43bc877b11c209341ae9463266e58dcb3b92a30e6e1d2cadc88deacef4a0cb3b94d29cff55d432e8fc3239e14c431a88e71cfe4a8c39b874b0e8e1d0446f824f2c72235cadc969b11c2587632e95a10e96237c12788c90a6218d4a31961d2596578c0f59096a8c7440ca31569b8e96237c127874725462324aba865d0a6218d499688d501a65a6cb6195d92ba240cc881967b835a37b4a258fb2aba3235406981eb03e207bc923910f05ce0d3487295d0abb355d432e8531265a235406988c90c6a578c2e795d90fc207ac0f781e3248e392ca55967b1eb20e348c68e3922615a6eaba865d0a624cb446a874b11be093c3a087470e6e23247a58de52a8a39a428a8f01093a3b4c06981ad02d2051432e85310c6a5b0c91e969b2bc61f840f8912322c15a6e0d694252c42518e09b9042ac73239c3a588df049e1d1c3a0873725462324aba865d1f86473c298863502ea40ccaf191032b725874470932d11aa034cb1c8ded28c558e68e795750cba14c499688d52d86034c31a88e7119205d48199103069a37b47d9561dab4253341ae81ad2c3956e63be876d0ef60bb478088e11e2612441ae90e3266e07dca4295b9217939fe47388c90cba3f0c8e785310c6a51b446a80d31cfe58e43b687790ef62384023969b11ae05d48199103035a425ab4dc5311e66560c224849d2abd39fe29886351cfe235c258866929a6135c34e969b0b06127424c96e724fd39fe2988635127605d494b8e7f09ae127424c81ad02d158e6473853128da235406988c90cba473c31a9639286653e449d8175206616447b181ad2aea14c49799609093a394c28d54f991ce)) (q (ReplayFast.packedGroup 6 0x2c9c85c946d0876452c7d188df18ce1d049c18f0d27aa2d347c9936725aa3d049948ed12cca467cb4a8c7d17562e9cb249215235641748d493a72cb2591462d8f29191231bcb388c81190a3eec09b8fb92462347c32e88d91f3248644748653036a06040a98d8b034a068407780f7237e366c8f99175016a02a48928f251f2e53448d28d6b1a3a4b246e1522b8cba05f446c55878cba23640da8f4b08c6561c47051c982ea2362917d22f11b24a4c73f522f83721274917954711c218d40ae817511ae10ec26d91cd2392561a917c65d11b204dc32e8c150ca62f6c32f8b9f1f422d5c9a79067175a40b483188d9039a25fc0da849d155e29f482c9175200618d40be818102a6058c0ae80b50152235c5da8b271b1648b48aa92012172452ca36843b27aa58c482f88df18ce1d043a384db270659945a696e31a3244547a08ba7233e3e4cb4a922f1752592491592152cb2417479493a72c8a316c63792251916321c7dd8f1f049253361ae94cd2b464fd4193839e9e3f3ca46378c8711c2324423192b1240e14746408f3526ce59ac0d08ead234a0f9c07780f71a3a366c89291f31e4a395c8b48f1f1b3a102c7da919b1abe346ca8891a11e6146b624e8aaf14fa231c46288c91172346446c8c1511d241648d68d8b2a52464c84b81b50cbe220c329866120062e7c6cd8bdb16ae235c5da94cb269e187c916915502fa05747ca8b271f3a42e48a588df2d324a5c78b806911c232447bc88d51fea39229bac46128da4cbc39b9374a12f425c8c99529235a22e447488c911b2231446389a5093a06e480188d70c3e3b8428d85151baa3d2c2db9593265e224c47088d51da609341ae89051e1a45441c98129228a56e4ac1925f247651a410695271f4a4a22adcc74b201a237a770d22d0c3e1db43bc91cd2b063b8495192cd2b72237a6eac8c9117223a48c988d90372425ca9488c5134a127428a8f4b1baa40241ab835d1126238485b954711aa43949f8926aa00705d446c526b91d2411c0e6926a9bab06e408e8121248e375406a88d520064b34a365097a32654a445c88e911922364462849d037a21fc44085151e960d6c84b90790242491c6ea80d527ee403c46a5097893a54a4440851506b655f48d788df2bc718cc85c5193919204dc46c55299192236409b9528abe318cc3a587c10892497caf894d2aa5314d445c88e911922364a9481cd22e954a646481b911b146b6464818111b1542613f9508a14318d4850522d8c3e3cbaa68d06d1f723e5ca685225a19a59c4b379225245a46b48ff8b41167e03f40789124a3eb14d40599460a123147c84891f4ab1b23a40e6958cad9f4e24b678f04a13b42744705101a2022272966c74b2599549ea9395292325384678093299d9a3b4c80c555baab63d2c230811cab67239c30e95b2ab4322644bf889a9ef32a5c9b38a94ab3f20543bc8890ac9b20543bc8896ad4b342c82c96a4a7ab3e547ce8b19165e4d3c5a4566f98ba3154639966ea41f58c47ca8f9d16322cbc5a7963f175a48047d88ba9242a4834b719665174e46ac90793d52c995b1e49a8122a19b31c4637957918a946ee474921927c247cc6e1d4911b855c1e82c970711d13e0e78b9698a01b0cbc7eb4ea39d463a84806529786ba092ca97c393065e0c9c7ec55cfabd6532ab60c1512d813ef606a8fbc9ce739cc46b500d91ce1f04473900d25b9592e819964aa01f042c801941904a6093480788deac932f6c9a796489cff14c4aba88e7119239fa819c371064e399a73fce7f02fe40cc2e795ce9dfb42d4ad550339cfe05fc81991032b9d40ce819835b1cfe05e446b817f11ce06b403b865d1dfa54bc4749297099a1d2c7c18ffb2afe237c9229162a52f40cc73f817911ae05fc32e952f11d218d494b91bb219a239c77e835b1bde06b4b63888b11124bfc941959f28ea3de49fb8f591e96568428c905126523842819c6351cfe05e446b817f1bde2f6c47381ad00f206145938bb5182624646c58d9b27be197481995e32a5e4a5c88194cb11d219a484b88e119221dec99688d501a655ac24c8491099a2e7cae58e110f8252cc96e928328fe3f8c0b48fcd25ee3de27e6c8e920b219743bd932d11aa43345ab934f17b62abc7e694ab1e96379402090eb2c26412476680ef032a2a547938fcb1f1a346415c8f9d26f63e248974e118cba237c1278e1129560e4c1978fd8a95743348048357069a52aca8f4e1191be093c4748e0b1c22384c7d9556b8cba1dec99688d501a6452cb18934f2d3e2d345ab919f175e480482f96e311d217042e69103155e42449d485151ca63d2cab590211eb2402491e88911da651fc40a8817222a2e7c0b48ba9028e064c90a8a9520ba3e349d38f9d16322cbc7c184dd086e11242c190fd2626237ca76922904024f3c6854f8386e21d2c46f8327049e399a84bc6351cfe05fc32e9297219a05e446b952f11d2578c819910311ce4f7c6f781ad00f601dc1ae91cf11aa125c21d9097018e03549fb81511f065b04b7993310bea50b446f50978cba425c9b7957f2406093417251cf81a6011c84b4e7f91ce39fc47491cf1182392cae752a991c209249545383952e2a542778f0c9c9718d44738e7f11d2473c298817511ae19747254e3591be5b0c89893091c6a4e0a8e7c8e71cfe23a446091cf2aea14c431a91030b8a) (ReplayFast.packedGroup 6 0x2e7c4bf8aaf0cc24d3c5ed8b57182a50fc6e890b325461d043a3947f102622347bc8d191b363d04b4a8fd91ad6393c46a929727165b0c9aa4e4f8cba236432f8f690302239c45c817d036a194c8e488d702fe3f647278d6b173e30543308b57176a2c9c8a58aaf14fa455431a943f1ba21d047bc8f412d2a59244c990b3111a366c3a38d19102651fc7cc917f17b64d3cb188b4d233e4f54b328bab242a41749d38ba7235646a4b2c8c5b20ce2eb4900905f2dc659148b6902d20c6461c6338f9311be362c24b843b2a6248ac26d92d5232217ccb3885990aa24b4c91991f32432592ca124fd98cba19840da91c911b23da40be88d702fe060431a88e7117250fc6e88741132642cc4438871102651fc7cc917f2de6461c46f86770cea25fc7ec88d5092e10eca2195311c2e136c1278f010ba612d479c94cd101e51cc4704f399e7243fa7ecc65d0cc2197c0da91c911b23da446b81810c6a239c45c8dd1132642cca3f92a31f3245d405480b52de6461c46f96631c9e5b0c7ec944b1e060c9c898915f01de4c32896c05d22594e2eb188b4d233e4f54b328bab242a41749d38ba7235646a4b2c8c5b20ce2eb4900905f2dc659148b6902d20c6319c7c988df23ba48941008d0905924532b79c65d11b205fc0be80d311aa10ec24b80d70302239c45c81b52392235c8c388df0c6a3e648ba917f23ea136c3a085f3222a4ec4b79885d228a4d0c41e8f6f293a56827b4c65d2392235c46c8f69104606044734f698cba23647b4818111cd562630d84da9ed3197460a865317b619845ab934f20ce197c5cf8bad036a47245da920120be5b8c46b916d205a418c4bf8aaf11b222e47b4861d22964554ac480b5015202cc53e8f951f3a3cec58c8b4d233e2ea490a905d274e591462f920b27162054409888d10e2366c6fb8d8b230e237c6338f610e8e1cdc41e8d191ef23d04b4a8b31169259945d391ab2352596462d90cd19165adc06980c701aa033446a8b27092e10ecb2484db2a625bcc794911525aa3fcc64392251e423eec78192f51e4a41b47cb8fb9234a48146908d1d237607340a88f1f064e4fdcb0bc35d2c2d5adeac4865d11b207840da865d0cc2197c45c86532392235c30e88d91ed25624059938b102621c44bf88151bee3d843a38d19230e237c6c5888d1b3651fc53e915522962ed45cf8aaf269e2f6c5ab8c1502fa2c9cb5b9219227240648f995951ad6393c79c88d52d864f84a2593052466399c8ee832700d246447814f39892e10ec9b784db1d761472b5bc65d182a194c5ed866116ae4d3c833865f173e2eb40da91c9176a480482f96e311ae452c55788b90c3a455446c9589016629f47ca8f9d1e762d348cf8ba9242a41749d3964516324e2c40a8f69102621c46fb8f610e6e3de47a0969516622d24b328ba7235646a4b2c8c5b219a322c0be8b272c923ca46438fbb0e8e34648c38c6711be362c4468d9b28fe45b4816906318be482c05480b520b24894b5b88d5092e10ec91784db232205a488a8f391dae4b4c87d80ef01ee4494792906d1f2e3ee48d292051a42347490f949123e6395c6ce919b23ee35acaca8e4f299a4dbc888931f11c143ee79088b9036a197433091c911ae25fc7b4938b10e237dc8c388df110e204c8a78125024e23847a5931f0d9e22dc87d90012b2a094cb4156b7917206d432e86610cbe194c8e488d712fe3da446c958901664e2c40a88711bee461c4098f610e8e237c0be92a328fe4a5caca824f23d60bb4b2796b7024a4f9446f96c31fb20e341a6965f1e0638ec89853e5836a1984b3188df0cba2364b618fd9071a0d349f28f02ad6f03cc08796c3208e5adc1cf564f836a1984b3188df0cba2364093811d27e203bcb61964f071a4f92b31c03d2cc53f6646f96c31c264fc48c88fd9071a4c2294bd18711be4a5c72796c311c240cca258f031fae42ec8c88143034a127403496189ec3461c46f946d1ec223548a287bd2686034c1ca8393200e0d5c982913922763ecc20593609bef060446c538b8cba23640c0938aa6c74d8c093538b8cba472446b861d117223648c395b3271642cc46f8741228a1edc9a18f6f293a39ccad055898cba22e48e488d70c3a55ccac495b327164fb485992a30e82451497f87b726860b9c1ca83571d3b39cc98291eaab13197446c81b5239222e446b957322ea0734aab9589230e237c7b4897f102a204c438913920323a74aca824f1bee451497f839506ae4c126fbc8b911ae461c46f824f0c3a50fc6e892a30e8e3fec17387892a024ad414d8491095a4d6447084db0ade37dc87e559591ae18743de908f1ba215ac976959525d13da632e91c90cba55cc29585030a5e13d429988d70c3a22e47b488b911ae461c46f861d0a6a197446c81b522fa093c8ba81cd22b6451497f87b1072a0d5c982913910e24f1c3a09022a2b7197446c81cd11ae187429a88b91ba242cc9518741098e456c43882e7250a44ec8e287871fe63bdc95a91491df239e4784517d91ae187429a88b90cba23640da87bd2b66374443884c725d2423c8be522b892e235c30f922b0876136a915c661092e25fc915851d02ba561a915c8d7095a198491788e91046125c30f8f2f235a2abc53e91551f2a3e7432e8c150ca62f6c5da865f173e2d5c9a79067175a480482f96e31f42468c83188d92456)))) (q (q (q (ReplayFast.packedGroup 6 0xc9c7f18e3925064a8c89853eb98ce02a405a80d32cc62e7c0e682cf21ca0adc16982cd1a324fac78380ef23660d347108f0306fe4c3491c8e31226138867108203225a453487151b3a3224d84a3f90b72b413c1e63380d320b22d5c89288eb1e0e009c83681fb1eb60d948228e2f2b4541b65ed934f20ce2eb4900905f2dc658c45a6919f27aa59945d5921520ba4e9cb228ba7235646a4b2c8c5b219a322c62a8c6b190e3eec8b6902d20c6317c905966f11c2324483653eb81a6598c5ed8b57269e419c5d6920120be5b8cb188b4d233e4f54b328bab242a41749d39645174e46ac8d4965918b64334645916d205a418c62f920b20b24fac09291b3192203bc904912511d63154b378f0718d6321c836d2072462347c90f8d1d234a59ac640906d26263c94b2496951e824f9c54b562d8cba23640da865311d207348ba80a9016a37f433080d32cc622341f390ad216642d4976947526c24a8cb1682cf29ea457478183ad080153d61bf915f1c5644c29a4c8e106ce4bf2936c65f0cba23640ba88d702fe06046c5817d226a18d433080d31ed223a432981cd22d206d4a4a88df24da4d242cb935f29ea45d476f91f31b3622348df90b525da4d848c682c9075a43949438fbc9dbf197446c81b50ca63da447481cd0c6a197c0be818102fe44d40ba88d7292a237c633926d0e8e1d0439b8f792692165c9af857329ea45d405480b50cc2034c8bf93b9182a2f6c5ab934f20ce2e7c5d68bb52402417cb718b27229658c45a6919f22aa2abc53e93d52cca2eac90a905d274e59145d391ab2352596462d90cd19163d04b4a96491e52321c7dd90591a3245b4816906318be482cb38897f1dbe598c5ab934f20ce2eb4900905f2dc62c9c8a59631169a467c8aa8aaf27aa59945d5921520ba4e9cb228ba7235646a4b2c8c5b219a322c7948c871f7645b4816906318be482cb3896112666324479a945925625c34a7090049dbf06d432e88d9039a45d4069905905924bb4a3f8edf2c9e011c4708c9128b23cd2a7ac65d026e23629a4c65d11b23da447481cd036a4d2c936865f0cba23640bf84cf099605f421d8c150ca62f6c3308b57173e05d45da8b2711ae452c8aa8aaf14fa3da447490590e8e34643a087371ef23d04b4a96490c6a060489a949518ce237c6c580d3039a45a44bf81b5016a02a40f696631bfa4d2487292ed111a366c8f9961120094bb68599189216e0f9cad053498cbe197446c81ed036a198432980d32cc602a405a817f02fa18d40c0913502ea235ca4a88df282e49b426784cb08762e7c60a8b57176a2c9c8a58aaf14fa45543a087371ef23d04b4a96490e8e34649518c671b163da44749059039a45a44bf8bdb269240148f98d9b111a46fc85a92ed075a53d2976c88d216a197c069865d11b223a40e681b5225a46440b492ed231a438c16492bea00b2d5c9a79067175a480482f96e32c622d348cf8aaf27aa59945d5921520ba4e9cb228ba7235646a4b2c8c5b219a322c7948c871f76324490392311a3e23848b6902d20c6317c90596711ef23cd490f92b11a3a3c048d2966b20da3c94802912523de03bc73a9362a4db18d432f865d11b205f40c0817f226a05d446b949511be30543298bdb0cc22d5c9a79067173e2eb45da920120be5b8c8b6902d20c62c9c8a59631169a467c8aa8aaf14fa4f54b328bab242a41749d38c5f24162e9c8d591a92cb2316cb228d8b01a63da48b481b5215a4a0ca3f888d102a3f8c4148d9b1ef247cc7a096952c9240fc21d941724da3d9429a84d7093a538474281689ecb197446c8f69036a23a40e6934a9bcf448477f526d8cbe197446c817f02fa18d40c0913502ea235ca4a88df250640fca0b843b182a194c5ed866116ae4d3c8338b9f175a2ed4900905f2dc62c9c8a59631169a467c8aa8aaf14fa4f54b328bab242a41749d39645174e46ac8d4965918b642b440a88291ef23d04b4a96491b163da48b4888d1b3647cc7f1947f22da40b48318c5f241623a40e681b5097644549a58f1b0cba236433080d311d207340da80b5015207b4b318e8502d24394a6c929904de49b46f3821906f623aa742d0cd19163ca46438fbb01a623a482c815302864d244708c91256257ac79a8d1905a65b0cb29503fa07e165aa4ac4490e96165ca4a94d2a5db050446b865d11b219840da90ad2166462485b8195237e568480491838fc2460c4704f698cba236409b8f68a11f166c4b4859ca5df235c30d92ef0fee1fc440a88131046423c7f9859d25da3a144558f6524f6548427484c50982147472a92769d033a044764f698cbe25fc32986610cba305446c81b52392235c5da8f691f3218d40be818102fe2c9c4738a7d1172461c46f96f322ea45fc7ec91450f7a1edc9a196371ede52744708c9128b6401c46a8497087647d47979039107a5bfa803c8e7230e237c8b1835727c2366ca4e8d6b072a401c8a58d8b155e2f6c727923323e64864452929728fe5682a2dc8e71d42126c3a0945a9c9f45547ca8f9d173e4d3c5ab8e4f28fe4fb4a8395a11a323de4b528e489c9f2e7c9a78b571c9e477468c82e1226238d49524e4f91be09dc0349131254b46449524fd98cba23640da8f691f3245d405480b522fe5bcc32f818111ce22e40be86532392235c0bf918711be45548a58a7d1b162c9c31a8993176a) (ReplayFast.packedGroup 6 0x171c2e994c720ca14649b38ed126a6067c07d9272a98f034c7a584f9248e049c1b380fb11c21b3c22c94c724e63a029dcc4990302239c3a588df1ed223148ab8635226a05d446b92dd0eda42640be84c3093a51fc49e849711aa034c0b48147107249ec9af8895237e45dc7cc88131fe615ac2b784cb12e639fc75993b924863c2c6e685691e7e4aa47a59078a5531db47b490650a32137c33d4f0ba6be1db47528f690b661694832851926ce13a476884df033e49cc8a481111e161c2495452dd8922239ca70873725b9490e7b488e7118a225424c9157092225cc46b8eb328fe3744a1f92ef099646fc78088110b2e4ee492185710ade035c47095c70e121beca5255b3a5063f8c6e081cd07ce514c8c65099830242640ba88d6a133239c84c88c52b6623a449e8e7f026e07348ba509983d207b40f0853511ce231431a909911be3da43de9525215a42cc9518737015e02d4054817511ae56cc47491c3093a538424b8f1b0eda23540698dfd1122227488091bf10d23d2c8c492ed059e0b246e396750402414a8e1c8e7118a05d446b95b311d218d43de90ad015e549405480b50e821cdc95181e9124207b40f085352132237c7b490c70a361454a3c936725da05440d090b7237e225a976cf4b11ce231431a90ad254642cc46f8f692902224497691c32ab60b3c1649361034251d40cf88d502aa03dc82d94f522b9431e3be876d0ef6473478088e109b63c4c12490c7282e10ecb3a88d5040201a406993469ed33da432f9156a2db060446c53b18c3610ec9d855b391ce208cad94f698cba23647b4818111cd3da632e86530cbe3da4474922514fa236482c81cd182a2f6c3308b57269e419c8b68b9f175a40b48318aaf036a49b446388c5110634646cd8137239245fc0be818111ae2ed45938d8b2296455490094cb2c624f5482f8b4d2cca5b8c8cf8bab174e48548d5905d23524e9cb2c964518be316c90596712c925a547a08a97152a13ec27384ef245a578c7c18f00a4db3da4474865d036a49b446a922f2706237a917d225092e23640e6874b087a18d40be818102ea134446b917f22061f04a4a522582fe23629c1c65d11b2319c09b865d182a194c5ed866116ae4d3c833865f173e2eb40da91c9176a480482f96e311b23da4474817d164e235c8a59631169a467caab9155155e29f49ea96651756485482e93a72c8a2e9c8d591a92cb2316c8668c8b0c6a49b446a8497039a45fc21d93831e825a54b248f29190e3eec8ba80b501525bf468c916d205a418c7c99059244a47d43a084db222a06046c5922f297a44d48b4824f26de3bf46cd91f3216a51fc8c8904723b6585ca6683272d81476e4708c9123b542d685990b50bfa56a49b290b71012568277ec65d11b2060431a865311d207344468efca6df197460a865317b619845ab934f20ce197c5cf8bad036a47245da920120be5b8c46c8f6911d205f459388d7229658c45a6919f2aae45545578a7d27aa59945d5921520ba4e9cb228ba7235646a4b2c8c5b219a322c31a926d11aa125c0e6917f08764e0c7a096952c923ca46438fbb22ea02d405496fd1a3245b481690631f26416491291f50e82136c88a81811b1648bca5e913522d225fc06a8357065e4dbc092851d01de03dc768912518fa3c946408fb91f2e48c48d28d1f1a3a487c8f98d9b111a223c7de930b25da051487154bd91b223a482c81cd182a2f6c9a7906722da2eb48169063026e4d2c12791c92aae45fc05a80a90c6a05f40c088d7176a29f45938d8b229645549008497087658c49ea905f2dfa4e0c5a696652dc634647a0919f17562e9c7c99695242a46acb24905d23524e9cb2c964518b64894a5e94cb26c2366c712832f28cd49b632e88d91ed223a432981cd0cbe25fc33081b501a649b409b91c92aae45fc46b8ea311be093ca97903320120d6c1a683571e064d848d990b702c6568440a8fd69c3303cc07c8fb31c323892751c65d182a194c5ed866116ae4d3c833865f173e2eb40da88d924da04dc8e48bb52402417cb71916d205a418c7b488e9039a05f459388d7229658c45a6919f2aae45545578a7d27aa59945d5921520ba4e9c62f920b0302362c06996111922238431a917f20b225fc3e084490e9652cc75190b92cee2234443850b2562366c8a194cb1d92483c7938d18a4db198432f80d30cba23647b488e9039a25fc0da8635030205fc0ba913511ae49b488185c30ba645d48bf8dfd016a02a47bb88df08921d2ca598ea3217247ec94191f52cee51fc24e850b096a12c489681692d0a453c02380ef032a462415b96a921c53dde32e88d9036a194c7b488e9039a49b488191750cbe37f433080d322fe174c2e1817511ae05fc0c091350c6a25fc7bb962d05924bb4813947f102a594cb618fd69eef197446c81b5039a45d405a86610cbe034cb31917f12fe11243a594b31d4642e48fd9677250647d4a3f849d0a1612d425881692d0a453c02381fb01de06547bb952323115a16b4288e0ac5b197446c81b50ca63da447481cd24da440c8ba865f1bfa1984069917f02fa174c2e18c1502ea2ed459388d7229605fc8aa8aaf14fa06046c591350c6a45a44bf962d1b3647cc9f592ed28fe2054b2990272d863f5e7eb81271e963c0c8c88143093a3ab491693670a39409e8138e3caca7384c705824f2ca6)) (q (ReplayFast.packedGroup 6 0x429c8ab817511ae06044738815118a3cbc49e91351ed25ba46e8946109ae560c47488d5239a073428d947926ce3b4c85c88e10fc245841f381a102a63b4285ccf69214e0604473817511ae18d484c817f1d663cbc8ab96e909ae55bc7a5946111aa034c40a95831e3642e446f94f3282e0924aaf940d04de5362b74c635213205f40bf8eb3214e455c0ba88d70302239c46290b911be5ba449e947f1ed24a8c9e485150a3638bc46a843b2a8e3c344708ed31cf62254804935f026e4a9c9d84e7b86ce0a84896d1bf080138be0c088e7259a429c49e863502fe3acc8ab817511ae060447388c52172237c06996e91ed24a8c9e4851b0a2a3d2c71788e10fc244b4a0b8f0d1da641e48b0512da14e455c7b4909902fe3acc0be893d02ea235cb74818111ce18d485c8815118a3cbc46f92a32792145471788e108be551c3f080d30a364d9c7299479226a44b426d8e7b1e1a12d475d8ed3238a45848df81a102a6499447691490b86165a896ce2f11c21f84853893d0c6a42640be817f1d66455c0ba88d70302239c40a88c51e5e42e446f947f01a644b47b496e925464f2428a8f4b0a3620e473f91350992449417282e722ee458489183ff053a23a4923950122064bbc87f51779da63c0473b91771f324d2a892d09902fe13240be8437214e455c7b48eb3127a05d446b96e90302239c31a90b9102a231479788df25464f2428a8e2f11c2117c3f080d30a364d9c7a59479107234646338b5722aa452c4098e7f182a2ed46c58aaf173e29f459381e103da02d40549663024e03bc892915d1b36458485b81a1028e4d148bb927b11d245a4b52856f20da47ca8aec635213205fc75990a722ae05d446b818111ce20544628f2f2172237c06996e91ed224f495193c90a2a3d2c0f6812701de598c9f88e2f11c2517c05480b503c251fc896851b26ce51e441c8813237e45741ff81a122be0bb40a39131208a49ec7158e2d04023fcc7e890e32a025b5a717c0d32dd224f4b08540da14e060447390990c6a05fc75990b911be07ec069881522ae05d446b8f2f1ed224f4b7488c52792146c9b385151e9651e47ad940d208a054c717930305ca0b9c7008df91f0d4c0e0f081ed260642dc9fc53c991be18d43bd91cd27a6238426d81ed0492505c21d96352792235471781fb20895ba684c817f1d66429c8ab91350302239c0be85c70c6a5ba485488c502ea235ca4a88df287e3cbc8eb81cd291a3da4ac988d50fc6205412793ff2afa22549eb90c6aafb55f49a4548d91aa3da4ac988e1008e205485b886f0a2a146ca3c85b326ce52349818153281950fe0c091d71cfe24f429a81cd2695475e0c088e7118a4264409881502ea235c89a817d0c6a23a46e8882323ae50fc7cc8e732b2a44aa8ebc6350302239c462909902fa44d40ba88d702fe171ca4a88df11d2093c6e887472546204c40a8f690a6a133c17282e727a6475ca7194270ae65b5cb67829d2a0150fe85386350302239c4629157213205f489a817511ae05fc2e3949511be1f8c474824f1ba21d1c951943f10465ba446a8813102a24f4759947f1ed2564c47081fb1d12542c8a682ed2a025b5c7f994272a1a1324b5e8168aa173da43be82a12ab2146c44a9367216e542c9a24e899ed242640bf8eb3214e455cac988e10c6a060447388c502fa44d40ba88d70b8e525446f87e311d2093c6e88747254650fc4098815127a054c74482ed0efa0a84aac851b112a4d9cab84e898c6a44d4b7488d500d2237c47081fb0302239c462824f02ea235c4748dd12546171ca8096d7284e505cb1a838d20763a246fc94d8adaf5b5c47453ff839a18d4853818111ce231484c817d226a05d446b817f0b8e525446f96e911aa204c40a893d28fe4a8c13b826f27fe37449419399105258c4789805d1e0256cc3b69480ac63438c77f83ef2311429e84c88170302239a907c8e119224ac490754819ed21f6443188949f0f23540fd804705363e1c77f53f99ed2011c9fc8ff7023a52048534eb3a1323acc24e817d164e51fc31a8f6909322e7c8ab818102fe05d489a893d1cfe3e8455788e71b1629f446b8bb5182a25cc24b8813118a452c8aa88d52c623e547ce8b19165e2d3cb1f8bad2402484483180d327aa05a47d881471752485490696e325ba3a943b68f791e825a549dc885d10c621a47658ecf2be63b4c85b887322d23fcc5ed8c7d0a3237946cd934f225a41748f991ff274e3ebcb228c5f174e482c8d591a92cb2316ca638839098649eaa63c8e90eda034c0c088e7118a39fc60a8175176a235c49e913502fe42640be8b2728fe18d494194c721c65a3c64490cd190a3eec68588e1192211a45ab96491e5257ac79a96011a314ee624c8635030244d40ba88d711ce231496e876d093a4264a3f893d092e235406981691ed24ee46e888e91da20f9c0ca889520121f8c8c14ed1927a034c84c947f225a0604473913502ea235c6e888e9039a18d446292830eda05fc0be94c721c63b4447080472d1f082414d955f229a40fc166968e9da323a4069912d21c623147b487e1112a0a741ad8400a98f23a40e69188a77312648ab8635030244d40ba88d711ce231496e876d1d4a127484c947f127a125c46a80d302d2051c40989731d663da441c874b098649ec8bb88df0ae215bc9af8ff31f3222548df93b92206) (ReplayFast.packedGroup 6 0x3fcc84752378a6614d430f92371fbe0f8446f95f1292b2694a4a4ea59d4a19bc338898f1d66187c83296811e9611a446a88e124f60d6c12682a11fbe42f446f820d0e9611243e0926f1dce3a54845527b9d4a1db4750947920ca37bc30f938721061f743f485a90b623d647f9950f211e130441b817524f54e1e9c389a51e914f163b684eb250937be46c88c91bdd4e1e3b69386a0eb41d445c8181278941d683a92ab11724f146f391871ba2237c8a29343026e4f72955d07511724f1442f88230ce6187c955922d09a2135c8e6956f28f23d2c40a923b2c9a408c73988590d76109436e8edd06b60e848a2880711be235447091eb287253ac12787dd260a503c89552aba0ea187c95590651e9e534c8328f4f11724f1441186730c3e06040ba94651ba14aae45c849711aa4f147a5850d25565aec7ab835b23d63f7c76c56bb89f23d2c24b88d5093a22e49e2885f0ce6187c80491eb08d21f743f485a90b4e23847f9955f0c925aeca8652aba0ea187ca6984b92556237c45c93c50302461a955c8b9278a125c46a885f0c3e4e6c09b92aaa7373d2c804939b23d704dc923539ba01211a43f185a911c24e6ca87507591724f1442f861f25461d2c3a08737259a1d1c46f91b520ea47ac176877d2ab2426c76184cb11aa3d2ca8492ab201237f495692470b52543a8f5d0750e6e1d048da88b910be208c30f91eb1f224ad43c48491095a522c26d8e6524e147ae45c874710be19cc41191eb20ea1cdc3a084152df23b84a3c56f9a0ea22e49e2874b11be4b3439b885f2a124aac8048803072d4aaea7090651e96125c46a849125565be47ef9246aa1322e409b93c4a0eb22e49e287470e6e1d048da92cd2546379c42f88230c3e14d4295852f12e6131c17392711f22106409b8e91927a45d2938c673256a1e1c2f092710c923a4430553dd8a6614d49ee88b910be19cc83a95091ba21ef497f83952cde0ba43be83ff1ead59be97f88230ce647ac1ab9304aa13060446c507590464024a4e92ff073e41d43fc91eb2a115be6248835b25555a0699795750ef246d27e5c3e71f95403642d9138a6370d6c98d900d22c54b5682c92d511d1573eae788e8a34f4a4c46488e6a12346343be9090a35f011cb284e7fa52639faaa4c77d05425524470566b9e5259aa7efc46911c23f7c1ac91ae9eb7237c19c8f5aa69b4d3446c4f598eda3d62b51c4992d4548160d49650acd73204b3592051a3e469c91991f324325a0482c96f89eb321a4b7452939d564a4a83dc76d1e014fc60d693f120f63d628efc81711ce379c8b6558582ea3aacac24e0b88d223828abd1571c1555d6aba91dea35b55d48d65375aaea4dd2ab7d5752add4246aba9090a41f455c9074ee1aaea3b829d4d57527514356aba90d4a65b55d49965065aaea41929ead15727a95a568ab96949f37455c7cd4f9da2ae3e72ac9d5752b254c46aba9310aab355d4aac5549aaea5522a3cd57528f14cbeaba932ea13755d484d5051aaea4142824d57520914636aba851aa50b55d428b548baaea147a761d5750a313a76aba8514aabb55d428e5589a22a5622af7c61b089257baa7fcf4b29fe3d2c2348126a5cf55d47b485149d5706240bf8fb39cfe23629bcc35b26f1379e73f81891bcd528682394a11f653fe68a2949cab6b55d47a580472b6955feaba877d2afe14542db811c9d7355d426d8eb91ff23aac28a4e6f9cee39bc97354db8f7a536aa05d40b2aba42caa6dd34320fd455eaba8aae9f6317bc26d5217a42e4862abad5751f62239aabad57522ae23627d8d57503022362affd5ff1f61428685088d8ad8f5b1c08e511f8492447c14d94daab5b56b49498e7eab5b06b431a8f6911b23cdc8ba957311ae56b40e6913511d222e44118e9d20120d741ad959f11c23b0c9bc923d222a204c9d6948b25093a7631a92ff11ae22e48c388df2832208c6e890b3049e458c95187470e82204c1978e9d05cd382e598914b2d29384e4748e131c1607341f3918cabdf4d44af784daac1b451419990aca2af02bc09b957522ae06ecb0652bba45a4aea6f3d2931cfd4de6804835d26f23cba9cdc13d27354c8629a80b309a155ee3be957a9fef3fdc9905437865e50daa6dd4db1bcd4d6e78a935b2cdd3c4630884990bd5433662d90cca78b4f1446c4def9bde2362850c5c52141576e7b48892add33da444b4f2f9ed2224289ccf6911295256a4a88e6a8ab515447350a79322429a70cc1071c314ea67b493a8a81f1ef4a07556f9ed255bab28d6511eb14f8e24b93e2ac9b3da4b2653c58c6a4f12b51c2852d4537be31a8dee9ba337444735187a30e239a86acf6921a941967b49064a90b13dca42533da67a2362ac9cf692b253d8e31a8f629ce73da444e5595a2963cea759c1871cfe05f446c50a790525384ac153cb8166092414093caa26b18d484c817d030205d489a893d1cfe239c46b88151026429c75988e91ba256547cc813722fd565647388d711d2208c46295951ce644e2759c1cd0302429c29a8e7f127a4d2a853d0a70302239c4629099102a05d446b9157127a44d40bf8eb30c6a3da479796e90e8e576c3b98f112a7e5bf494194612bba135c474851b28f23d2c7f188d50bfa073472993671d76034c3c787070dfa238487e955f0b86054c87281a5253203ec3fd8f0eadd318d484c817f1d66))) (q (q (ReplayFast.packedGroup 6 0x235a9a6cde7269a23640c08ec111cd536e8a294daabb7420caed566b9ed211a43bd8ec2a46348c468f8d6b1e5259ac6409057242d477e8ef81b91ed24caca3191a7213204dcaab84990302239c46388b9235a18ac47490031fd6235c759917f02c2578c77088df1d3a093c7a5903327e215542d5955f1e223ec42cf5099a3be4262995d32b0302239c0b38e7f0372477c314835b1e6e10041f388d711d2208c45c940aa9172cbc5a7532b8302239c73f8f69026e555c99595ac9d8f3b1ca45532b86b6126429a932b2af655248f5d1eb11a95276b40900311ad5a8eb5188e7293a3fac95186272686205c92f8fe3202223a47b48f63026e06a49a5917f059a0b5c7b691f52532237c46a849906e24cccada9593240952769a196a325463d8c46c5343a686379c46c5343ad46239c3e088df09321ef43db93430f624514a6d81372c6e4bfca4e88e1102e379c9bc834d0ef622e4a0788e9216e389478a8f052dd24eb40d48e191bae45fc9d456e98f7a4d0c8a294db2c6e5b1c470949d10ca3e4e3bd940ead475a8c0c088d8a2eb1df494253898ad615cc9c454638c6a518a705ced32319518e6f388d903523da4a318e0b22ea4de40c088e71efe4bfc8594e0b9bce236429a8e0b1f2605d446b4e0b9c163da4a3193790eda5ba4769918d23623b0a7c9cde711b202cc29a8e0b1ed23e4c9bc94631bce23640d491af11c21dec99688d522a2093c46f84492bdd45466f388d90352518c87580f322a20e4c9f79651228a4b74ada51af849a45441c991af248a23547a5849728c210ec75c4f939bce44d446c520ba4163e4cabc8c5cad8f04dc6f751b19e9625948d896c69c17382c850949711ce4de481e8eb3037241c47b486332966237c79785ad0fd21f742da933d21524f348569337099e132cabf4f2f8c66382c850913526f241c44708f691e5e1df49e58393266e4bf4b06948511aa3fec29a9574a92f060485055ef8c3657bca4b94e0a07b41c412688e09c1704dc6f74ec19ed25a027e5c8e9039a3f2aa79d4f309a63b04a704def9bce2362b51c6350a625a8a99ed33d1bde1edc3d88e0b037240f4804835b0b725414acf901706ba4de44708175106e48f43bd90b71df63fb47478f512a42067c769904912e64c4281ed33d026e4bfa7a8cf991efe072c7a84e0b9bde11842348f4b0f82237c46a88e103f6092c8a28e0b207a4944a6c835d28224272928c7c111be235447081fb1c16034c9284e0b806200b42cf4def9dc6239c0c0929311b13b8e7b485851d563b8cb33817511ad3b8e3db8ff30ad63b8c2c48def1c164e2477d940f0efa1db43bc91cd1c4e5624a6985351ff5382e77185850b02599c9c485b92c6e382a6f7c35b25fe04dc73f88d8aabf3d2c234955f11c15a0630f968111be1d2c22494d3239a3acc6f7907511d257c429a932123ea389c46a886920ca3d2c923818128a957c66f38def127a07349a554558c3e1d2c22494d30f825154af8898129295a06b40853120ea23a46f781b9026e07348bf5681ad0241d4474922d0ee63b82916d681245a37bc30f918d1d3a51e42758f0d1e9620543a0923b0876505c46a82051d4a47ac06993e326f13a9630f9681231a13ac786843b11aa48b4a3c8ea51d3d4f8e8d69250ac6f04dcb1b5681892e23544b9849b1bde187cb4093e320ca3b0c88a94e11c4e20a409b8181270e16247b792ff2012503c322863f0c15491e09b80d3248e41e4804940ea7c7125c46a96811bde187c7a593e32736389c434940f06b658d48f54e278936187c88a8e2729c14f8e7a5849711aa5a0424e907511d237bca0b80d303724f8c09b925111c253fc101945f2b8e411c804834d281e3c0c434832703024e1c3de824f07295a063be877b26653a7e74f8ea121aa126c3bc88150e8248ecb408f4b26a22354a0b8205251e46b40699250a51f3f7cacf4ea589d637bc7528eb320ea23a430f87dd0fd23fcc94781752dc94a3e3f588e103f6092c3ee87e91fe6420c804861f21aa126c40a87411e9616a49cd85b12bc6583484e928f282e423c81e8e0329b2543a752cdef0c3e3a9486793c526ea23547a795932bc648b447088df049607ec91b8e712122139431f91b5257643543bc881509ae17dcb1a908310b158d67ef940ea46f4d44af188df282e23840fd824b245a187c804835906960d5491b87792b0646d4951948b2c6a40ec7a5832724a65784aaf5237a31a18fca074f4fa19e4f14752861f29c23d3c39b91fb29a6237ca0b92371e9645b49f188e0a70f538441487370c3e4e1a8b6d4e110521cdc6f3861f0ef61fac761863f281e0d6c8b692ff270f497c4d292dca46f187c7528f4f29c21cdca6990cf23f6237ca0b849d1bde4f149ba88d5246e4e1c470877b0fd63b0c31f940f037a514c069835b049e04a47b8913520fe37749db9418a70f538439b94d3282e4f8a91bc61f1d4a3d3ca70873729a6433c8fd88df282e11a49f188e0a78b04dc6f75351ab121d049a84e278e6e534a867d07511d2433c6f78de70a6a04dc748540fabb6269489c550f8f82237c30f90090fba543ca07955f1c4e50da752d07511d2433c6f78de71d661db42758ea50a6a25cc9e293111d221184470910311aa093491b87c111be3f7c9c3900921061f747ac940f28fe50da91bc4eb0eda25cc98888e1246e4e1c3ee87e90b62) (ReplayFast.packedGroup 6 0x56b2951d063226a35ac03d8a7d0c6a4a8c7b48d9b1a32382c89b826f129209dcb518fa1218a3e348e28eb31f665a0459388d7176a2f6c7d191552296468c7a08b1922ae5a545a790612bfe59e45d48ba7242a46acaa091a92cb243348d69463102a204cb83934f20ae56b48bf8f4723ea0b5c4749219175a235499990b323e64804b61900d0f824bfcb6a93e11fda319c1a6920b26b648ca8bfd137226a485c8e2894900f618d495190572b5a5b1c8bf91f505ae591c07980c711aa4ea499951ad917246b4474905723224fcab63d05727e5418e8319146a13314d429982e4a0c706cc1ad9063213251fcb6388e105423b8446b962311d2208c759863329b63aac8969370a133418c319835b29b6426446b8eab23d61d2c224903f11d222e4859503fa8fe3acc90b83e72c4621ec941903f2312440c1648e90a3d73aac46f91eb06b6418ca3f81b308020a844708f691116415cad68535265a235489a91a6a3d7237c319906329b6426446b81b306b60f9c474882307ee44b6a3f912d10f64a0aad6d0572b59418e83182a111c25b1ca6d83f707fa1df47b4863303660d6c8f5905723fa555cad688d70a6a0b2416c932d25ce2354b2380d321d644d487193b52572462446f874b24bd418e7b490630c6606cc1ad8f1b11c25b1c3bd94db23d6415c79b88d71c4a4a4c6f388b922fe23a49738ec307ce588ca7084ef02aa0682949cf3711ae4a4c9d08fe311d20eb4b114f1ba0c606cc1ad8f1b0e96237c89683ad215a3f8e7bf8fe32b563cdc96d50ad9e363fec29a824d215a4a8c8e08f690c6606cc1ad8fdf20ae58dc8d788c525253f7e78d835b03661d2c46f912d075a0ebc7fd8535215a093495182ed0e823acc3198fdf237e23a445c9501252645143d887bd0f6e3b8c1ce932323da4c142cf910910b63f728dfc35b20c606cc3a588df225a0ebc8df87410e6e3da4b43934d1e2641ec7614f1b8c663c6ca6d925e9e3706cc7bf8f1b20ae45fa78dd06303663aac1ad946d11aa3c6ca7980d32c2153ce755863329e6112446f8fdf21aa429c80188d69e3706cc7bf8eab1fc63da47598f1b1f661db446b882311d238547098fcb2c460acc1d783ad2b1a3fdc76194551fbe237a856d4db0c6642b277fceff2e0e58ba831d1471d563ecc83188d69d0739bc74156819d563eccb4088d6a15b1d1c46390acad0f4a8c3a382492d0d592646b8bb522965a54b245647893a12648c8545991ae4ac4a2c9646ad8f451cb638e7ea40f481c7604e7f9cfe3ecc46b904929b637bc30e904f29c22694712504fa09e564a824cf691bde413c234904927aa4c6c45c88e8a6373accb338fb311ae0f9c98d9371a8aa237a9ead0e32b59522ea4593d49bcf379c9b851eba3d65b8aa4ecde729393b0676092309f973f2cb7151fd9bce47f2770cde723f9576eaed96e2ac47588cb7151dfa3be5b8ab1bd6372dc53dfe7bf96e2a40b4814b7155cf9d82573aac2d5852dc53a46b718de71d2144b689696e29fd705d4b7151c99bce4722709ce132dc5400e0ba96e2a3eb47d4b7152259bce489289ad1352dc55926a459648a9973b04a655659a9165962b08d6112dc557ceaf996e2a107420cb7155579bce555a9ded3bd2dc542660ba96e29f333e64b7153ada75a5b8a9a5cde726954cae0e596e2a3e73b048f951bfa37e5b8a79bcde71e6d47068e096e2a2ff379c8bf5217839a5b8a82bc1372dc5531605a96e29f3b02a4b715351834e5b8a8e2c93d2dc53b360d496e2a2eb06e4b714e6f81665b8a871c1e12dc54d36b7181cd05664d34871504f9bce37bc29a904f117223a26f7cde72dc63ecc46b861d08d206cca6d901d1bde14d4299897322fe413c7cc8f7f25064a8c3a5874111be39bc1278f6922ea0b926f7cfb311ae1874a6d901d1bde564a80ec73710524a0a6f7d6e31f66235ca6d8f69092237bc23494e1203a41247618ecd1da647149a888e921661d2c46f91bf26375b8c0d9819f226a4c6a9a8d6e303663acc6f78fb311ae39fc1f3819f226a515498d88deab1b5b8c47483e7039a06ccac6938c9c4b1cdc414925e9cdf39bc47454dba9b65b8a859c8230c3e4a0a708c61d10464a0a737ce6f1c214a4e94990b2a5074a4c94150ada52642b292fd29324bd451e8a396e2a7e74fcc7125455a5265152713ce2726a13ae675c84d0a86f0d54a1b50639ed25a02adacf692b693b8e4c48ee2a6231dec9885211a9164844831502da91640b483151a3a916468c8314f959f2a3e727c6cf8d1f394836a45920cadab522cb6a568ba9165a2aaa0d48b2a814e8694993a09d834a4c6c5534d828a4e32705d6e323be2e7aa45cde718295b8e6f388d8a01b1dec3ed900ca7e70cbc9f956a797b64d3cb53520f902a4f7a850c8b921414f569ea920ea41b4834b7152139f463e3c5d6920124262edc5d4914b233e2c64a454e9d8b6216bc74e55738e8e14cca36537191b222e49b85293a52655caac1cf6909ae560c8e68e0b281d588e0d59622a09f23640d5904eaccf37bc46c85c52ccd37be6f781b9269939fe73f95569bdf04dc6f74ec79d8e3a72aedd5db28c544e63b688b910ba44e2aaed18d12de55727d9c17502f63eca9efc8b928c5428640b9462a34f4c6c87551eb9e96118c8f5534d9d564d34473818111b2469c850534da69a4f7c76094c4a69b379c46c934d02ea)) (q (ReplayFast.packedGroup 5 0x93ca708535224225cc7b49351242e4e34b40815f02aa4a1498881a11e9623846e3911e9d07418c9e9947f228e4f7c4749463118e093ca708535224225cc7b484611d06576c94290991be64e3685b9351242e191c0aa938ca133418c9e9947f1d06576c85b846129c225cc7b492850a6a518c8a388c7049e4f7c4749099257a37c4b33935126993a0e21d94e10a6a451c83193d328fe18cca3188c70efa3a0c7fd94d3239a3ecc46b54e1a28e18cc83193d328fe518c4638f6929c21df47418e0b092e10ec2308eb89c1753843bd88d50efa4ccaa70d1472cce418c9e9947f228e4f7c474824f2bb642dc9b0d21726a24d84b6353d3a28e415ca36897b0e6e1d049e9906329c23ecc46b8e0b16ae3de47c695951f1e2eb47d08bb5240248449a78b4d233e2ea490a920d2416455475492d50e8e3464aab8a7d1e823e6c8ab8b492cca2e9c8d5968b2c8a489c76695571f662ed45ab8e0b1ed2366c89a8eb32d022c9cb2496a72b5a596429a90cd18b63ca46459513190e532c7dd9139201246bc4708c912562481aa70d3d31d9a415ca36873729c21d043a592a32392555c46b92cd2b5a14d47ce94c52b12505c21d88d501a656d49029663221e0c9c9ab53d3a8da1cdc4bd905727a640243f192ad22c645147f990830a6a133c74893bd29c5420ea7090632106518c4428f691d3a41427f9d0632106518c44287dd0fd23da47d988d71fe6538c26584cf1d8e3a762d48e9ca7a73da4b4091df28da4b34951905727a614d48318f6926a257fc3b69139281e4cbc4748ed311aa59acaae913511c21274a1b8dc1294157fe5ed905723922ed4705946d0e821cdc7bc8f8d11ae56548a58b1925464f4c7378a7d22aa3d048ab8b4f2bfe2ea490a95411f42468c29a874b0e8e25ec83194e11e025624ac994170876238446a943726463d6c1938b2724aa5a7c5d692012daa482cb229227226a2ed47058f791f1a235caca914b16323d048ab8b4f2bfe2ea490a95412d2a4184b3c8ba7235646a4b2c8c5b11aa238468c93331e26235c7b48d9b0efa0a6c14a940f231a3bfc73b94cb27be208c4099344a7a71d0439b897b20c64f4ca078e911f3257cc9d6932b1e02235c7bf921726b223a47f9881327bd3a7674e908f2712400c46b546da8da3ecc46b546d9d5651b429a95aca8db418c89a824f0c6651b446a8ecd1d42389cb2396c711d2428490788b92166400c88a95850b12034c92c849d2dcd591e76690572c8e03cc06495b502524ea49ae4ea1a0c6415c1278ea12b065b1c47488b922723fe485955839d9a418cb2380f30192560cada90090251481682b9204a5474a8c03d913705c2) (ReplayFast.packedGroup 4 0x831914721b2477c7b49681228d477e8ef8fa12166485c9a89147244a4f4c24d88df2bc614d49a54fa1973e3e84859921726a22f6c6cd91471d56346491290591c2229f431993d311be1124a698eb31f6644d459388d7176a4f7ca65914b222a4554a2a91a31f2a2d5c909905726965b548fa920b11aa473ca454eab9d5651fc5cf900317b62d5c9a79067175a2ed490096d511ae452c53e91551f2a3cec5a6919f17524854aa096451f4240b49058b19228e55cc46a80d30a6618cc463946310264d446cd8eb3164e2cbcb539659219a38447f59283203a4f4c89a8f7911be3d04a2091fb2c2259242f885f711c2324479494592b9d51fe8a388c728c651fc755900311ae3acca2a946d11bd43669e990d89c23451c3e093d311bd4f7e8a3906327be26947088fb311ad38467089146a16723a48a3906327be26949e988df0f821d2c8598fb311ad3fae8a3906327be26943a390b31fd6235a9e9d13520c64f4ca3f8f69228e4f7c474824f29c2415c81996c71c1e379c7379175018e52749b095a32a5e42dc47090091f25379e83193d328fe518c8a390571bce3a42a70d06327a651fc8a393df11d2518c463824f29c214d474188d51bd6576c3be877b2665576e83193d328fe576c85b8e83228e4f7c4749463118e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000000002002200000100020002000000000a20200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000002002200000100020002000000000a20200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000000002002200000100020002000000000a20200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 57, 59, 97, 113, 128, 153, 157, 169, 253] 0x2000000000000000000002002200000100020002000000000a20200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 76 ≠ false
    have hv : Q7.OrbitH7.ext p d 76 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
