import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232463889)) (.fork (leaf 0xe619c32863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x640a813024043084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021c436851) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11e88c)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xd219c32829) (leaf 0x134838))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f44087d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12689c)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee35c69857)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xde19c17827)) (.fork (leaf 0x1762744d88b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1d439865) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd159b244)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1b43584d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb155b2b4)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19623c45883) (leaf 0x1478de))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1298a2)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xde13c1780f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61dc39833) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x120890)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1d61bc3686b) (leaf 0x114621440))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1722dc5a8b3)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x12622c41803) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe3dc024e)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1ce19c31847) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xde19c27847)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xee1cc2b837) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd85a9248)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xda13425845) (leaf 0xb956b236)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf05d9256)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe619431843) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44c895) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61d439863) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x11f88e)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1d21a433849) (leaf 0x11161b434))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c4e89b)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x146685508))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe0dba24c)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1ce1a433863) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1b62ec4d893) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf21dc39837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd4da2246)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1b42682d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb5563234)) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xecdd2254)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa34c62855)) (.fork (leaf 0xea1b434865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1101e9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xcd593242)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be36c6b8d3)) (leaf 0x1141a1))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe65c5388)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b634c6589b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x20238440861)) (.fork (leaf 0x17e2844f88f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4778b1)) (.fork (leaf 0x1021e43a869) (leaf 0x1428d4))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdbdb035e)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1bc2782f) (leaf 0x126645274))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x11d80a)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x6604c)) (.fork (leaf 0x16224446889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf45e1258)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(bitC h 15 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d636c6588b)) (.fork (leaf 0xe61ac32863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2744a893) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d239c53867)) (.fork (leaf 0xf61d439863) (leaf 0x12c651278))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc3d802fe)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d21c434867) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61ac2d83b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdfdb824c)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x105603262))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xde1ac1782b)) (.fork (leaf 0x17627c4d893) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf21d432855) (leaf 0x140850))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd2d9e33a)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d639c71863)) (.fork (leaf 0xe21b43282d) (leaf 0x138840))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb355f2bc)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15a2744688b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xeadce252)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219431845) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x13e25c0f817)) (.fork (leaf 0x10d197) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c54869)) (.fork (leaf 0xe618c29833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcb58f240)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023846f8dd)) (.fork (leaf 0x1d61bc35863) (leaf 0x115623444))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3946a8c5)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3945a875)) (.fork (leaf 0x18624c41803) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x128820)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1ce1dc33827) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb215c2a853)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12581a)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da39462865)) (.fork (leaf 0xfe1bc3382f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbc5712e0)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x4e01c)) (.fork (leaf 0x12223c46889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf25dd256)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b635469893)) (.fork (leaf 0xd619c31823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xba1340e80d)) (.fork (leaf 0x10e195) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61dc39853) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21a432829) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394568a5)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043f879) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a859)) (.fork (leaf 0xee1bc33863) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xba15426845)) (.fork (leaf 0x1ba2744a88d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1dc39857) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd65a5348)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xe21bc3384f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11b806)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2444788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xee5d53a8)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ca1a432825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x14227c1081f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xcf597242)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d6394718c3)) (.fork (leaf 0xe21b43584d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc728e3)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13623445883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe75c738c)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10de14266))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2844f81f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xdcdb2362)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021c43786d) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc05792f0)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x79072)) (.fork (leaf 0x340580a012223846010) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12d82a)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 20 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d232462889)) (.fork (leaf 0xce19431823) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1d439863) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc357f23c)) (leaf 0x1da2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21a433849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61cc3583b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xdf5b724c)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be35c63897)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x131832))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xea1cc32855) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd1d9c336)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1da1b43584d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb255d2b8)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13a2444688b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe9dcc252)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b635c69893)) (.fork (leaf 0xe61ac31823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61ec39863) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xca58d240)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1141df)) (.fork (leaf 0xf61b43584b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2ec5b8b3)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe45c124e)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xa213c2684b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1161ed)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd95ab248)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d239462865)) (.fork (leaf 0xde1ac2782f) (leaf 0x13a844))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xba56d236)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7)) (.fork (leaf 0x11018f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf15db256)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0xe61ac33863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x19222424809)) (.fork (leaf 0x16a2744a815) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61d439833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1d21c434865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1be36c4f89b)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12789e)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ce1dc34867) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744d895) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21dc2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd5da4246)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da39471865)) (.fork (leaf 0xe21bc3584f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb6565234)) (leaf 0x10e1a5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023fc778bf)) (.fork (leaf 0x10f18d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xeddd4254)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 10 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba35462855)) (.fork (leaf 0xd219422825) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13e2744d88b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xce595242)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1d239c728e3)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1922a444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe6dc638a)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda1ac32863)) (.fork (leaf 0x14227c4781f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xdc5b1360)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbf57723a)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x72064)) (.fork (leaf 0x16228448889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xf55e3258)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 19 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd619431823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x18620c21803)) (.fork (leaf 0x16a2744c895) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xc4d82302)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21a433829) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2dc4f897)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe05b924c)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1622b41882d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ea1d432855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x123896)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e639c718a3)) (.fork (leaf 0xda1942682d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb4561234)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x110a1f)) (.fork (leaf 0x15a2744680d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12a824)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b2354698c5)) (.fork (leaf 0xea1b432863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722644a889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239454869)) (.fork (leaf 0x1e61cc29833) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x121812)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ba36c6a8d3)) (leaf 0x340380600a113c26048020))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13224444809) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe5dc4250)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1be36c698cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x133836))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1be2844f897) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x114a27)) (.fork (leaf 0x106a0b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdb5af24a)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1de1bc3384f) (leaf 0x125643484))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xbd5732e4)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x5702e)) (.fork (leaf 0x16224447889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12c8a8)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 3 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e6354698c3)) (.fork (leaf 0xe619c31843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xda1341680d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239c728c9)) (.fork (leaf 0xee1cc31833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc8589310)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d21a432849) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee39c5b8a7)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2022043f841) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe35bf24e)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646a859)) (.fork (leaf 0xee19c31827) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xea1942a845)) (.fork (leaf 0x1ba2744681d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3ac5686d)) (.fork (leaf 0xee1cc33857) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea15422815) (leaf 0x124898)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3a4728a5)) (.fork (leaf 0xe21bc2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb8569236)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023f460881)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12b826)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ca1d432825) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x15a29416825)) (.fork (leaf 0x1762744d893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf21d439865) (leaf 0x13766727e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x122894)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d639471863)) (.fork (leaf 0xda1ac3284d) (leaf 0x1378be))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738e3)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13623c45883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe7dc838e)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21a433865) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023c440871)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xdd5b3364)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021c437851) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc157b2f4)) (leaf 0x3542e8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x610a212422843084)) (.fork (leaf 0x16626c49883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 4 7 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b232462889)) (.fork (leaf 0xce19431843) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2644a893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de3a473867)) (.fork (leaf 0xf61dc3a873) (leaf 0x13c848))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc2d7e23c)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d21a433865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc4087f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xdedb624c)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x620bc1682b)) (.fork (leaf 0x1b62744d88b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d632c5586b)) (.fork (leaf 0xfa1d439855) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd1d9c244)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e63ac738e3)) (.fork (leaf 0xda1ac2682d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb1d5c2b6)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe95cb252)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe61ac31843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xba1540e815)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc31853) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc9d8c240)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10d1df)) (.fork (leaf 0x1d61b435863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14622c41803) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe3dc037e)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ce19c31827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x10e1ed)) (.fork (leaf 0xfe1dc33857) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd8daa248)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3a472865)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xb9d6c236)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x85)) (.fork (leaf 0x10d18f) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf0dda256)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xe619431823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x15222414809)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xea1cc29833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xc658523e)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1d21a433829) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ba36c4e89b)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021fc3783f) (leaf 0x144858))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe0dba372)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ce1bc34867) (leaf 0x107607262))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21dc33857) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd55a3246)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1da1b42682d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb5d64234)) (leaf 0x348390560a814a28842024))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x10e18d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xed5d3254)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 1 5 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xea1a432825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13e2744d893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc214427811) (leaf 0xcdd94242)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc6b8d3)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19226444809) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe6dc6250)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b634c6585b)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd219c32863)) (.fork (leaf 0x1be2844f88f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023c4768e9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14167b284))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xdc5b124a)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1de1bc2782f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11d88a)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x6704e)) (.fork (leaf 0x1a224446889) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf4de2258)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d636c6584b)) (.fork (leaf 0xd619431843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf61d439853) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc4581300)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21a433849) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3545a895)) (.fork (leaf 0x14227c4e899) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021f42e83d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdfdb836e)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1b627c4d893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfa1d432855) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x123816)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1b43284d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11a804)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x10ea1b)) (.fork (leaf 0x15a2744888d) (leaf 0x148860))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xeb5cf252)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e636c69893)) (.fork (leaf 0xd219431825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xee15c1b817)) (.fork (leaf 0x1422644b889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239464869)) (.fork (leaf 0x1e61cc31833) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcbd9031e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023846f8a1)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13683c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee39c6b8c7)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x18628c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ce19c23827) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12589a)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da39452865)) (.fork (leaf 0xde19c2782f) (leaf 0x125643274))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbcd722e2)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x5602c)) (.fork (leaf 0x14224447889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12c828)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635469853)) (.fork (leaf 0x1c61ac33863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e27c4c897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc7d8830e)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21e434865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3945a8a5)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2022043f861) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235464859)) (.fork (leaf 0x1ce1bc33863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xda19426845)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x124818)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1da3a4728c5)) (.fork (leaf 0xe21bc3382f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb7d68236)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023fc60881)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xeedd63aa)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c698c7)) (.fork (leaf 0x1ca1d436865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xda19416825)) (.fork (leaf 0x13e2744d81b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x122814)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1b435865) (leaf 0x13783e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac738e3)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15623445883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe7dc8250)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe21a433865) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf61cc35863)) (.fork (leaf 0x1be2844f81f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xdd5b324a)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021c437869) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc0d7a2f2)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2102202402803004)) (.fork (leaf 0x1a625449883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12d8aa)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d636c658c3)) (.fork (leaf 0x1c619c32863) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x11620c05803)) (.fork (leaf 0x16a2744a893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc357f2fc)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21a433829) (leaf 0x110619268))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1be27c4781f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf61cc2d83b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xdf5b736c)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be35c63857)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1b62744d81b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ea1d439855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd259d338)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21b43284d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb2d5e2ba)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023e4748b9)) (.fork (leaf 0x15a2444688b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xea5cd252)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xea1a432863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xbe15c0f817)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61ec39853) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcad8e240)) (leaf 0x3603c0600b115c2a048030)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x116a2b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee3cc5b8b3)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe45c1380)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda1ac2684b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee19c2b837) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd9dac248)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xbbd702de)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x87)) (.fork (leaf 0x11318f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf1ddc256)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 18 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd619c31843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61dc39863) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc758723e)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21a432849) (leaf 0x1358ba))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x17a2d4568a5)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043f87d) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe25bd24e)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ce1a433827) (leaf 0x132834))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x20230440841)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd5da4346)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ca38c52865)) (.fork (leaf 0xe21bc3582f) (leaf 0x139842))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb6d66234)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x11518d) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xee5d5254)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ca1a432845) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1422741081d)) (.fork (leaf 0x17627c4e89b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3ac658ab)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xced96242)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21b435865) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da3ac728e3)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x11e23445883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe75c7250)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xea1cc32863)) (.fork (leaf 0x1be2fc5089f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xdcdb224a)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x10616f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbfd782ee)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x73066)) (.fork (leaf 0x1a22c448889) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf5de4258)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1c61ac32863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x12222408809)) (.fork (leaf 0x1aa2744c895) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xea1cc31833) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11f80e)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d21e434867) (leaf 0x11161b268))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee35c5b897)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x146685286))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe05b9370)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xd219c31827) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21dc39857) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd45a1246)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1da1b43284d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb4d62234)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12a8a4)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1ca19431825) (leaf 0x130830))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722844c889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x121892)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d61ec35863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a8d3)) (leaf 0x10e1a1))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15224444809) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe65c5250)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be36c6985b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1b23542c855)) (.fork (leaf 0x14227c4b81f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021e43b869) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xdbdb024a)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1de1bc3382f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xbdd742e6)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x5a034)) (.fork (leaf 0x14224446889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf3de0258)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(bitC h 15 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e635469893)) (.fork (leaf 0xe619c31823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e27c4b893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61dc39863) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x120810)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d21a432829) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac568ab)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2022043c871) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe35bf37c)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b23544c859)) (.fork (leaf 0xce18c23827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbe15c27847)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3945686d)) (.fork (leaf 0xee1cc33837) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd7da8248)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1da3a472865)) (.fork (leaf 0xde1ac3384f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb8d6a236)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c460881)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12b8a6)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ca19422825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b62744d893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d638c658ab)) (.fork (leaf 0xf21d439855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd0d9a244)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb0d5a2b2)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15623c45883) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x129822)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xd219c32849) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e440879)) (.fork (leaf 0x1be27c4b88f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12681c)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021c436869) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11e80c)) (leaf 0x10d1ab))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2402803004003004)) (.fork (leaf 0x1a626c49883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf7de825a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41367fe8b309fff3ffc5924ff39ffe2c8a803cb15200e3fcc583504ba00e2c0a824c9e30fe5411e4f186d2a08b278c30b504393ce1782820c9e70bbd40fe4f385dca07b278c2e8503b93c6173a81cc095206f0fbc08c50358c9e1eaa819c9e9007a03b2818c9f309be40be1558318a05b1a6434d8a049dd33ba47e2502b9f9e182c40c8600a05333d467b9027855a27ca812ccd71fa63362811cbcd0d9e2f3a810c1cf13d9407e4f28ff902ed407608c8ead023d406e4f6901980a227ca80bc07f00f1405646788d11f8d404e4f5871705e6173401e89e89d6f27c417a8eb705f940464f58715150a1c4a7accb3b167a3fbe30a89ee9fd32efc7e88bc09fd72f745ef8ff993da05d436f89f69feb2f3451e8bce9fe32fe45fd8fed834227b27fdcbeb1fb22fb2805cbab17522dfc51b8b80a01f03f45ca500da01a2e945ca9001201a40147fb8ba5201e2d545b28b77201a3fdc8018ba5201e2e9c5c68b8f16fe2e045b98b6320162d4a800cb69146a2daa807cb95169628a45a6500da01a403c7fb8b67200a2d648008b491ffa2ce47fd8fed1fe23fd47fc8feb1fd23a247438ac89fd33fa456b4feb9fd62b927fccff915dd3fd67fa8afc9fe33fc45864fed9fda2c727fdcffb1655403e7fb900520063ff47ff8b7b16fa2da45b58b6516aa2d5c5a58b4516662c948078ff31fde2c145838b0115ea3d64579500f962a0434587500d9fee40148018b9117262dfc5c0900916ee2d945ab900b96862cec5128b3ca0132e045bf8b6914622daa803d00715e23f3457950079fde2bd27fbcb5b1fae2d72802d00320022d1a801d003200a3fdc7f98fef162e2c645888b05160e2c0457a8f5715e540167ff8b26a0073ff459a5001a0023ffc7fd8b28a0033ff459b4fff963e3f545904ffd965a3f3c5974ffb9fda3fdc58d4fed9fe23fb45854ff19fea3fc457d4ff59ff23fd45764ff99ff23fec7438e85158d3fee7f48ad49ff33fac5714ff79fda3fcc5844fed9fe23fb457c4ff19fea3fc45754ff59fea3fdc7428e8315893fde7f48ad29feb3fac5704ff39fda3fbc57b4fed9fe23fb45744ff19fe23fcc7418e8115853fce7f48ad09fe33fac56f4fef9fda2b9c7f78ff11cfe39f455f4ff19fd22b327f7cfeb15b53fb67f68fef1d0239fc5604fef9fd22b3a7f6cadd1fd7279456c4fe993c22b2a7f3c0091506002a7f2c0091502002a7f1c00914fe002a7f0c00914fa002a7efc00914e2002a7eec00914ae002a7edc005142a001a7ecc0051426001a7ebc0051422001a7eac005141e001a7e9c001141a000a7e8c0011416000a7e7c0011412000a7e6c001140e000a7e5c9e713c628027e4c9e513c227fa7e3c9e313ce27f27e2c9e113ca27ea7e1c00b13be00227e0c00b13ba00227dfc00b13b600227dec9d700153eee4ea800a9f73274c0054fb7939e002a7dac9c700153ece4e2800a9f63270c0054faf92e6002a7d6c97100153eae4b7800a9f5322ac0054fa79152002a7d2c805000d3e8e40180069f4320040034f9f8fce000a7cec7e500053e6e3f180029f331f840014f978fba002a7cac7db00153e4e37580069f231ba40034f8f8dce001a7c6c6e5000d3e2e37180069f131b840034f878d76000a7c2c6b900053e0e35b80029f031ad40014f7f8d66000a7bec62f000d3dee31680069ef318ac0034f778bfe000a7bac5fd00053dce2fd80029ee317dc0034f6f8bea001a7b6c5f3000d3dae2f880069ed317bc0034f678bda001a7b2c5eb000d3d8e2f480069ec317040014f5f8b7e000a7aec5bd00053d6e2dd80029eb316e40014f578b6e000a7aac0070b6a00127a9c0070b6600127a8c0070b6200127a7c0070b5e00127a6c0070b5a00127a5c0030b5600027a4c0030b5200027a3c0030b4e00027a2c0030b4a00027a1c0030b4600027a0c0030b42000279fc0090b3e002a79ec0090b3a002a79dc0090b36002a79cc0090b32002a79bc0090b2e002a79ac59300113cce2c880089e63163c0044f2f8b160022796c57100113cae2b780089e5314040044f2789fe0022792c4fd00113c8e27d80089e4313e40044f1f87f6002278ec2c100093c6e15f80049e330af40024f178576001278ac2b900093c4e15b80049e230ad40024f0f85660012786c2b100093c2e15780049e130a040004f0784fe0002782c27d00013c0e13d80009e0309e40004eff84ee000277ec27500013bee13880089df309bc0044ef7830a001277ac18300093bce0c080049de305fc0024eef82fa0012776c17b00093bae0aa80009dd3054c0004ee782a20002772c14f00013b8e0a680009dc3052c0004edf8292000276ec0a900093b6e05380049db302940024ed78146001276ac0a100093b4e04f80049da302740024ecf81360012766c09900093b2e03b80009d9301d40004ec780e60002762c07100013b0e03780009d8301b40004ebf80d6000275ec06700093aee03280049d73018c0024eb780c2001275ac05f00093ace02e80049d63016c0024eaf80b20012756c05700093aae02a80049d5300a40004ea7804e0002752c02500013a8e0028023000d3a860028021000d3a7e002801f000d3a76002801d000d3a6e002801b000d3a660028019000d3a5e000801700053a56000801500053a4e000801300053a46000801100053a3e000800f00053a36000800d0005) (ReplayFast.packedGroup 6 0x47664e585d2a3af09b44f651d5849a08f28e9c207040a3f12803c31f13e5416637c86fb1f8d403e4fa8409097a110a804c47113ed461627591849fef3f342e1500593de1d7c54d875aa00727bc4cb900d8d8a1d5a82ac6db0f1e1e0a82bc819102a3f1a7f4c11d144e048a7f5c39b072e280a7fdcd49066a352a7fac87d155a21e28e7d1cf1fea3fec7f5906117b63fa482b9055201a400c8028ff717762ea45de8b692012403c5b58b6917562ea459d8b3d01a219544f4500f96862d5c8078b69175203dc5a5500f96ca2d4c5b18b79171a403c5d05055a0aa2dcc82c900b1711415e82c900b20ae2e345d1900d17793fd67f88c04a39f306460b91cf180e3fd460451cfa0c22f5c83490711fff3fc46015061a0c23ffc7fe8ba3239e415c5c74fff97723ff45ce8b95176e2eac51c8ba89ffb473c5c58b89201247468298b6ea39f414c82a8b74a0a7414c8e791d11ffa3ffc8e69006a3a33d645a051cfa36a2d428e6c9f313da2c440298b0ea39733247ee8ccaa393340c7ed8d04a38f34444058d12a38736fc8848dc0a38b27c48e291c313ea387c4af8e20a38b27ac70f84d31c41470e70f91531c4143b68768e4b22fe3922876d0ed13e9413e7358fe51cd947067398fe71ce9415e82a8b7920ae46d48028b54a0ab41548e08f59209d47068da8b529eb32cec59e8f59010627a28dfc9ef132e46f63668756a37705ac0ee81d6a37327b40f080452161438e4fc90e3236f433c4c051b59696025c5a651b397522eac35386a11f9546c62e48660a35f27b40e78eef03a546b67eb8fc8a35727e44cb8731130d46a615182d90505469e7e982cd05160a0a8d2c9ef0d9a27bc4cb87c50eb9468e3068760a3431d744f7519f8d9a1d728cece03092a38128cdc9591295466631a85c90b85465e4fa88f3155223d28cac75513dd464e4f884d31d6d46460468fc8a31f27e44c08aaf130d463629a89f8a31727e44da88c3130146261c48f0f071d461e80d903713e54616155846ca30722e445d8fc6a3031c444f5517f935227ba8bec68d1f9545ee4f882fd1d6e27d422584431e363bd47e451799e1a3f228bbc4b90982280a8bac66713d145ce4fa84bf0816110a8b8c47f09023f228b7c0b701763f128b6c42508463f128b5c9f322120c8a8b4d07f05ed459e0f289eca2cb1514204853aa2c723bc4fa516192b225744fa829505e9457e35186a51409457648f891b123224747e5869d0d3e28128adce03124238128acc85b10be3f2a8abcfd503f23c940345155928a45548ab84071289455e4a288c913ed455645e89f4a2a7133c4f8515182be435a8a7c261031242d28a6c5130a1608ea8a5c9f7054211fc8a4c477148211c287cc33b21f1451e415865110f1451635486ab1409450e390871d1409450638f8725140944fe4f689f3221e13948788319039e3c3489eceef1f91433e41590cea27718fc415887aa27328fc0ea5137805a27c289ac8c7118a3f1a899c31d13e544c661a8c4aa207100488150e5935a4392897c49b140544b64f690dd148242c2895c4eb063d44a61308122a24f1b0c35e51259c663f8471a512384ba437a890c4090a71447e6c9839f1b2944767018e05124e24a47e5511b867614d288ccd6d1afd445e6e58fdf1b99443672a910ca22b098408e5113882a14ba888ca6b0a6d443e4f984e5063943ae8758e5ea21b43ac72e510b92362464502510987e227ca883c6390cc544164d889ab1409440e2a285389f0724444fb4f9f9f3e3e0a880c9ed08c6116c0ea50ff93621f5c4ec50fd8dea253287dc6330c0143e62a28532a1ef1b247e550f58c8a21fa879c36714ba0da2878c9ed09ca42c2877ce0309063812876ce490a9a392a875ce591fc6396a874c74b0e923f1a873d0a7130143964d98a04a1c71d1c3a28fc6a1b343644f450e18dea253286fc1ff047543760ec89eca1b73df47c58fcaa1b31984548865e9f073e0c7e350d7888e297422450d582e613840ed50d390561d1c31f8600a1a311cc5318474a19f20a47e350cd93e6432c530831ca1970c844f950c99fc615ca863c2610489431629989f8a1870b2c1628fc4a18327d4221844b1dea11fc7e4509985aa426285fcfd10e761b0435e50bd82e611b285dc999130542e60af90b2a16f3f4436086f10d7942d61228a53047d42ce1ce83991f9142c60e989eca15f27e44c789ab215142b63cb871f0fbd42ae4cc899b06c542a64c389f8a14f232c4668fc6a14b161410281a50475428e200853aa14319944f4509f912a2264502509d9116221c502509b8cd227a284cc2cf1f89425e09381291f9142562b0852ea12714bc848c351069e3f12847c5470ead42364f889e921120f647e2828905e9422e1a283411f8942264f483d900fe03b2843c9e907b2020c076508586920d1c7e2508387d60fe4840c80d10fd41fe193832d1f9141f67e7807900fa3f247588ebb024541ee73d8e8aa04b40946715079a04a338283bd02519bd41d68128cdca0e7409466d4ffb9ff62fda838cffb17e941be7fd8bf2a0db3fec5f8506b9ff62fba7f5cfeb17d141a67f58be6a0cf3fac5f250659fd62f8a831cfeb17c13fa67f48bcaa0c33fa45e4505f9fd22f1a82ecfe91789416e7f48bc2a0b340345dd50579fee2d9282acff716c5414e7fb8b60a0a33fdc5af504fa0062d0a7fecffd1665)) (q (ReplayFast.packedGroup 6 0x43b298ece4521d948667219218a637390490c51259c3a449298cce1b2249473670c91cca387385c8e6504b9c2a412a7f9cdbd1fe541366dd904ca22f36e488b91c31b89445e88b8dd0a62f358c98acd4d23ff34dc814d1c71a454176679905ca0cb33c4832506799de419a8e4cceb20dd471e83991c7239233a48148cf8a393472468351c7a38e3452812ccb9204941e665b9078a0ef32d483b51cb996241d2839d31320e6472c65791ff197d472e8e58ccca6273264988cc85261f31bc986cc5b26173124984cc3320b7307c831cff1181541ae5d791b49fe347147f8906b20c62f445d6905a9fe33fc45fe51c5972e413e5b68b82a0a32c0482851c195fe414283dd07b2382413c73851c1a38239e283dd07b238a413c73751c5a38239da892d1251c6247147135125a24a38ea8e6d1cd1c5e471471251cda24a38e2825d04b1c5a4714711504ba24a38da7f9cff3238637227f9d1171ba9413682691c31b8d413688b8dd29eb33d648e18dc29eb3445c6e7505da0ba3d648148d009eb34724687505da38e3472832d06520ba40a467f505da3923432832d1c71a35419e8339065205233f2832d1c91a15419e8e38d18a0df41bc833902919f5419e8e48d08a0df471c68b5025a04a41bc8ff8cc6a0df472c66a5079a0f241bc8ff8cc4a0df472c6695077a0ee41bc8ff8cc2a0df472c6685075a0ea41bc8ff8cc0a0df472c667506da0da41bc82f8bd520cd41b67f88c00a36b46d4836906520ba2f4a8dacff117fd414682891b51eb241347f9904b23994c1e36889eea60b173490b89e8a607106c4fb840f116a27d2980c8c10d8a1cec93051799fa627c417e8eb722f20a0a97fceb313e204a475d813b13d20bdc4478664a12727e42ae9092a5fb27e42b09092a5f73f3c3028600a5f327dc3b3876312154bde4cb89f513360a5422551f793ee15748fb52f5929a13b44f951a99fa646a2979cfd1080a05740ab52f19f9e02b40478078a3c7265c8f1512193f2151489050f993f20cec2a290f914a614e2977d0f913f146667e69198a24f3f44893515d9f9e024c03c515193ea12048a8515f9232246c8af915ca5db3f3c03f833d00f14bae7e8819902e2055a87fcfcf21f5434e7e790d29fcf3f9c87f52e9871e298c1c852e78ca21cdc81552e59d723abc09152e39dae3b341c652e19d9e3b6c1c652df8726289c1c652dd93d2198c544909aa5b721ec54a8882a5b308f45238240a5af27bc3af8a8b0eb94b564fa8f131e36111a969c9f90a72294c29950d7a1ae27d2968cfd701554b3e29b89f8a59b14bc4fc52cb8a7227e2964c46d13ed4b1e3ad89eea58b1d644f752c38ebe27ba960cfdd0fbd4afe38b89eaa57b3f4c3f44fe19fc225d295dc8f113e94ae648689f6a56f24544fb52b5921e27da959cfe313914ac648589f6a55f244c4fb4fe59fca1632956c0f113d14aae33089e8a553198c4f452a79fae18c2952cfd305054a8e04b89e70c4d4a867ea85f8a53f110c4fa529d9fa2055a94dcfdf07f94a667ec86eca52f3f3c03c529581d627a2949c0f513d14a4607689e8a51f03bc4f4528d81e627a2945c2f513e14a267e6802aa50f07544f6528585e627c2941cfdb05854a0622589f4a4ff11044fa527d888e27d293dc44513e949e622489f4a4ef11bc4fb527588ee27da939c47513ed49c623989f6a4df07444f6526d838227aa935c1bb13d549a67ea8068a4cf06dc4f55265837a27aa931c1bf13d549867e886bca4bf3f74139525d863627ca92dc2fd13e1496617d89f0a4af0bdc4f8525591e627d2929c8f513e9494638989eaa49f1c344f5524d8e2a27aa925c70f13d5492647b89f4a48f3f944e85245864627ca921c31913e549064c389f8a47f3f9c4ec523d930227e291dc75713dd48e647689f4a46f26244fc5235930a27e2918c98313f148ce29889f8a0033f3c30051d19fce16527fec4850916280a90bc03d13e1417e82f921717662eac5d48ffd242e2ecc8058ba917562ed43498b9517322e148e88b6901962daa7fec12f13d1485e90b8ffd172a40049199217246247445c38b6d20a246d47ac904d1fe647348258aff14362c02919d21713d22e045c2923123a140065bf8b8520024742918cb69016a2daa917c1b913d548b616c82df1f8948ae4fc89b70e86463a914c9f70ace27dc0b99184a44f031c0618fc4a44b27a43d986132141488e4f6819b02de4082910c9ed02d2077486e521f881a3f1286acfe70afe1652758cebd1d62435290ec9f306320c7414e921b9d763f228e6d1cd16253ff67fe8b9ca1db43b47275219a1da393290bcffd173d3d667ac8b3ea36b46d45a7521592ce2532909c9f100723af417b521193de1e443ad520f89ce1364501520d9c5225ac715520b9a920cbc6a552099fae184442f8630a40f32043ca8c82a40b364c42c8d94a407475c1fa86890235407680e8fc8a40327c417a8f1305ed47fe65e91d7197547f66478c8114aa320a8fdc2f913e147e64f480ed145a03aa8fbc2ab08ed47d64f882fd14320be28f9cee11dbe40828f8c29506c547be4f786cd13de27e44cb88b70eba1d9c4c351ed866e0f1c1b551eb83ae27b28f4d1d713da13ac0289020a3cf05c44f651e59326263c50251e393ea266c14a8442a3c3215c42a8a04a3bf27d414a854508854776272818d0969476e37886f71f8d) (q (ReplayFast.packedGroup 6 0x5cc0ce9020a93b1f243e0823f031227aa7c5d23b1f164b1aa4dc2a5254952661ed89f0a92f00cc9445495a2e24342a18c0872861524e7d092b0a923153c29e853aa91f1a5c34a8a04a91b4b2493982a11dee3f22a45cd69284335f46c59420a7d726dc9f5548986623f22a43c55f0a75521625b8a02a8530974a1454839bfa4d44a0c94819c1638348778df31bf151fe3f592bca8fb30bc0f98c30a8f727dc0b5848121a151e660e9316a8ef42dc7e354759aee51ce6c38d98a36b27bc9628a97258d402e30f877ea0c3418480591b4a8e3265c4f7546f81024e52a36cfc901020da2a1fc24d287e27baa35cd5328d334a469e5467985e1c6c618546593d60624a2d5463a55a4a449708eb31f915186040839d21e5517e61781e5186151766c983ab1b29516e4f58fc9272a00d49f4500993ee40245309272a8b327ac363871b2499515e6f48df8a8ab025c3bf54538ad2157491a545198b23182a27c261047d45666c991591b293e263c28f890efd513627789eca8970b7416b8fc4a89307ec0fe8fc4a88f1b047e35445849a062411f541788fa505aa21c2510496280aa10d34326f64d146d59347209a5082a1ac78d286950f6a1e89f6a883025ca1b53eb8f1e4faaa1fc6cd13d550f61549148a8773e348d0543984c613a48e8543784c20462a1ac793140950ce6c58d9ca86301ec94b542f9b3a36aaa16cce5052e339aa15c2612853067c11d5427854e4a9286fc25f21bd3c8e7918a029ed7492c7b5924ca84b25544ad8a04a847476c4a35421a696377ca0c941f9bd650766fd8e0aa83738a42778e2aa8334d4c8e190eb263641c4886905ea82f11ec5015415849a453aa09c7911f9550463c892a6a81f098c501540d98c231d2a05c723249d50267e98fc6a80f181c80054058476291412054038c424002a00c4d509694ffe4f486130f824aaa9fec24b04b242d27bdd23b1ef646829fdc9e90d16183485053f993ea130c4f586cd12be494a9fbc0b9017a3f129fac7b127ba1eaa9f9c8891122442a9f8ced91daa4a327b7c9f524a64efc7b48f6f249d4fbe4f884c300764a2a9f6c55d0ad248f29f5c6db0f0d4f160ff93c4a76715149d953e993d649ac51d926ca7cf0a4c1cc836aa7cb27ac900939524d54f8e75b90b2a7c327a48af93bf0b964b729efc3e901660f029eec6f30dde3f1a9edc40508063f129ecc8d313f24f5e21088c913ed4f5692b8a5b24b1449e3779126a7a727a4307868b214141169298fa522c54ede9db9044a7a322c44598fc6a79f1ec49e6c6f50f554f2e30d879127931e2454e8784a78f45fc2a29234a78b02fc9c553c38ac215ac91e53c183ce07b485953bf923a4ef648f8fcaa6074c0c1ff841513ea4eee4cb9230a77314449d953b781064ed67f789e8a27327b489c90b0a76745fc91853b18dea25644a8521f8816487a9d7c9b713ed4eb69ce9395010243ca9d5c28925494ea615492a4a207440c4fc53a793d64e7485993a582be498a771cee51dc64b329d1c7d30f554e864f8803327214e7e14692a4a73b07740f090b2a73705bc94e5399883e10747e25397a4ce290c917539583ba07847e4539381920fa41e0539193e20a54266928aa71f104c9c6c5450a754e2e12e824d0312091a8a4d14913ed45fe8bf854d13e94e264f5803903c249929c3c9f9132a22dc91853858062068c94453838c9240029c0c8bf11823f1a9bfc80910f14df61ed89f0a6f7447c6ce537993ee11f42a99274a6ef27a49498a23251d4dd604092aca6e7379c6fb4f599bb636dc7ac53719b2e36929b7d3151b114db66b98d84a6d7353c6b251c7a38e34e29b4cd251a7147266928d3ea397472c8e4530b990e326a988cc8719414c4e9848c70a0e73174638506f98ba31da82dd05b18953fc67f88c26a0eb303461351ff9fe2308298bcc0d18414c5698a93171ae94c5681493151acd40a681491ff1aa140a68e390291a75471e8e3907520de41cc67651c7a38e349a83ad30f20ea4c4c659530fa61e4c4464e530fa61a4c3c644530da6124c346395309a6124c2c62f5309a0b64c24626505ba0c6416c61b50639fe2418c61150179f9e3a4c84290169fe341ac7f88c0ea6cf3a3c7468fcd009a430c0155365a21222829b1cfcf016e01fc0fe8078a15b1eec7ee90aca1f7209c3038fcf0e7a188487d5361914e175a9afc96d0bcd4d764e68930a6b727343945359939a17929abc9cb0fed4d564e586d4a1db272c357504f939618628e2c9cb12c5414e2b68178a0c3418482951b5a0c22e648da91c5176141ae830906b209e2e6a892d12521d94c6698c90eca63b449498e5353a6324c729a8ce011c214d3e6ff8e10a69b3804707534b9bfe383a9a4cde11be14d1e6f08deea68b36bc7f953439b2236829a0cd8f1b414cfe6c88d9ea67b363c6cf533b9ada360299ccd6f1afd4cde6a28d5aa66b351c6ad53339a8e3572998d05d1a6140966539024a65f32a4812532d98fe324a995cc7d19254ca663f8c94a64f314c634532598aa31aa8e7d1cf18854c8e8e78c40a0a72e648355061a0c2414c5b8506196da2e1a83dce6320f5417e730907aa0d3398c73350719cc2399a990d32118553ffe9908c28a39f4c848e78c2ca0db41b46085321a6423ffc838906920be41845ec5321a0da305298fd06d182541ee732907aa1d7395c87550ed9c8e) (ReplayFast.packedGroup 6 0x57b64f9900714be44caaf5c2a306724e7aaf4c0c52511579e7e2916f251157962e48ff6abc7205caf0c88d10f5577e9be906cabbb0304ae955db8e62439a897ce031c0a467489755d993d60934935525793e247ec52c9256abaf27c425e9168a3e34df444691f113e157560fb81f9140555aeab586cf13d5574e0489296aba302b40578fc4ab0b120c24e89f71f92249cac255cf87aa280aad0c9992b41484e90092131f9157369be887eab9736ac6fd904d2b9354f46f555c785564b7aae2c0952b51570e14e8392ab83139481055bf812e56a2adeca5906cd56ee3e687d527e556e64fb84e1259156de4fb84e124e556d6248892113ed56ce32986511f8d56c614995a4ab5f0464516811aa60f27d49839238ab5b26e44c555aba04e4b7aad4c38f14be0e32ad3c29713e156961b58a2306c9568e78983331f9151c61498fc8ab43568414a947113e956861ec836aab3f0fbc4f9510f80a2443aac8d59113e9567604a838eaaf727b4abd959b93e627b402484e522663af487855998f66184c95553b581064ed2acbc9eb09865622acad4d11faa3f22ac9c7391332262aac8d2bb15324922ac7c743136e262aac6c85f277e562e7ea83a71f91562601d922ea2d327c41649168ab0f05c496455859faa3f2aac1c9f113ea0a548bd55818ffe4af2abfc997131555f64f69287143e47aaabdc051227d4fbe4f883d927dd55761ec955caaf33aac7f4556faade27baabbc267204155d645789b5131555ce322812913d155c64f5956b24c955be39c91beaadb04747678118aad7058498389f4aad3194c86755678c96500aab2c9b72479558e9488ed3251d500625b9400a12b27e40ff9094a97b0cdc05f83e7297955861f78095071145f6345917ca157265c855955f852a27d2aaec9f1052a12f4945555ba45e3bcc935555993e20a3c92d5557825604b4501555586720aa49d555539e3a3f22aa8c9eb097a27d4366895f2495553e4f586cd12b2492aaa6c09325d9552e02989f2aa9327a431d90a0aa8f00ccaa2c193245d439e4fc89b721cd550ea5f906aa0db27c49428a6724b1522e1b08a6906c541469be91090766220aa41c9ed02d60774943520d9fb23f2aa0cd419241a520aa0cc9f5241a37f49a895092831539e90694e720a235646b58d532915506ea0d8c1d13da27ac604945f20da309461c5421a41a539c8289420aa834834a0c5319a41a4c629a2d4e726893d6682894e71eb1412e906904aa22f539c88b531fa8364c7a8e5d42d2395419ea169066a0cb50b48325331a85a4cc27ffd41b1ffd3fc6a0d906ca9d353a4a0d8ff0a643506c9905315a9d250b4a0d93151b09471ea74941b285a471a989d41b29d24c4a986d41b29d24c32814d4e9283650b48148d64a3ff53a4a0d91fea61f506ca74930ea0b7506ca74905aa0c7506ca749062a0d7506ca74906aa0c3506ca749060a613506ca74930918ed4c9e9919326a64b4c8c992536fa83650b4a74936ea6a748349a95125a41a449298ed20d2639473690691cca38748348e15349a0a24d229a3d051268d4136a73904c9fe7539c6d88ff2aa7f41446ee553da0a2377aa9dc63d0c823f1aa9cc64b105621e2a9bc2a9071154d69178eb524c554ce0cc819d1f8954c60d281a71f8954be62b8c60aa5b254c4ab8a04aa5727bc39595298f224012a93d5012536280aa92c9eb049a06549175523a51a285c956552189c205c481052bf93d64afc54c9180aa3f49bc52490dcaa3b0cdc85990f2aa370e8c1d48a02aa3327c4196803724b1545e16682d31f8954564fc8743137248f2a89c74327d954465d58693175151d66b8911f28e9543e45793bf24a554363f788f8aa17067c12e8242aa13382c706915b1bea37e2a83c9eb0b921f049255505a9d2506c60e905aaa072234321887aaa030ca41958a02a9ff41fc14f9244a9fb17642e38ff6a9f734d44f98d571ab253e69058d3d1a3e34a2a7bcd531aaa482c68f9368a90348346fe948126a24c748e194f5a1d64c6c88694e4a9e71e04550877ea0171f4c3a0900aa9e341644a254ef8e6627baa76c7910c361e0aa75c921092627da8e7d1092485538e3d889eea3831fbc8b15323a8364c8c8e08c1b2046538c8e751c19ffe473a811d45f180d41466eb93d91bb1506e5e6941b179a2f3c828902313dd41460b089eaa83727d49838bcea41b48344fb941b13d953a6a749051260a4702a74c9eb13e2470401f9050a85b50b44f854e79b6a52646d954e59cd241eaa71d06d26415386325861f2001537e7678ecd255953760588193296d536e4fc89b7118642a2a6cc4df0969535e129943f247553560c994b0a9a7010c89b9288a30b46144fb510393f2157488154d1925a24ac7e554cf89de13844a454cd87a60f7450154cb833e06844a353a583ba4e92a64d37d07964b6aa0ac0b1282944ae4f982ab22554a4ea3093e71f914b8e97192e12525531e4db88c313155316884889b0725530e27784e1129d5306150839925bd52fe5d5812f1751524ea4992aea97b0f2c1e054bb8c9619347e354b99f8e44d436e90b6a96f0134a5854b5916e262aa59c9f9104652baa58c02f251152be4fc89b924693fbe7f7861306d152b654392a8a9573fbc30990f2a953138425a54a78c3e43faa52d15313e9528e938820b24e95286146949aa93f27b402789ed09d6)))) (q (q (ReplayFast.packedGroup 6 0x27cc275805124855c8ea5a89f4ab9f0f7cae75717ae2e4982b90c6dd24c15c7e26689f0ae3b1cc4a6350bda17a27dab8dc64d2da15c66b5f84a112995c5e7fc86dd13da27dc27592c8ae2b13344f550bd89d642f2b89d07f13e15c4619f923cae1f45fc2a29240a7a7454c26989f512b227aab6ac9e92daa2a149e9570d849a27ac4d394d6ae1732b489f8caaa6434c8460e8c24ae13358419f8d5eab0b380cac28e04ad7f5afc4f9570793de265c91d57058c7e40aab81d239156a458a78cc9f3053a0e4c78c90caae030a4c93f4f759eea3e1c7e356ffa2fe141c92056fd916e27d2b7dc9eb0f62553a85ec9f70abe42f2a5bc197296d47e64f483d9007647e2b7cc097204e213c1f78388adef078c0ef8a02adeb182480056f3929e2a7c4a256f193ee461427582ab14e649dab77d1d32cd24a72b76cc0920ea27ac61c8c3b28be306c98b55e1a0ae5782b75c9bd247d5ba64db87312dcf265ca5a56e59f163f2ab71c9c10aba4ac2aedcfd31e92474caed89f8adc3032c8678878a79b1f4c31b93ccadbf41643e986370f554afe4f585cb257d5b769da909aad975b2c7fb56dba036408295fcf67257d46667a29198adb30f3450156d5adaa27a2b6bc82f22c55b56307868b22e95b4e0f481f121655b4641196cf913621e28ccd1db23315b366a9920b13e557d688495f4ad9700fc4f856c9a212226c85992e8ad8f08f45198242ad8b2654a9e53d793ee15749eb9184a8472564a115329933a4aca996d32d265232046418c7914aa31b2b61c83b107a21e282ed6690a8a4b4a9a4c809128d419e4f789971ef554f64fc9231154e48dab37d66f13e93fce7f9953ca68f3fcc9a35077a0ee419a7ffcfff18794c869908c3eaa7b54f49a4542daa7a37b288bd1171b2e36a2832d065285a417469956c1a0ca34baa9fd0651a59445e88b953ea09b36b48265683819a5a0ab5fc4f313d944fe89f89ef0f92095c4f4513f93d61f144f7548da91a27daacdd59b227d58fe3fd963eac7b3d24b1e56bda45a3f1490f95eaa9430b5c1a094a0ad77205cac956799e9259e2ad6c8112b5956868bf95a0aaa3130caa853a5a74a27aaa5bc0af296d54860cd9520a87f0934129943f24955ae620194a0a93b1ecca4e53c58b0e4f129fcc4bd27f15ade39b860b27055ad639c89eea70b0b549c250179d1a405aa4dc2d9293552e67a594b8a963012ca5855ff883a57faaaac2cf082e5552ab3c8252acd561624f9584ad67102c19c828d2351547ea8f89eca9ab02eca6a51a788060d2c15491a6ad631cd436086ef24c14f569ea89f0ad5f53bc7f687a504754126ad39048ad5b569c4f187f4a0eb4c7c83a56ab911a18e443f5375a6ea27a2b32c72f2cc95aa6885915f0f7a4282b53c809100e3f1ab52c80d27b259a49ed89f913ee2664b51c9b5246d5a860908a33023558d61309634ad3f266491a569d937248d2b4dcf2514055a6620b84191f895a5e39c9230ad2b1b0491d51bf8f8246faa4dc41729355a4e6d5904cad231cd4b3e568fa7b2230c919568d833a5a2e0279288ad13032405880cb210227a2a57d4af13f15a1e9cf8fc4a95f20444cc8731295d59c64089670ad0b4f6ca508fc4ad07033c7e25681a60a4a2ab3fc9eb0b92553ab3ec6c524c159ee4fb891d0ffa4ad2b3ccf45101e1ffcb1e5677aa02496ab3ac9f90b0e463287fc60921fd59ce4d29246ace34054ad6566fa4f64a04ab59153249556b64cc87312b5959b62c3960cacd752e47e35295a51a28bc94a56698822104c7e2538da71a4e3c2088fc4a32b27bc8ca923aa9af27bc3e286cd232a535ab0dd61b13e9599e2e28ff6accb182cb01566387d60f02b30c9ed00a213cc85881f503de280aa5ccf471e861cb4a5c5081911a4202b2fc0c1018a3f12b2ec11f143e04829a2d345268d52c6057818b2961596e8ad89f6acb3418c82d913128be306aaa5d54b13d9595e446887eacab3664b29d53f1b4e445ab28c2c913e1593e6179141186144560289114ac9b27a48508a8522e9592e37a87b72c8a1eaab24c7d30f55591e9be888d06c20a544f856458e821cfc7e356439f223f2aa84cbab026a2ea2a72c9f51bc637a46fe935126a643aca72910d263654248e156419342491aa17d42f209958fe9e887ed257958f68c18f598fde4af29b8d3711eb158ee50184dd03c642c2b1cc80720b158de8ad8df91bca37a2b1ac051023558ce02889ecac6327e49198a6d259d58be4f6819f2b8158b63298651226958ae37c88c7128958a64468884ac4f27ac9368a1d24c5589609786a113d1588eb038fc7100e21e2b10c72f0c46501aaa1d5430c8e2dac8308b952a2202c45bf906aaa8727a45c080b516d6550ab0fc63f0c0e1cbcb01561d8322064c7e25523aa4627a2b0dc6cd12b2458a8cacaa12329505ea0b8143028e45c2b0ccf191f91585e636920718ea322ab0ac9e91702550ab09d1c3283f54f4a0f56119c16470a8ddd1bb13d9583eab69394ac1b220c5498878ac17405440392bcac134b247889272ac0f20844128fc6ac0b201c410887aac0720943119000ac03479c8f455ff868e57f614482c52935543e4fa89972a1d57ee0d38e8d05aa00c4af355f980624a2aafbc12b025a3ff484b5485897652128fecc9123fa31b463a55f593e60b2481855f3848628bc11d55f193ee22bcaf7d3bf255d) (ReplayFast.packedGroup 6 0x60d47e35847aad6498ac22c63f2c41610e12482590485610639794a6b07f27c40199289061647ea98acba92a125e347e456598ede1dac958569ba636443278fd28b23f63c7cb4d52cf93f214f42a892cea67314f42a08a02afbf203444d96aaac2b159cb6989f6af475e8cb0a5709ae125f7c99c5419afbe5062bead7d52f465962a72d7df29c95206bef9480a9cf5c24bef94e6aa0b5f54bd19504a8435f7ca105541afbe55029b5d70926d54ceeb84933aa2335c2488c54e9af4653a2b85d7092f465f54b859314a38f5e8cbea91c6a6275e8cbea9312a61b5e8cbea930ca3ff5e8c8ff530faf465f54987505baf465f5482d5061af464182898d7d522614c26bea97a326114c9ebea9326a6475f549918c5318d54dbeb8497d52f465c2c9b750ebafbe43aa886d7df221960f6b848d68b0775f546285839afaa313ac1bd7091ad55ef64f897bd24b54b764a187aab04b184c3d998251ed24aaac12c9f10f664894c1292dcb06b44d436e92b0ae674014b99583393f214f42a792cab0630104944582f93f24b2c5289232b05b45f433557bda9325ef2b3bd6d92ced504e3c79412b0572234c14c64510f5609e0199366b04b4c14c11d499251560860ae929cb03f00cc0639366ae674b1c96b917f2e656076ab5923ab037059494e58198c8a1eaa796c7b3111a1914bee4f23a4fa3c8c94f8f2d24f93cae4fa89f90a7a4b2c7959280a0535f54b8497a31a6a40a2a7ad7df263a53d2c0bd3d911866056a5489f6a60f55ac95d8ab7260d604e6468c5920e5604619d9710b01f256437a8946ab1327c49e989592b1227aac06c99713dd602eada9276a70f27e440b9386ab73159cadc544da89a13844a258098aa6158cb7b5807a42e3fdac02d07330074c4483b580193d600ecbfb57ff918648aabfed3d3128d5fee4fc89972d2d5fe65329284afef27ac0ae97f5899a48babf9c95912995fc619f881706d15fbe91a8ab92e215fb63e997eb8e564f3a756cead1d7244b275dcedb1d765862bf4c3ed23a13bd677b8ef524d95f9e0b3815925395f964f884cd25095f8e4fc88172d3d5f862ae874313f15f7ebef89f71ca2270472957df9ca215a47295325afaa314499251fd98f647f2887d10f13e55b4e4fc88c324814f069e096d31fd550ee2a289f922fe4ecc55e92349f273e4ca1d57dd8e9a48949558f6921b55f6e0c789eca88f1724a2357d9a476436c96357d782ba4e6abeacc4529de311abcdc9f92f364b32be9c13b02355f4675c8fc8af8f134cbe357cf80720cb492b57cdab9237eabe5c9f90ac24bbabe4d305251557e61ec95f8af8f1334be2c9f5123a4922bdbc3d92f6d5f0e4fa8295201d5f0698591caabaf27c47e480372bad5efe4fa82952f7d4c16982803f13d54d8e049833d26c55efe2a29280af7b00fc95557bb849e3faabdcc29524b55ede01b82fea6e34db49b857b5872228ac1c957b393ea4a0490f807d06c95ec6859833b06d95ebe12f80c928095eb64f4808107b2548abd5d3952f53057c9325063af462e54a5f9062af4b27cc1f780512f495e9e7e3960725795e964f984e50592490a835d7a320d65852bd1cb6901962daab9bcc6318ea5cda88dc56122355e8682b92daaf3f54fc6a05613ad26584a827d04f0c515e760498388af3729dc8c655118e6a1cdc7e3506ba0d64184a888b94af3318944295797ad065e561f3974aab0f27dc9cc82ab2b0d5e4e9cc92eaaf231be4930578f9f062aac957578d9d663aec8fd5787a2ea4284b26803f227e48bab6cc3c52db155164f5802f2a8948361d3885b2419434e04b90d2aeab27a40949754a8e351c485997871f915e2e15585672ac15e261ce808b25d15e1e8b89282af0b55ac9615783a0ee322c64f578186723f12bbfc33b2dc95df61c48a6907155dbebb7923caef704cc94d577993ea10048ef56e5a16653041c7808b1f915dce4469772ad9b4724b665211a4225b92bbbc15d253d5dd61b18ed706d55dce3098838a0ef5c2c83b51cbae16472a83cd70b20f14cbeb85932ea04b5c2c81251c7ae16471a814d70b20515dc64fa854508024a02bb7caa3246d5db67e490b3051e0da2bb5c6cb22f95da60458390a41b48347e453d3a7a627c2bb3c78f0f223f2abb2c3392ec70a6c95257619dde3bb493154199be627dca168dfb28324d446f495411bca456c705575f818e012c944546f86d60d9c147946eaebb14fc2a196f6aeb727dc15591f71de24b22bacc5431fc95d5e2c2950aaeab27a401a9376aea708441069020aea33b147658388ae9f0e4c7688388ae9b15742b49240ae970f1c19b83c0a83f433c7e896bca67334a46a19749266635ac99c8d7b267a362c9a28d9d26965a4ca0f9540ae93350ca7d57478d8255c285dc9f9102e42eaba2c051286d5d0e4fc8823247954964f5803b2a495d0631b87b30f555cfe45d967ca8a3323c8fe920728a15cf60288fe8ae77265c4f755b5ab6a53ac7e45429a2a623549ec929eaa17542c5179428ae7330bc3918c30ae6f323462b9072ab2b53acaca56439ed6590c9265735898a27c2a44c9f725622ad495c55859c06381449495849ff735246a58ffb29115cce94f956baad627bab98cfdb1f955656ada9594ae5f3bc493a572d93ea403c25e972b9dea4a02b94d13f247556e64fb81732b715c6e404971aae4f1cec39e8fc6ae4b)) (q (ReplayFast.packedGroup 6 0x63d66d18e3f1c2663d4a35983cb28f27ac4fc994732aa161cbd7595593d65f6c71f89ef240e27c46f989f718ae5afca0d983918c26554c18967527b227acbed842f329e652c4f456759bca654acaac9ef18ae506cc1c8c611b464f6464b920713ea653cbd198b8b28f27acbed89f913de27c4ca384cd14ee10442099955069a161cb419675328a3be411e8f330a9e27a489f824f0c26618c16389f2b2ab27ac4f88d21192e27bc9038c091fe24c84c1d8c5718ca31b463c8c8f194641e4a9f97db1c7e4c949969025266237cc4fb8e131b46506cc1c8c612c2e327c83b8d292e92350cc1b9333267660c4caa89eb099a4f64bed89a7085e652c4f496ab0c26223431c984125b65e1cb5389370cee1a2c346866d1f023e147c393bf0f12653447c59559bca636ca35983cb28f27bc62b89f93286161cca359539a42325c6048ff1264260ec63291fd194641e4a9f8da31c7e27e4992932d204a4cc44f889eb1c2627cc69a920b266e35046ab983713da4cecc6d983d28d641dc64f8c8b20de6464ca8d06b282a2dfac5ccd2118123fc4990983b18ca47f465190792a7e4c949969025266227c470989f31a6a482c99b8d413232355c837983719164cecc5c98f4b23330244f589ed183a517cc8c594f93de269c309888d30824b6cca496a70eea1dcc7c092c4b0c727a4446986321b165363f89412b06327ac2668e031c0a10ac4948927329627a4309888d0c7260c2ca5c9eb049a5fd28ead16f23a965264f789a713ee5aac309889d112e6104b538f811f0a465495787bd0f8e442aca3c9f113e60f9c16380c92e95651605f91d4b287348464b920718123fc4990983b18ca31b463c8c8f194641e4a9f8e3f264a4cb481293311c26368ca0d983918c2585c64f90771a525d246a1983726664cecc7a946b3079650601789e8b27f34f4c90593daa7e5c22bfac9eb00765fd2c9dc145282d64e66519078b26f4b6c4f99935a6fa646ac99c9f1007661faa9bc55d1f8a4244a9b56199d7a5862c98cc393071646ec8d928ab25f252455b8944b25b02ecc8b56fda7a61334b7e894cb2570c9caac56c593f222dcb62592990f6032c12f90b4b21b0d44c865927a1660e4ac92d6a72a055e761a8979cb247182cc8859219aa660f2c8fc03b2bb164761339038b2370c04942502da05a4efac85cc8b3215646698b9130b0a74184bd19853172962be9ca98af2ded645e4f882cb307d6456884830910fe4df4c5959138c7e5782c88c72f29c140ae397902ab21f0c9c941590d81220e22c85cd3d193e41dc69459098e82614ac83d8a91c0964167889394a5331e3c94c5903b0065c22c80d3d3232d63fe8988c62b1fb62647e258fba72a4372a14d4291291624e4fb8e1313ea63d4c498e3eb1f344c483958f7a1664642906cd931b2a517490658f59be627dc4fa8de322b6636ac79c5872fff5ffc4fc58f1a09663be90c910cb1db472cb29936926d6629ac75cd2b1a79483642f920cb1d341ccbe058e79aa66396c1e8d76a9ef53dcc1e58e3a20a262ac70c9f3053a0c9c86558df8ac2597c04a834f31823c0c1c458b9993e62e2c09cc63302563767ed91b2aa8f551c4f5581398da585c63a9812b1b7360c6be98cea3230e4c1c7829d2321636664f9076b1af44c46318c74b1ab0e4cba79552b1a70a8c1c458d193e200e419691fab19f362c9a1937b268a6336b49934b2b92632e6fd98c99c16470ca7a58c7853a432ac62c9f92e4e42eac61c13f140562cec5989f0b1830a8c952567793e20b1cb3b58bf93ee22b454e89bd316162f64f882c7307e00ccc5dc3bb25155b6611482592db20f02c5cd077316f51acc1e58b5aa0262ce92d8a1d24b162c64ab89f72a5a442c4d792aeb15f153cba758ada61e472ac55c0c301220462a0ed34b2b925074aa058a9893a127c7e453b1916e4ec2c53cd791b0e447c6cc58a593d614f499c96f73147095493558a19fc65bdac4fc6dd2cf96276045965ca70b012c0579384b12722b4c49589b8d7e1b64bc8589984025f5ac4bd3590ba962564cc971ca6cf00c49b35893932a563ac48c34d079e02fc1e0588f812a56ba79acf352aad6236b16887ab11753bc9e789eeb11326944cf8a04ad6f1884b5b5029acf23f1a8e3d1c720524dacc43d20b1a3d62169b4936ab10727dc95789c121f16206396872f1f8d61fe4f883cf251561f63f888f8ad2f27e44cc9696b0f755b47e451bd93de269c8de4ef984763be411e587393ee1ff4c39587993ee26dcc1a5877ad4e578aa3fc7fb28fd4f7e1a683cf27bd4f363a193ccb0eb035c945581da50249f48bf981cb0e7249c95c5871a3ae57cac35d86b13dd61be45693b0b0db555c7f4586b934e61a63669194b0cf27b427289f2b0cb3f44b53572993de3f1c4f6872d0d8a5ca48a750df8c8a437ac31c9f1007e3c7ac30cf692141403630989a7201951ae69a89f313e23484905946aa75327e42ae93a930bf474c966585d911a4aaac2dc7b30ece1dbc3d5970520b1616676d8fc8b0af51747e498559b260e9c6ca54f79a6a27cc6958d3d29ed48fe44f923ea2b33f5c9ca558b9b263654a2e958b22b1614e30494a6af8b27d43f897c4b0a35a9c44d8884accf4164b338fc6b09f27c4b6c97c8b09b3f5c7e5584b928248c2c11d823214160c68be9786a26f44dcc18584992462494502583593ee) (q (ReplayFast.packedGroup 6 0x65264f589f1329213344f996f913d200ec1ec991aadf327ac4fc96f916fe50544f656f993ee5be4b5f98531c26360c62b89ef240e368cca497d713d627dc4fc96f913e65e1c5ca90612dda60e463097d517520fbc4f884cd1c7e325cb5f880b31b6201c5d58ba90d4e589435486ab13de184c4fb88ad134e4efc4a6989f325223acc5f96a7255e1cbcb7a876b2589636e6f298db03fe097cc6f94051d263a3c74b819102ba03e4b7798e102ca4c52bc3c9f1099a5e1abeacd2118123fc49909325307631949968c97204a4cc469a89f113e6482c99b91fd194641e4a9f8d411aae60dc99d8e3f13f227acbea906f1916327c83b946b307a35f46c5934326f65a4c7f994192ca6629cc4291cb261641cc636856103fe0cecbcd57d793e627ac4f89949099a5be44fc89f713de5afc7988a530aea0fbcbc3985310165f5c01d824d29ba47d4058991b1e4a0c2c0738fe92d42089c12d80912fee59a4c7657d7ad7e27dcb7c89f930a65f5c4f589ef13ee27c44fc96f932921334bc38a530c2627cc6d18d832d7e384c45689a7325e2534c4f880711d25a9cca999292ee60cec39796f50a2e29bcadf57d79bca27ac4f789f132921334bc38b9513e6368c71f8c97240e315c7098b7f31b627e41f78a531016637c0c884132fae27b2c29c88d128a21eca81863f2269637e12f856131be40e4026831721225582bc3c88d0c26648c31c92db2d562024b53867b226a1cb4b9089ed2ad60624a0a9786b2935be4b5f89f913d6652469a89f113e6482c4f786131a4230247f89321264a60ec62b8c65265a325c8129331266e27dc4fa88ad313e25344d389452d4e1cbcc29863f2dea5bb4c1c8c6123fa328c83c953f1a82355cc1b933b31ea41dc64f96170efa1dc43bc92af11ba4b12ca4c9e9282a27b2c94c0cb0c7e190cb94589f8e5a627aa10d27d14ee49fac42cd2113e227cc69a920b310962f64f88205040e545c1a684cd317a474cb3498c0adf327e4b7c89eb2fb650844f98f8593e21334102820721863e141a7841131813e1610291d32cbe645ab71c9f10076202c8fa89f3061664b4af3994fa1226302a10c9f92df2294c102820713e25084a8b83e901925d2aa10c9f713ea456c4f78de318ae37cc6c19420ad9b3484b6689f0a843368c6908c97240e30247f89321307631944fc81ff18da31e46478ca320f254fc5298e3f264a4cb4812933113e2384c4f98d352416350499a8d57306e4ceca10983d28d641dc64f961718c2506cc1c58319eb64aaaca3c9ef0e5e18fc9089861b0c24aaab7cc9eb2df227e42c380c9280a09844f656f993d627e4b7c89eb13f2651ca0a89ecb28f27ac4f799473062653cb7196bf0c26223443d80cb13ee540c31f9135129e3e147098c57240e5f6c5bf9928adf327a4a0a89ecb1db27c401d84cd13f2645cc8d909107aa4ce4501854f218945360af8f22b2533794446887b01962e544f589f1099a368c71f89f9192e27ccc6d85613252097c81c830b062e0c548fd9561036a453494f58db9a4230247f89321264a60ec632932d204a4cc483096ed307231848fe8ca320f254fc4f889f324164cd469a8d411aae60dc99d8df313ee360c4f58c6d2c2e327c83b946b307a35f4c6d8d8b1c0638149a1937b1252249c9a29693236663b27c2c9f913de269c4759195227e453c4f656e3b29e2e54c188da3328e27acbed8e3f13f2325c4f792071be6315cb5f8e13101624fc4f983ef2dc6360c7099952adc73794b718de513e60fbc4f78613172a27ac4f884cd1c7e27e464b92071be6315c397863f2dea025c7c285610ef2097c3be877125625cccb7c913f069e5b1c122965f0a165dda7c2cf8532915b8eb538fd113da2884a0a826116fe6524c6f9038b29334846048ff126424c94c1d8c65265a409499890612dda60e463091fd194641e4a9f89f113e6482c99a8d351a82355cc1b933b13d613346c18c6d2c2e327c83b946b307a35f4c6d8d8b1c0638149a1937b093a127c9a29693262a63b6ae497d5290241cc6f4930b31d9654e4fb915b13de34846048ff126424c94c1d8c5718ca4cb464b902526622e5483096ed307231848fe8ca320f254fc4f889f324164cd469a8d411aae60dc99d8e3f240e37ccbe58c6d2c2e327c83b946b307a35f46c5934326f65a4c7f9934b26a643ac834907b221a4c6c8e18e0b1bf650b4b2998a726d64da48e5930b20e64184c8c4f8596fe00ec8fa928b0616039cb50594f93d627c4c1884cd328e5f6c4fc994f18ae27bca0d983918c2648c4f589f130621334ca392071be627dcb5f96ab111a44244f992db101624fcb5398d11f0a27b451098e132a6223496d893f13ee65244e092eeb2a73794ca98e031c0a127c7e489f9067643e485996e3204e5da2ca7c9e9007609349f497f7329e5f6c405994323ea27cc8ea8305069e4a92ca7d2db26fa646c4f959438aea3cc4bed89f1101647d44f9830506120ca4193992d13da4244c575831b06227dc4fa88ad1b4638fc64b89ef240e315cb5f941b3286653cc1c97a318c262e2c18cb95192e315c83096ed307231844f78da31c7e481cc5c594793d65f6c4fc99470b0e032411d826113d9651eca38b9520c227ac4fc97af1b4627bc62b96ed3072318471f8c97240e62e2bd7c4130822597c4f884cd2fb627cc1f799172cd20244caad74513d9) (ReplayFast.packedGroup 6 0x27ac90296bf1e6215d4a35983d1afa4cfc4f7936f93d25f7c4f889f3241634d45ca8b7f1c7e27e46368da31a42517c64b8df313ee481470992072b7e453c89f824918ae41cc98591cb310a35e46c68d9d2d263fcc81489f51bca57246fd948126a237a49a9965321d63664834936f20f62eac5d4910d027e4c6c8979610a053611430989a7232a1b14b539503205156fe4f49845111a27dc4df80cb2d12581443d8809108e60d2ca9c311062a0462c76d33d1b164d146ce94ddad2650766f989f713ea378c8ad941ca62b59a4c1758dfa26241bac92c8c7324a44d2bb9c9a72ee54b164f496a912ae1f1cb3956a9ad5227a2c5fc12f1fd16146446863930a14866ae48de91bf637e47058e0723864862b12d3d3099a5c64c8bc8ad13e94cd61a783512c3a27c44fa84cd266a0314c8b89f2b1b7212c4239488a8e751cc82657d5aeaa42ca931d263142e4992bc3d41b30715bb6b769838b1073554c1e58918b0e6242b4bd3d908025a5a860c12d21813e864f5824d03226002b2cc6512d4d43064fa840126724302b7ad207191565564f5824d0312452ca2d58e5a8d663927c2cbab02762ea2bd7d4c51101616ec2d89f2a433449482590eb243241a4886907ab0b7616c27589ecb2130fbcc86583f93e200ec1ef84d132355b664618944b0f761ec4fa59139e8e644ac3dd281147649eac13c0c5304d3cb6ab59266b09f0984123514d93ea04ac096914d212d5f765d498c3827a630ac99d4130ece1d8ca494f8b9dfe3f1279aca8d20a9624e4fc834d2f354c3e03f95d2a35b380c702911d093e12748d65311a7d249b4ab59162b26f0304062965f02ba5bba99ac9f50a46142cbbb9090a9ab3fe495756e380725f92c96c305316540ae0c39898b223099c08c58cbad26594c7f9942d2696632a792c94f10f64f4cc9a4fbd9f523ef433b9364b29700cc8fd58f3893a4a02c64cdfb29024d446f48de522b66322c2dc9f713de6254c2d57a39d864a42c51c1df31456526a168dfab0b727c4c2d89e913f265244fb97a331e662444f957a393e2616c4f489ef32921cac4fb96bf2f4619443d4962d128a5a9c36e967d329627d2bd1d7a33292616c4f489ef13ee1e743cd8f2513de5afc456989f325e253440596a727a647d44f9860b322240ac184809701625d144f64f2593ea3c944f957a3b292616c4f797a313e627ac4f884cd13d2093401d89f91e4a646cbed83df07aa223c4f697f727d264b443d84f109ba4244b7b880b2dc662942a7994f23195e8e4f9994913d627a412689ef0e565e8c4f589e9049a5f6c4f680b104c25352bd1c7ab13da475c0c480b129a962461f382c7312153564fb89f5115a65244f889eb13d200ec4f7872b2d7e53544f8920b13ee27d445699491b4634846048ff126424c94c1d8c5718ca4cb4bd196ed307231848fe932f266227ac4f4803b170227bc90386f913da3074c8c945f144241bc6458ca520f254fc99a9937172a40e4a5f930d18da4c449879077239634a4b669749307a60dc99d9892a9ab1eacc97894d13da1f4c40593d32e7a47d4aad812720fd64deb5f99232d4e253c9e999369e4b27ac4f884cd13d200ec4fc872b32360f7c447887f10f6442440591f51e4a0c2ca6a994f2dc6652c7e7860b322240acb3480972c625a84ad7853d1e69652e40489eb13ee5a9c89a97212ad6652c0c489ecadc7202c4f489eb13e213348fa830b29aa653c182824d007608dc11c955b2fee41fc84892e32862145cb715947a60a4aaac2dc9f730b66524c7989f913d6651c4f786130f6622343228f8b22fe27b40c4993313e53e2eca489f731e627ac4f884cd13de184c3d9872b2d7e4b1c8ca8f8b2ad65f74c27956b0c8a223430987b313e227acbed86f90df6652c8238f2d25561b5c7a8803f30f5613ec0c89ed0ece1d8c0c4994b1e5a524c9ec91dea087552c821593393f20d344f884cd07ce0b1cc5e84f109ba64ccb18979b25561044209854f2d06613cb6c99158492091ac3dd3612075616eca3994913e60fbcc15880b13d627c426689ef0f6627e4395985b13d627cc4f884cd3056202cc6883ef13de1ecc3958223046e08ac11c987b13de1be4c8a587bb03227b43e98a21274a6384c3d585bb0b645fcc1f982b100e27cc4fc97db20b26424bd78f852c6160fec0c89ed0fa606247c296310822104cb2f983f2e8a0244b34585bb056201c404864513de184c3d9872b13e227dc4f596bf258e4654c2d956b32aa55acc1588070c8a27e439589f113d65afcbed9059127e652cc8496f51e5a5ebc3b596591f42620acaad81913da1d943b1818925ce652c89a94931e59651e4f7861332921ecc4fc872b13ee27acb5f89f5134e40148ca994713de27d4ca487b30c26269c8ca86c513f227ac2c39914b28f651cbeec8ad13e6191444689a70c261ecc4f883e7058e6244bee92ab0fe20f1c01f97c73235651e4f787b30c26269c8ca86c50e5640144fb88ad3056223432289f3100e5a9c1f7985b32125bd404b876b2926651c0589954b22b1cacc15864513e6202cb53991532125bd404b82392e8a27b2ca4c9f713de6254ca457d789364322aecc0bf007651140e395d8b17b27c416398bd0326653aca4c9f913e265244f982c70b0e0f9c064974ab0a73c6c7e456f983120984b639405227e032c955594f840e08148e99669329d))))) (q (q (q (ReplayFast.packedGroup 6 0x63a64f78c57240e63a29b0c4ab26c1620e68f9882b08b0cec7f5838e9e3f22bcac7514da29a27d2c67d205319d4b3e6c68d9cb1074724c418d3526d14306093812b02524302b52c89b0c9e21fa9b0c9f3224613ac4f6533b937252d2832d5ff21123f12a37c3d928dd561e7498e8f2b0d5bbe74b8e932ddd5e4e1028e932f254f363db93ccac173d147a4960ab2273d04c89589b918e1cd4c4d563f9e8a3d24b1f55fb9d223a3cafd532fa65e4192812d02520c94cc69979330a0d3409499850eba1d641a2838d0eb20e160dec1b933aa40b60dc6be583bb06e35ea7ffcfff30754c86990983aa0f3329483c5839987660e299ac569138227dac52c54131495e5e1639796acdf61ecb37505da0ba27e2aedcf452bb54e8ea7793a2a1bf032c86f57cfaf9e27c2afcd5f913e156e6adc89f6afdf5fbc4fc511ba23627e2792c9f32212014489951999e824662c12c39d0ace0cdc1f3808d05560e52b1ecf452c7961ce1ff818d097e52a29dcd3d927714b163e392c4b2472064c91502b882640aac4fc8b3313d61063039840a6cf02bc9b35307a60e27d2bc7d78f13ed5d961439764ae334f4cb8c54a188065282868d0d113ed5486a9089eca24f1cfc45986dd224d411eab59046a083552c820588daa96279c2ed503faa9640fac13c193304d588601a812903c2011493456c7892e126484b5421a84227d28a6c12b025a555c8a69339092e61eac81d53f20e6640ac24d8491c094a9614c92a4a053425c08e5667aa763d94b33512393e627ac4f889f7224622b44fa84cd20525b1cb10803b3236223c1e7988cac435b1c4f689f3224627dc45688c5118e4f64814985b13d254ecc1589f1058e27bc4f486130f6627ac4fa84cd13ee5afc4df872b2c425cccc0e90590f1e60644468763031261ccc1256c7a24627dc814985b13de231cb1696652d4d5be60c581871f89448e4f889eb2d7e27cc891803b2df20f3cc8d93d3129e21dc4f789f713d627c4891803b13e65be41e7991b099a27d49e9902930b65afcb63894eadf327ac4f9912313e200ec81489f730b65be479286512d7e4cd432889eb13e200ecb1c83d924093c964fa84cd07b2646ab7cc9eb13e6448c4f8803b2df227ac4f989f1224600ec792936113dd5be64fa84cd07b2646a99ac9452cf359e482c4f25ad7e3c929b0c9f72052616cb63d6652c72627cb535123a05227a432289ef20525afc89189452d8e27cc9b0894f27a627b4c2d89eb13e20b1c4f497db13ea27dcb5f89bf2c4241643ff947f25621b6c4469824b0ef62ecc3b582593e227ac4f487b30c265ef419392ab304a00fc7e58fd72f5641fab63c9e9205219144f7985b205227dcb5f912313d259e4b1090591289448e89189eeb24b126424b8fc89eff1ee43d7910aa247448c9b05907b20e380ac66d3451b3a6332962c8932ce5448e4f490290f66184c4f889f730b627ac43b886b100e4aac01f91232cca4162891c3c724094d864f4902930b660ac322908113de226444a8809100e27a4322888d13e227dc4f596bf0c261eccacc92252a2200fc7b4903b26c22594891864513ee5894b329058a247448c9628f7f2cca41627bfc94d30323ebc4b089a532664b1a891c809100e54444fb978f22464b9cb5396391efe5c82891c8452245626639587aaaf7b5ef48fd58fd9916600aa17cd8d285d448e42492b69eeb04d483f5599ab3227a2c3bd56d20fd5e567be909aa46f59a4919502993ee40a44fc88c330b626d44f78999246d62ee1df98baa40b27c4b5f89452c4a202c9455029a05248142c389f313e20b1cbca502981924812b44d49d214148164fb985b240a27acb44941513d948164fc89b5118648dc4cc89eead1327dcc2d968930b627a44f6920513e227ac0c489f72d7e40a44f9982713de27cc46189b52fbe06244cc898b0e7a1cecb539877128a5834a8180cb1eea442489197451fa659e4292808f31fa27d2814d20513da27dc81489e913d627c44f7818927b222b44fa989903fe616cc9289f31f9e13c4c1390c31f8a5b1c4f589f3115a4f6499a56c793d2184c44689f103125b1cc2196f9049e00fcb525029a05227bab44c9f9136a230c91b899913dd40a64f48613240a07fcc2d888d13da27c44f5818913ee27cc27898272052616c4f489f313da2884bef92052d126472814d1232d8e610cb7c80cb018244fc127803f10f6202cb52902913e95a964f884cd2d4a4b3c78f50838c7e190c7e35689b0b627a4bef89ed13e613c45109205111a5afc065887b2c0a20244059689113222544f4888d13e6032c84180c10aea27ac4f88189304e184c12e89f7137e6114c1a96a7204e3f4436e90cb1f8a5e3c193832d258a48847e489f501125a94b1a94271db23b6c09885190a165f5ca805335a66a6302902c9f730b6481446195ad13dd48164f589ed13f25054c2d92051a42325c6048ff126424c94c1d941b3072319c9969025266231b463c9451194641e4a9f8b7f20d66464c098c9f20ee34a46a193332e9260dc99d89eb13da0624130946b18ae41cc4f792072616472cb66983d1afa4cfc60e96bf2b7e08fc12789f309e24dba886c5452c6151ae6908c9718123fc499093253076506cc1c8c67265a40949988c6d18f2514465190792a7e2dfc83599193026327c83b8d291a864cccba49837267627b4c2d8c1d13f2) (ReplayFast.packedGroup 6 0x2532c18c9ed13e613ac4fb98671e564f4cb5f89eb129e22b44fa84cd13e14d4682c989f1f8d53c640a881929e14d967a786cb20bd3caeb5f94451e5627a49b2935130ce27b44f984eb13ee19144f489ef0c261ecc8068819306247229b2d36526a221cccab89f0b1570984c55595793e65afca22935126ca3cac4f68a2130ce655c4f75877902a206482c9154b2af27a432283e713d21cac16389eb102a206455690592b324554cae930523ae1f4c0c4995730ee47ea9b2c9ed26a2619cb5f9445102a206482c89f309d627dc9b291c913dd4d964f7936513e227b44f98a2110164d4440696bf288a576479589e9102a206482c88092c8a13ac4fb91352d4e5c84ab583ef31c213c43228aad103627ac3d986132b325ef4982818906520c14c8d9747245e3cbcc57536593ea27b44f984eb13ee5afca229351102a619c40c9059101a3cac4f48645155a576440d887d128a4554b1591351f9a27bc395922532ba1ecc30997331f521f4c3ea89f10f1e4d94ca788a32d1e4d548bf904723293cae795986713da27cc27589f7115a13c4aec935110365afca2289eb101a205440c9059325e27c4c1f880b10125a9c01d91f52c8a5c84126830906520c141938f2c9e5757649a8881b2d7e51144f689eb13de1cac4f8803b13e613ac51084f1307e646c4fb880d10320f541f78f2b10162024b5391f531c244d436e824d060a3cb4bc84f2b93e64d444f5881b13e200ecc8d96bf288a2064c33881520b20f5440b89ed307e13c48aa8f2b049a5bdc0c4926a9e5b62bc796596d903e207482c996ca6a327b4a4084eb13e562f683c993ca6d727dc45986dd255d5cceb9989eeabb327bcaec89ef13f22664b5f944513da13844fb96d393f21d0c4db96d2a0c727a45c09062abb327e4a57881730b553766f18d831b164d0ca6e51c9b13e4da6b53992eb2db25fc4a257379d363a6474e945ab197355cc1b5481b0ce448ac74c9f908021574862544593e251149b0881713f2161c64b89ef240e31b46048ff12642315c6328c79191e64e44f589ed28be51149b08c1d184a64c4630961731b25b0440b89f932a26464c748d2b2e924c8c995932f1a864cccc1b84ab2902632c27589f2b197368c40b8e3f101a360c70989f71be6456cc9f9205310a362cc53934326f6632aa40c9ed290213ac4f954819bca27d46d18c9713de481c6368c091fe24c8462b8c6518f2323cc9c89eb13da517c60e8c2532623184b0b98d92d824d8440b89f932a26464c748d2b2e924c8c995932f1a864cccc1b8e3f101a360c2558e13327e325c4f78c5713d6517c6048ff1183a3094c988c612c2e63649038c6d2642319463c8c8f32725b0469a8d4129f637cc90298cf1b16380c702934326f6127424f93452d265724a408de92ca6629cb9b8b7f20d66464c749884ae6f15144f5824d28ca0f6474c80812f6151164f6944509d627cacb5c1dd2c4d51164f889f7192e27ac4f6945f1812511483a993118da3fc49908c6718f25144c9c996b32325cdcc6c96c131d234acba49323265a4cbc6a19333306e27bc40b8e3f101a360cc338e1332da21cc9b488ad134e253c69093d3239257644f4861326d64f4c4fc89eb031223ac8ca913f13e6137427898bd26a2610cc4992d9038e153c1dd96272cee10f47f2536b9bc627cc9059921240a362c9a1937b268e50748269885314d4da6cb5996d10ea325c4f589ed28be3024a229075326231b47f8932118ce31e4a28993932325cdcc6c96c131d234acba49323265a4cbc6a19333306e27bc9038c57183a205c71f880d1b062ab4c338e1313ea379426695d913e6482c69a993f240a362c9a1937b268e34849b4936aa6a3090c11f80cf329d4dae4f4861316fe37cc4fb8c9726d6629c82694192b9237ec9a895411c16380c70289271252127c8d9958b222e5c2c5ca917d01920984b44596d992e27ac4f6945f1812511483a993118da3fc49908c6718f25144c9c996b32325cdcc6c96c131d234acba49323265a4cbc6a19333306e205c71f880d1b06619c7098da3327e48146c5934326f65a4c7f994192ca66214c53596bb0ce27b489184eb13e557664f581892bb151161309444b23f647c4f55831955a60c482b5429a8522512cb4c585102e27e2a73d46929cd653e10282072186653acb3c2d73181659610380c12809658e16893deb29727c4165994ab2c33184b0b595f9a5264fe4f98d35241664fac74cc6d31d141ee30d8788a1d743ac83d595d8f666062a17cd77285d656e8e9946ab2b3429cac7595793ea27ac0af927d1dee4992b99c6130f665ccaca6d3a528b55f76bee8baab007481cc014f878f664012c31cd99209951ae058946aacc702ccb314f33ad82350277ccd9b20994bc610192f0aba710948b690912ba5651644e96eaaceb2a3c3c455bfa68e56fac5cc9951e3d4756902983731d956762b0959cafaf619cbeb5943a3a6093412357698c261ecc8ca58f5a0de5bd2b08c6530ca256cc9e8931b8fde560282fc72b28261d82838d07120bd4dbeab8923aa88b41acaa1944516fd53769a2937b29b956fe826941caf3b1584bce584facbe613ac1ed61731b15b3653c9232a3970b1cb31530bb04e57fc8e9500d93de1cd43d9900ca8d709340c4984ea0ef418498b541b9aae60ea992c08f252d56b63959740afaf27cc89184eb13d9)) (q (ReplayFast.packedGroup 6 0x31eca2856a19d3e3a6404590b3071d673ece796a11db63b4c1b259cf9d9a3b441b2586993de1f04c3459cd93d2184c44690a09dbb3b7476a8364afe73fb4bf959cb86720aa496f59c9873a022c09392d0b38f12fc9d259c5852a0db2ce1c585246967064f982ab07ce5c94048944ab37f0b1c4f859bd93d627a44f8803b2ac64f92cddc08b25d23b6c08d58d5b1aa4522cdcd06b263e3094c988c6326125bd44f758a3b14627aaadcc9f70552105cadc59b79c1653d68e194f4a3ab378c8ea59b58796598acd9c959128d600e1f580c92e894c369869802b13b049cc4e5849b092380acd8d56b1ef564460479910a4c7498c4f552fb972a52fc8ff4f799ef24beacd7c9f9219e48c2cd6c9ef0c1661aac21d7ed031227aaa3ecc2f186227b4a3e9842b357025c3408118aacb27e43a19564b3533bb4779957cb34f1d0c91e59a586ca0cfc1b283612c8e0ed443d555ba7d2556cbe859a393f2208c8c559a193f226d4ba1599f867e0e64ad254dfa1665692aaed55d13e1612e0f0804922715ea64f590b3273a5ea2b20c88b2c816656cca82c913e166664cc9958b18f193cc4c5991812248b2ccad99513de66449ec9116b32366544fc89ef3322205cb3b5991b32a27e44f789990e726644c6384e513ee66640cf89f1097a12d411c858932d248d4111984b0ad260ac43d8ff5209a27a49be910923ea41fca6f97ed2e8966768b8999b853e49d2cccd9990c8a27a2cccc0cb13ee66544fc89ef0e726644bf1864f0ad241348a583ef212e4452ccbc3ef20615b5e50294252dad4a8639192a0b32b66440cf840909ca161425a84bd13e1664e7788eed28415caeb95929ea9a3429cb905459a8b242c2786d1331e1a490ab07d1d72c1d66360579288adaf259c4a8599193ea25644fa89ef332227e439c87b12ade269c36688b72dae48c2cc8c6f513ea66444ac89ef0e5627d44f789a727b21b3420a89f713e2108c53d87b1237a3dec309998d13d24e14cad599193ea2564cc889ef0e5653428a6c169229953464fa89ef134e1b343d884e51ef627c4a6885851e2553467b58f8f1f961fc491c8ab513de269c7bd8f6b29a247dacc8c9f512b227bc39589f513de269c36689f1208a465c3d88f7b2c86161478958998fa66262cc7c64f2fd966367b590f6b31722bc4fb5989809e3f12cc3c09125d9659e1a59966b30b022c08d5975864e65d2c5cc8173171660e88c933cb30341fc7e4829d064965fe25c832b23e965f60b48fc8b2f706349ca81dab2f355b4acd5977a8ce5ce47e5540f84b2503acbac29d248965ce1339222a63722c498d52d7859227c27c7c9ef0d8e49347c792d6b2e31b74b58596f8c2646f287bc9f5277e494cbe290f6ad13541c7e35177aa0245dc92d570bac86494ac63d8c7059227c288bc9f90e7242eaac5c5652fd159de4fc87391332448ac63d8c713f259dc461922aa8ab475ca2a567787de014481889f6ad3b27e43a1969cb127067c2c484b4b08707ac7e44f2d93ea653e4ac88b722c53cbe247848914055a7e4fc87392d3d633669497491a8660ec9998d8b306e4d0cc6658c7b18e0b244f856ef82b6058cb7752799de649e2c63c585318d5d1e10b9500af7b3f2483f80490649631e4f795a7318e4f6420489f5134e1b344ac9162b18f569c02883ef318e067c27284b514b627c2c63c9ef318e40c44fb58c793ea25644d386cd2e0559963289664ad2b1cd4b4a4f9d83463e72b07cff9204162968b684b4a8b751e48119930aeb727dc2ae975ab11f0144133988eab6f05acadb514d83d6547a933c781154a1e0ac57d4fd1f8d60fe2ac8a029e63051c934502d9232246c81654f18ab25fa290cc0932b51401e81390069e27130c8ee5479a0ea51e4c1c5029a35e40a2ac3c9f70aba561a826d04d13ed3c2e7858f1324b941360b584812011623e1f7988eb14f360cc53937b2ca6413490c573380920cb4af64f9d83363f129b0c3e7078163d662b8c6131ea27ba891d235157a48c2bb4d76913dd3cae79589eea88b322c83c4f2b9e565afca22872b22464d847ce89ed13d62064556887120b25a9c4f989f109d627dc46396252e4255acb9993611032448cb5389ed13e613ac4fb96bf288a3e7482c872b118e5c84ab58f2b29e227ac4f89625101a206c4058f31307e00ec8fa824d07de0ca41828327315e499ab99d599260a0624111922ea9e34d8440b89f8a247448c4f7592597562ea409d9924b22f4f4c2669917129d448e8918f2b0b0e27b44f5818913e227b4b5f94451e564d844f984e5102a2064556987709d627dca78962d2c56415c82c894927a621f4884872b144227acb9989f113da27cc2728f2b22465afca229361102a206482c894927a62ab427589f729e258b443e9109115a27d4c3b872b32da137440d8f3113d660fc126803b229a516cc8d926b0fa60f54ba096f70a9e6292b99c9e92b325ccccae85c5260a475c3e99413044608e47ed960f24d5516e9d28a2113d600ecc00926b038e56bc045809120fe516c86198c6b14b27ac01d84cd0312088c11c92d3314a0f5494755d98f22468abeed3d912896496a8499252fb9655e95b8a9d1f05448e9b0881713f14d869b08f2b9e56619c4f689f309d620348915831b12e410a795d8671e565afca2289ed30b627cc275983113ee27ac4f893d3099a27d445688192c72) (q (ReplayFast.packedGroup 6 0x3f44d4a833f344627e4d4899f72b4a425cd495a95b13e27d2d49c28d22796a468bf9a00b08f498485f9846b51f45fc2869240b51b0d34b885a8b93e60fbc1559724b51337cc4818df4b50f5f6cb5f984ab50b27a495d89f12b4e00ec9f79089213152564fb83ff292950fe4fa86cd12b24112946c7a534c14ab64f492ad251a485ca1f54ffa9fe3f22aa0da190d9a590cd0855cd878e5732d04cd771b1a4d0c9a2934b34125502d41d14123016a062319020ad4726d4b518aa3247969fe7fc962eaa9b5534b5e5a7da9de57cad3dc9f9116e46aab66c9f92d9a4632d3cc2ab07de0e52c3dc9f51f9245c4c3d5723a2fe1514b915a779ff205cc3bf51898ac202541339189023667547e452d1826a4b42d3ac9eb27ba492acdac343336969ce78a8f1d24fd67c64f4909733e23f22d38d09b34df4c144f85a6d93e20b549d053c38ac24f0c86789f8b47b0cdcd1e93e6b07f153cc1f5a6ba2fe1514cd75a6993da01244f95a6793d6057c0ee9262a0630634a545a35b46a40c2ab7ce9f1d320cfc85995a8af9327c416497c8b0530dacad2937d078e60a44f451658b0a45929b2c3e92e953ffe7ff8c2f26423fc46048c07149a30c2cdcc9ed13d6063c37e515393ea454c4b0503b93e24c1481d503d93d2485c81e54a3824e528a8bbc2c922ed64b6162992ca2f33c0c8bc58b1956e62c27acd6391eb15c06b8089f4b2fb65f44f6530da61a27bab08c80d2c2161464069850adbf1d0cb6f52e581f64b9282dd05b3371674674899d0a9a33d0ca68599f902e667acfdd05b33f53e3e7c789ea9eab3d549b2533b90464ceaa71d4e32add6846d0889f4b4cb208c19f96a0b097612c4f65975b2ea27caccbd99713e565fe164997ea29b45344f656ef9d1e5bba789c2c91e25645e2619916ae675ccc4f959458fae6512ad6c7d32b595bf626196fcb4c75afc27a511193f244449665a6193f249045599230a5e30d2497859c981026722d2fc351040e02dca1854e190565382ce3d9c713d559d6b3a8786a3530d3c8d459aba3ae66aaa5bc2df296d5ade40996b6af273a3cbc9560b9052582ab51d6a313f1697637d89ef20b25444303908eb4b73a7474c947cb4b33a8c74f947cb4af27c416389f29eb31bec82c86f920ae3d62d2ac82b280d3f9e44e89691fcd694e9e999dcb4a303a49174eff9dfe3c1c9645a4fa76a559ad26c6c5211d3ba685997b4b1c74794c715235a3ca48d2a51c9f722e2528c86882a102da425a754cf071d523ba2d25c8c313ed438e4fc89b721c5692645b97fab25b0a24c9693aaa72f4e5c4f55a47897a3ada9bdcde326f5669ecd389f8a48b3c0c7738fc4ab7f41fc865537b9b064deca3a95bea19727cc8658a21248969164ac90f6a247448c4fc5a438f96491ad20c9f310163c4c4f85763850a5d8ad1fcf6b1f255a164619015116e27dc7e6968513e968f61e483c32ded61ee149987ab477569c1b15701b1525c047e45a39831a27aad1bc739132e4902d1ac2db13e568ce02490b0b27727b413091b8a82f505cc9d814122e168c64f589ef0d9a1cc489f91a51ed6504ad17c9eb0f82553ad16c3eb00a255b2972c127020e042c084810325c968ae0939374a17b0c9c92c928510160b2c9e999dd217965f689c91eb009265f28bcc28d1dfe45e2757d1eb1d5e4082ceed9dd129168a6521926eb44f0e741b35a2592b227ac01d89f0b44701fcaee5a2193e613ac02899df2e49687e4f584c3323d687645b980eac335dd4b0c836aaa2b27d4366899720895a76411969d157254528dfc369276a46fc4f75a1ba3a6597ca155a1993de1ce44f786cd0f62419a978c07f25e1685e03f8368aadf4ed4ab75a1587de046ad09c3d9006e5db2d08c6cd132e494ad07cfc52a66013c0ed57b993e212f4bdc503193e60f9c81850bd93ee4e6414f90bcb41b50d439593c8b41736349a1934526964d4c875969b238668267058dfb2b925a4c88f8d9cb40f0ce41448368b40b3a5c74890910ac20e228b5c9f3221245ac51090caa94b257ca525a03a2fe265cc175011a2120fa443e572fae5e4b227c6c9f1082a06342c284c329520b244f94f919f223e3480852e5a35e42c49728fc8adc727c419696e2a9c31d1ca705a0193f21cc44db90a8b3ff0f5c2a5829506d5666e84b95f7333567f6ade89f0b33b27dccce8fc8adeb5bd44f759fbb3726362adbc9f71f9245c4adb557f8e7255fab96c9f5052a5cb2cfccfc5051a4a7acfbc8170526667a89ed5d11f8a012c7f44ebd9d7a44f2aacc9f1064e0a748b5887d26fa5562cfac9ed031a1384a6091b92afb27b49ca8fc902d655f2cf9d761216567c60409522b3df4e74a3759c7831a671acf6d0cf2dd167ae4fa84bf2eef5ddc4fa52a3a12e49a2827c9972702262a807c9f502ba403ac6ac9f703ba07849ca82a131a94ede9db904f254567a64f8836325164ed4ca3530faba252c49878fc4a2f75dd48bd5575932e208caba59e78fa653cacf2c9ed031a1394c254f939ef63e4c7e5597393da13940289972aac31584ab059e3afce5b92cf0c9f32d7e406c92199df94ca4972ceecabb128d676e4fc855d27324b4acecc289218663028d4c4232351675e4f483d92ac53b5e76b8ecd071d675676d8ecf071d5e86b5397a0b3a73f1486199d1aa665a2aaded5bd06c9516e98f89ed183a3094a2d545198c2) (ReplayFast.packedGroup 6 0x121c2469556b53727c426182c92f9d63ce4fa8545315263cc86b9a9982be3f22c79c9f5052663cad4bc5452525689e0409a26b52727c414a96e2b3df67bc9354edd84a2091aaafd17f132e557ca455545ab4e0a544fa93bf115e4aeacd0d9a113ed528e1dc937d25b556e6415882927b95d961479258b49b4e74b1358cd9ae2447cc66552393da4e74cd850d593ee137c20a91f69dff59a47e2909129630a2cc6050a38aba428acfad56b0d825fd2889c55d222565ee0cb82d5292d5f560b890d0a61f27e445797fab0e327d4456961ab3cf679cc3894f2a5331b1c94c52a78c224a9aabdd57b13e53e7e77b97d0b2a34c847ff8ff1263e306cca88c06a17302ec01899d0b36327b48f58a2121b9582637a99dcb0f767841fb89f2b2d345448ed9969101267728a8c8c5100e253acb4d1db226a2532c26d467309a51f2b24c7432c913ac68e9853ab2ab20a441590cf23b64d2279dc57d29e16316403880931893cf679e8f3b241e53c2cabd95713ed4f56ab1921b27a95b1eb639556b2c307fc4f78c5732c13f961288fe4b14b22dcc5257ad93d2049cbd6591f93d60624c8f59f193d627d43668959287e476cb855051840a608274cd33513724442adbc9ef18ae6012750d7771f8960166369207300967de2ae833b29815d5619d9230b14b265cd30529780fa021494b5409a81219144f45409a81262944fb83ff09c251ecbaa987310161e9c06599f71d42193c328865304c256dc2ae93ed202a27e2750cea11d32032c3278645313a4144cf859f793de50244fb9755314a0cfc8818f7707fe1384a3d87a7019667dca0489f72eaa629419f91032ad250244fb98a507fe4cd4baa833f220625f4559897709c251ec3d3879d32aa0cfc1ce95c713e56556caa96b10d823ac2cfbc64f0ca64054130970f33ee425cb9e89f2ab6f27dc1ff84e128f6452cadb9097270301147f457558c8a27a4327822b281227dcc5283ff09c2032ca3d9755270265a42c2940913ee62941ff914b266a5a7c4f75755a12e5cf44f95381a70219144f4864f0ca619442c289f9046208ac111940913ee62941ff84bf09c21e9c3ce80cb0f4627bcbaa915130f655a419f88231fa2688cb048ea133ee11fc149914b292a45fc86b981d266a69dccd893b6b0f750244fb98a507fe4e0425f91510446032c322864f2eaa194c328858513f208ac3d3901513d227dc9d9987b024e5cf44f95609a12e3f2489e99c92c1242e43ca933522fe5bfc7cf91a0a703194c328858513f24e044f7930f2ff54b2e8bf897b2595437e4fc91d32d9962964fa98a51eee1e9c3ce87a90ca6437c9c095692faa437cab488230c8a27a4cbd8261067e50244fb87a70f3a25ec4f786c533ea52c48d057d593de265c362930123561db48d05609824e0e74ce5913ca9631e54ce450df819619144f4824d2eaa4c3ca35864f32f6098419f90df281227dc27087a70f4606544fc8415040a081c4f794b12c123fe40b597d51dfe5304420884334ed3bfe7e4909733921e5489e9675339558264fb84e12c123bfacbdd40913ee15744fc93351eee194c9c091ab13dd4c3e7bb940913ee1e9c06587a904461614115823113f2193c3298645104655a419f938113d2688c987973b2e994c3e7e889e913ee1384a60930f1fa23bfc7fc930113dd4c3e98784170552672cb9797d49dff27dc2708eff1f8a44f4025812732f562964fa98a50b0a27e4328865327025fec4f758a593ea50244fb84e10f4e1e740658195314a27e420a864f0c8a27a4130946b13de0814103833b0aba4b2ca5890d5025a0f4c89e95231fa64ed4d2695b2a1ab50244fb84e104c2157486a864513d251ac4f781952eba09843d387a92eca3f4c77f93a92b655d968e9804b216143561f990d4a7533fe4b9f54b193f20cec2ae92cb13d20934baa82612962656c9d491bb2eca0d64cf85031898642648184f8da76a4012c52d8a528123e344fb4eb18eda4682c52c9f50ca2194c9c097fb13dd437ea0487a70f52065412e90df03fe07ec0fe86450c9e194c32889ef13f262944fb89e91d6227dc1ff84e12b72528c89e58a593ea4e044cb97fb215255a43bd967ca1bf50244fb817304ba13840ca864f0c8a27a475890df13ea4bcca4a95b926c6049c89e50dfa1be1e9c3d489ef0ca227e43299381132e5fec85495690ef659f2758c1e1008a04a401a8eb124d1437e06581950b0a4e2c86f89e8a96f135c2718a02b52b27bc306952aa8135024d4a8585032a19144f4946b040a081c4f984e5296e48b4c525409b52a16143d387a9097e27d44f986510ca619149e889e904c20144a5b9a7f13de656cb3e9408b50b26dc9205a9593de6a5432289e9049a19444fc8653214e1e9c06587a9097e27d44f789972ff642a48678fd12cfa1b144829a84b52b1e9c32889f90ca6429cd4a864513d251ac3d187a9222e551432889f90ca6429c4cb9a00aa8b439c4fa89e9049a27e40ca833f219e26dc920970f33ee1b74aa2546583ba057c0e150b993ea0ce41469173217256928b9c9f5051a45caaa2d261217e55ac3a793a52a8a51943c3944933920a3476e5a9593f21e9c3d486510ca66a5425f89f521ce433cc4f89eeb52b1e9c32886530c8a193c118822b0446032c3d489e913f2429c87399692eaa27bc4fc90cf032a6a540ee86dd308d6a5685989f9219e)))) (q (q (ReplayFast.packedGroup 6 0x27dcd4589ecb5430a544f8522fa45e0a544f8522f845e08d4c4c922f2cbe27ac4fc89f1099a61d4bbb89f713de265cb69522fabd627ca898d50522626376a84946731ba51f2c3ac9eb304205c44f6589993e6528406480b101820314b3b8239046a08bc11480cb0442626411c822f2c6208bc11a82392cee0314060937d30ea48bc40489f113de6a84d2996e7052a0cecbba56e7a0fe5b9c77f5aa18e7261d405889e932ba27c411a89f72bfe5804b2f589993de6264a5080b113d21ecc4f88295019203040628239046a08bc06582210df61e9437a987513da6a844f5887b2b9a1334b1c9109274a181ca0390a12556025c98296351eea47eac4cc9e913de1ecc4f8829513da626498292ab276a0cec29d836306ca0bc41f78377219562664f889ed29fe27bc4f498991d4a181c19d83ef13da01444f882952266673ca895133a26647ec86696bf27a665a44fb4ea593da01444f889e90f660a5495585c9354221fc8848ea50676673a752d513226647ec866971913ee230cb18589980a227c414a89eb2fee4fa42668fc5210a07748fd93ab20fe0c0cce75513a0fe5b9c8d78fc5210a0c149d55aa1867648ccd5090ceadcf5bbc4f65a5393e20a5492d97b934a548be9be89f1052a58c419d83ef1dfe428c29d836b1fa227dc1bb90cf1186678491796e713dd48be9e984bd129968be4f8829524b6560c83f9a2f02b66084778844cadcf48cc29d97750e724cd4b739582ae2b230c4f89719203646bc858907f1f923ad492c5875acee27c414a823504421bd44f689eb316613349d2907f06765dd2a50c239045e52844fc85452c6152864f994a1016227a2cb3c9f107b200ec9c854a193de4f34b3b89f129420f1c05f829513da1ecccb38235019608844f584cd31a24e94c1193b52a3952864f882950f66659c06594a12b5a1bd4b1c89eb0c0e1334c3a9822b5534f04cbe528d8a8a0cec94654a1acee27c414a94a113da1ecc39c9967047208d406582213552032c4f894ff052a230ccee97150df61be44f59a6b219e1334c6892db274a61d4859964730456aa64fb93cd2c9227ac2669aa8ac8f4ed4b2354ff897a139425a528d8ac214eaa50d3d30f66659cb3b82350452032c4f8829530ea608c9da860729420cb4946927d29fe48bca8983c7251606ac9e689eaaa2715148bf832d0f661ce4b2496d3126a544c4fb522facee27c414a87b3019642cccd288072dbd53fe9468235045266c476f80cb32ce1ecc9e9967713e20a54a50832d30ea608c30393b504424f344f593e905e2522c8bf85452c925b7cb698fd313ee5a0ca7f527d9de63bb4cd8528d93e20a549e989ed046a08a4110928d274a3bdc4ac927ca51b27c49e980cb32ce1eccb3b8295294261d4c1193b5046a0884946829527a615148ef8959245e0bc4a45528d8196659c3d993d313e20a54a5098753046181c19693d323c608844f687b30e7208d411780cb279a5924b6f96d313d624d49468fd313ee62649d7974d1d49528692d94992941608ed3898229def3bdc77899b0b0eb27c41ec9874b54b4c14382922ea94327c48fd930523ea4aa2cb3d967279a27aacb3c9ef13da659cb3b94a111861ce4b879aa527a608d411480cb13e20a54b5c8ea1052a1ce4a4c83c721ea5d0433b98c1067e5732750d25b064e3a849d59775325a0c1cc7156b9819608bc11a868d0d166a94cb387b32cee528446187392e1e5ae44f88295354e4f4cc1097771ff257c44999648b54f5a0c4f882950e725c3c3d980cb2c921bec37c90f5219e4df4cd393a129163b0477f58e3a72a42c2750c34f2e215ae64f699672cee528446187392e1e6a949e9822f13e25f3cb5c8ea113e208a411a89ed09d646ec3d9873901965a0cc718ecb1d8242ccade58e39f8a4e849be90f52c913a860ae92eaad735ae4aff9710a943659cd5293d313e25f3c4f787392b5a6266b3b829513ee4f4c11c8235045e032c11086f5126a6264a7f970f11ce033c06694a11d41626649a970f1316490419f90a2b55727b40f09a32b2cf659c14683393181659e11789ed275e659c99a823504526aac27591bb136e26e4d5293d32cee08d40658221055645249e68ea5086a27bc3d99899355227c2d55c9b713ed6aa6c6894fe9d4b54d491790b31d4a3f147658ec52b51659ecb39682a75f057497593aeb54b0324d5251ed852a47b2cb3c28d32cd6a96d529677047208d40658221355227dc4f89aab0f4a6a744f786fb0df2433c4618fe70d221a3c06590f51122638c4b3894f354e58e2d55c0cb13de1eccc4c50f58df61be486790f525b619b4a039638b55327c4266829531a24f34a7f89ef0f666262a7fc4cd0df61e9437c89ed219e4e94a899aa72029544e4f684eb0df61be4867829534d6544cd539638aa275b4443c887b22124df415595132efa53fc766948ab54f61044f75aa5a79a27aab8ac6f5118658244a884bd2d7e12d2ab3c6072acd59de4f889ef046a08e405889e9045e59dc11089ed111a032cacc80c1018a27cc9828eff35163f44bfb89f70b92415c2a298952c61511e91d956b288e5c549175aa3a26a5c82d50cfd11dfd3d6e4f4888d0f665664c4c99231eb61be4bd05695ad2a27bab3bc9f9102e27b4d4589f72cee27bac0dc15b30356a7e2a291df052a24842265a9d93da3c4c37a89eaaaaf20247fb55f7abee) (q (ReplayFast.packedGroup 6 0x5d961939764aa0f4f4cd12928aa4e7255c3dc88911322491ac50d8a113dd4ebe4c6952cb1431cacc505447aa965afc81059a5928a5afc81054a7a4922a6c92a593f9a5264fa9d2c87d156221eaa9ac6cd0e316286c5080b113d1462e4f8828f217957ae44d95672c455dae83f976ab14352844fa98a5018203149cc89f722da4f6411a82292c3e6a44b5398a122122ac4af590591fa61ffcac0965f1dce5b6ccab88db129d628606587b313da587ca5089f5314a0304062939913ee45b406493d9047208d411482212d4e588c43e86fb2cfe4d249be8889112265748e493d312a63eec3e696bf203627ccaf59759140a42c41f283f731416a4637c989e9e131becb11576b851e62ca91fc9bb0fae25a491f57c593ea269cbe2976b232d6296c5289f8adb75afcb6d593fb27e35daa50d4a11e1227e420884132cbd3c260608f092942208c06293db2cd227dcd48918a9e133c2439589eeb5231d2c3a487a52942031490f96a713e60fbcaf5522b93e60b1cadf56ffa66a5bfa784c0c929420314060921f27b659a44fb8f090dea27cc1f795eb1012201c9ec90e3297227ba784cf09245557ae060823504524554b5f901b2bd548ae06294a1018259a44fc93db13ee487c9ec8235045208844db922b2da65594b88917f105620a482c89f307de27b40289a9113e601441f789eb10165a9c4f894d1099a0a54c70956b2a6a4e94ce78fc8b5234554b5f95eba0423b9cb2f8ea71e06490a784d4a11e1227e420884132cbd3c2678489f72942100c202965e9d4f3c1c7538fc49e1302c44f789e913da1ecca5093d9046a08a4065822113e20a547848fd1081a104c77391172bd66a4440496a7219e181ca535a91b5224f344f45a91afee4c140899a9120426694b5f93b5128a426c37d867b2dc13c2611089f113d227b4a508235021e0454b2f8f091e060e449e69aa0abd74f34d50c9eb099a6a844f55875a16656f2a50c0c113e25284c3a8221019608bc11a82392942202c4f895eb016203244f79447275e49cc2a289f90e72541c88f8d831c7a27dc6b889e91b462dfc5ca8d21304205c44f65821a0c24c7c990932318ae3194996873922fe27dc8778df50f66608494e89eb180e55ac219843d28f246848688de513da3074a2884e1262e4cc49e78e1322621da4c0998bcb0eb430c4f958bdab6e62f2a83c54513f2208c4dc93c6a4e749cc1178235047252844f893af13ee0304114950713ee61d480c82c913e540664fc89f7052a202cd0e929f13da406427589f2a03327b480c89f323e6430ac3ad875218627caa83c33b313149ce065822f0472528440589f1016203244f789e90f66299c26689eb27a61bd44a3894924e655aca83924d1f5a3e5c3d9910d0e7225e480a86070ead3e5e4fc873911a240549e790cf22763eec7cb8889112248d2939c0cb047252847538d212bd62e5406080b113d22dfc0648da313de08841178235101627c4a238d71275e13345338e1327a627ac37a89492d7e49cc4fb9233019608e4a508ea71a4257ac5ca80c1016227a45bf80c91b4627bc110822f046a202c4f894471ae24ebc2668a671c264f4c4f586f512925afc93982e513ee0a54d0e927b090203047538235045e08a4c9e80c123ce430c4f9593da53a3f14782836b1d5e42ca919c9f92466421497589eca46b439491a527393ee43bc2a2843b086227e471e8c571bca1ce49399061263e4c849918c0728f2319c9969451266231844f58df513ee208c6c1911f21a227b460e8173262e585c8989079300a64f2939d3c7266a49cc93a91e71f15511e4f487b3111a578cc89861310f6566440d8815260a48cc8bf872b288d4ebe4f780c113e252844058239046a08bc11489f30592430c8868fd1052a1ce41f788c313da01449d796bf33c240848f9902708d63fe44db970f256a3b2c37d86f5219e27ac917971c9d9767749e988df253d4ebe39c8fd1129e5bcc4a293d313d61bec0ae93af219e478c4c5522f899a478ad48c545352157aeaf589ef01965fb2af5d5eb13e252844f9922f1186202c06582c7046a08bc11089eb099a3b2cbfb8fa1304200e417382e313d25d8485989ef2bc60574266873923c627b49d7970f24820cec1b54ecb93e227ac26695eb294227cc91788c31016032c16396d1058a08d411090c322de3b2c7628ec113d2578c14a89ef0e7227b49d29601334a56a499a970ea45f528440595eb13e227cc1638235045e08a411089f7016227a491786f52b5a27ba917c9eb30ea13348618ecb1d8a27bcad689ed245e1be437d93a52d925b82d50d3a52c034e74859803927d157ae117823913f20cec2a29232afa70114be9510da21a27e2917c9ed03c24fa4755912cb133151485154a1a94215144fc89ef313203040628235045e27cc917823513e652842a289f913de1ce406593cf2bd65804b2f522fb0ea57ac7e2589993ee230cd485677aa7e6332c81d0793205528606080c513e65284af58fc4a943528406480cb045208bc11a9677016262644fc922f35423ef44f989f913de1ce49e79a2f13f2230cab25a2fac0227da7decfd113e21bd44f989e910560cfc86796a70b923fdc1f7954b339e63847de937d13de1bd44f99a2f2e2a5b9a7decfd110565a9c4f490cf0b921bd47fb882310521edc954887d2cce27bc39c93cf1f7a22949af903eadcf) (ReplayFast.packedGroup 6 0x3fe4a448ee713e20454b2f8f0333c15d0ec0791272d4d592e9df9956b177315c9865879819261e2be2c9e90f6627d4065888d2b32184cce693fb30c24c149df93072f8a569c9e998bab0f347bc4fc951130f21094211965eb0f3032c05889e91a4227c4aa1931f26424c8c6d1933523de38fc4fc94a113ea456ca88922f1bc608e411a822f0442384cc3c88071012592cb2296ed18ce4cb4ba182350452118c4f989ed00a23eb2ba1cdf32e860cec4f78c57231a1ecca28917f13da64649989a4cb0f3384c0658d2113e2550c98f93212646368c99a8e3f13f252844fa915b27b248bc6f18239046a08bc1108ff50676603c4f6945b323246346338c6322fe4cb48fe89ef26621cac3d99a4d1be6107c20e965eae873d6c4f75a4d93de481c88f89eb1ae24cd46c1990318da1dcc8d08095022a55acd26838ea05b648cd4896a69fbf3f7cbae50e192b243828f7c9b723dd3f067e08695205947be4f69511046a08a48f7845b08c6408402889f2a3df52844fa951123de5d0ca4498792a2247bcba182290196032443c9147105241644f9963322a961e6a8891ef2e8627b4a5089f51016201c4049a8b30f23d1ccf689eeb1df256487e50e990e6201c40490e8ae87032ca5089f5016227a4ba18829105641644b48743019227bcc4f995d2d4e63ba76bd0b31f923b5cade5743a7b255fc4f751efa3de54449ec9743045208d4a8891ef27b226dc95a84632db55d0e4db89169d3342cc147990ea3ab27b4d55973313d6202c2589a1ca3df54448f78235045227cc7fc89ed27b2655c0288facac2f569c98351ef9ff208d411496daaa2354444f64ec5911221fabf0d7e12e99444e88989f8b207315cc7a9902aa2352844fa8239045e544445688b732be27daa88c9f3019254444f7823901961cac43e89f1294227d41178ec51e266a744f596fb2a824f3c3d886cd23de58c484780b10cb227a2762c0c91b4652846f1922f1b06447c06595111fea35c44f989f1241634d46909543263e4c849918c5718ca4cb47628c6d18f227bc9038c8f26624cdc88c933d268a08e439589f5045e384cc0796ed18c2585c83c953f1a82355cc1d8d8b1b3a5a4c8ea94a113ea603c70980cb10f20cfc7fa8d7113de550c6d18997228e20a482c89452d7e438a8eac9f91c7e44442ae941cb2bf27e42ae9110a1c74c7c9908c5718ca31b463c89ef240e323cb768c612c2e41e44f59323265a4cc4917911f1b0652846f189f504726464adb90e313ee37cc8ad94faa1c708a411a9aab245e46ecba690b32b8d3b1691789ef0472032c43c833f0e5627c4a5089f5046a08bc11492293142680c456914710523e2c82c95411e2625144a396bf27a64924d5590b331ee56a4762808d1f925564861831325f347cc9cd55118192202c9178d352a864c7c990932318ae319499689f313e2482c6908da31b06528411c822f2a221be437a945b127e6a74c8c94511c2663d49989079266e54fc6a08d5725f22024403911f13de27d487199ed1c7e4444c50855d2b6e657c8ea52f9b51627daa88c9ef0192201c40495111016550c98f93212646315c632932d1a42368c9178d832942378c4fa8239045e02c4d4589e913ee37cc3d9995d22b622b4c4f945b21c63f1ccf6945118c2181c71f963131424cc484790052c2e1b343b292f920f26464b82893b2a7e56dc70998ccaa8327d44f7899713d62564a1f87b12a8162864fc909514da4442c9ed93d13ed402e99a8ff90426402a9d5c2a327553e2e99a8561248149260b481dd336164feab59396b39708a411a91bb245e64ecb7290b30222672c81091e72cbd412e3db89ef2a221b34303923ab1df1f349f9887ca1d343a491e5019b44a4f4c80c89f0a24b01240f081daa68700e40f0926aad475a8c4fc54fb9a6a5b046a0933329f64464c1d8d8b26864d149a58d9d2d2657246fd8e0b2386449483898ef2096381c6fc8de92ca63664c9f8d86a60f4c1cac8924927a64e5ab92c9f3054a5c927d6cfad13d948be4f9922f1f1608bc11c98a11d325d0c06080c52b7608d411489f12bfe48cc7e2522f845e08e4c5095bb294227d445b89f90aba4442bb0c7b72ec156eea5089f513ee22b4add5633ac6669faaddd5bb245e08bc11c98a11d3208d41148f7f2b7627cc81389f107de67827bfd2b51ff25b6aaddc0b113d23e2c117823931423a6491789f7294227d411a8229255e4adc9b58ff90ffe27b44f9805134fe56ec3d099a52d4e587c4f755bb9d9627ba917cf8b019202c44f489f7245e52844fa82350452032cadd89f713de225444c8f7f13e627b448c961f35225a9c9d2889127e650d48af87cd25825d84b3a969d13d556ee06480b113d23e2ca5089f5019656ec4f7569d9ff20794cd855bbac3e6a44b1196a71e8a4e94add8ecaa45f3e2ca5089f5245e5a744fb957513dd5a76917822f0472628474c8f8b294227d4411969d2e460ceca4357618dea6062917c22f047262844fc856122216a563d99a949d97587c82c995c9f171cac4f74f898fa618947c4593d8db649ee4fb891f115a4ad2919c9ed246b01447cbc9ed02e23eb62759020a0335fe4a8358bd93de1ce48d052a5850e4a92bfed3d909465ff2898cee72041491692296daac971f4cb2550d1ad7e3aba94ec4f123a169d64f589590b9269d2803d2b52d7e401ac10d3592081))) (q (ReplayFast.packedGroup 6 0x325ccb098d8a75f3bf48e993af16fe41acb76991930094ebe7468efd13d658744f8936713e558a64069628adeb3094c9859cbb2c241e2a53d4a713e960164f78c5731ea07fcc0251479c06456c21489f4aa233facad2590186763b5aa3bc809233169d63ea9434a2e73f4485f930124c23f144f5956b22e569964cb856713ee22bc7c54f1793ee3f2485982a106d63c5c8a4548d9d5e52348f553d7928e67749eb4e999d463a7474c508d853a27ca9ead28f24024f52cdec9eb337a061c0c5908cb0bb61744f4510793d245f48835703ae0627d2bf0c9f511624702aadd4ef0e86090aab1d28f2ac6556ad23da4713e14ae64fb92b515764ae2ac3c9f709d6561abfdc9f90aba100487c5773907a5dcaa9bc891274953164f98ff505565312cf1cc79191d69a64fc855d06764b4ac6ad3a510fe2094b5359db93f20cecced544d90165f3a881c9f90676440aaa0d4a113ea22dcaa08235245e27dc4f6944d20a6442419d97890aba030406292e9045e08a4c6a912d021a69a4cf19536aa8327ac37a9540a89b52844fa88b7046a52844fa922f20a644244fb89ed289a02c406589ef132e5fecd1b97e1067e20a44159a652982698c4f487b30e8627ac36693f534ea1ddca3b544d89d627ca974c9f7294227d49ec80c501824e644fc89ed2d221d0c974944d0df61be4cd7899713dd4ba6a5089f5018a0304b4c939927b248bc114823520a627b4b48980f13d644248dd993b25d20cfcbfd89eea5d342ccb7292e9021a455a906d1bb279a27aad31d93b2af9455e22c845d20413e6e1f083972f6969363e687aaa3df56a4b7f8366afdf0cfc19d97eea01b45b47895053a0a640348f794a113ea27b4d2689ef136e22bc7cd957ea0a752844fa91ef352227ba7cdc9f307de409c7cd882b13e25e9482c96a733c2251280fc3d913e16136b9c984c9dd30cdc7745709901266ba806d00d016227a2806d00d2e12693284ac16321b95c264f690272f4a27c27cbc88d3207184c335500d93f20cec4f8900d1ae248bc88f99032d7e52844fa91ef115a384c7cb8df31c7e27e48ad8c1d1ffe4c8c4f69a4d204e360c6f182392e124254c8196bf294227d48f788ad1f2e27e44f69a4d204e48bc11a8229044243844f58113021e03f408a839107124e742ac85612c4e43747728eed203e42cc829803922ae49a427b832d34c55c265ca80b1019241845bf8da328b643846338d2113d63024c8c932d28be318c8fe933118ae63d483c953f2e1256dc98680950ac22ea407d8388b0ab27aca2e9855241a4e5401c962724d655acc80500da94227d406580c9201a56eac81d095349a409c11a8229018244c284ac239212a3e5c71f94a113ea032cc8180c92a21640e4f79207223e31b46f98d71183a3ffc62b8c6518f2323c991932b294227d48f788ad1c26456cd269027245e360c6f18239016203245bf8da320d6516c4f88d212b3e4cc487099193205544680695ba9f2f27e411c822f32be107c20e965ea3df47bc4fb89ed046a08a44f980c1351601447cb922ca3df0324117823913ee47bccaf94a113ea22dca8880cb045e08e44fb91ef32be52844fa88b713da69342ae833b228e5a444fb5147a28e21e4d0e8f9b13d64164a2699caaa2354444159a4d1f36416419f80cb016227a4a5089f524e622dc4f687432d2221f4d0e992f128e513444489eb12a65bd47dd99cb0f9a28144c6974caa235fec4f751ef93ee47bc9ec89f713da693481382350452032c06480c12d22451c43c8f9b20b2513489851ef93f2107c20e965eb49b69344f691ef13ee02c44f4951127b252844fa80cb0e86032406280c12d325a448a39a1d10fa21e44f58889067e20a482c944d128e5bd4ce587cd0faa4ebcba656f5b2ba27bab48c80b351559de3d996df29c3181ca705a4da3de27dca8889f9083e1074b2f4f8793de1ce47c35879936e46aad40c45b350155be046956ea6134f04d19513193da27cc1f78051248644c475351efaa224f649178d832942378c4fa82350452032c8f789f9261227b4a889879294227d4d26891d328a08a411a94a1245e54448f789f930f26934b3b89f5123a4f6453c92b5256e3fe4b6d567793ea24749ec9677046a08a4b6d5677a56e116c230841523d6438419d89eb273a4b7a984cb950162032406280c113d22dfc8b6939913e24c24773965f1e06567c4f78ff91b464f644fa96772b761be4b48567793ea4f648708d211c2638fc6c18de318ae30244f59061263e4c849918df322b627b460e945b18ce4cb4cab9919123e2474a2f8c63236663d48fe930d2ced4c266909061263e4c849918df31c2627b460e945b2db6319c8709957265a27ac6049919123e2474a2f8c6323664c248fe96f5266241e4a9f89eb28be30246908da31c7e456c4f79a912b7662ecc665677a0f24cc4b3b559fab3e6782addcff5111a202482b887eb28b4f647fc84632569693611491ef13f26934ca295bb0f9e52844fa8fbf1f8254449ec823501620314060811313d245b43d789ed21ba5b6c87089eb03ca4b043c689eeb28b47bc4fc9a4d045208d4c3c96db2a224f6495b841f083a597aaddc0b1294227d4064951123de61e4d2695bb13f2247c06589e922fa03140609399328a52249f986dd10fe21f4b538f732a921ecc4f755bb846a08a4b6d5a4da94227d4c3c951108c6) (q (ReplayFast.packedGroup 6 0x414c0659769294227d49fc8959047208bcaad96ed1efe27dcb69833b31ea1cac3628d21115a384caa19053317267b4ac78d711e823d1443792351b465afc87157699c7e633cadb8da32e922194acc516ba57645acc0990792a7e35046ab9837267a5da4a5089f527f225647bf89f7115a088411a89ed27a64d0c114996b22d648bc11c8c1d1ffe550ca2d8c673232318c8fe981320f23484991932d2662615c709915b1be6378c6c1905310de20c46d18d712b6e53eabb4d58f1c7e5da4922516b847208bc91794a113ea556cb76905322126284b9287392462699419f98f69eab482ca5089f51efe27dc4568239045e48bcaad96ed183a3ffc991954328b6319c99689ed1b0608d411082291a6a3d549fc8f7f13ee52844fa88ad047208bcaad96ed2fde1ecc11a822120a608a47eb8f530c1a45ac4f6973b32d545ae83f916b30ee27b40248e9d1fae032cd55939500725afc934894f01a61a8443190a0b0ef5cec4f5516b9fae41fc9fc8f7f13ee52844fa88ad13da414c7e4829d22d6202cacf894e9eab4efc69094a724a655ac36686cb0d8a589c4f5991932d63f2c0f08c6330ae1fc48fe8d7126624cdc88c933d1a4230747ff954328b6319cc8c8c6323fa27ac9fc8f7f13ee52844fa8e13047208bc917955b2dda27b48299109046a08a4b699131302641e4a9f98f533ba1beccf68e3f248b56dcba458f5aa86516cc8c9813183a3ffc6338c6323fa4fe4a5089f51efe27dc4568e13047208bc917955b2dda4c8c9968d8320a603244368da32b1e633ab9dc6cd20bd4fe611c822f294227d4aad96ed2fde1ecc4f68f7f13ee08d427289f105926a7478988ad096a553c4f5973527f2172c366943f2c86183482f56eda2fe265cb1857ef816227a2c67d0791c7e27d44fb8d3522b637cc6f189f11a42482c99893372a7e35046ab9837319e56dcc5b555b93da556c6048ff126424c8cbf78b9520c25bb4633932d2e7627e406280c122da384c11c89f1245e03246d1920b1a4238fca508f7f1bc6360cc8c8c6323fa4cc4c7a973b13f20314060916d13e2032405893d929423dfc4fb9053046a088411480cb248a3d5443698769eab27a4446887b13de201c404964513d222344fa95993522269c7aa9225260a3da4b538f79277e61547e558f59ae2447cc7a90792a7e4ccc88c933d268a5074b498d9d1b1660ec6ab8d351a8165ae4f5927d32d55fbe05897eeb0ab1fc498357efafde384c11c955b13e2482c6908c091fe24c84991973b1c7e3dfca508de3245e360c5bf906b2dda319c996911f1a6a646463191fd26624cdcc2a94a11efe4f644f889f704425f144f758559ae2446499e98f520f254fc6a08d573076362c6ce9347283a5a4c0648da2ab1b27d46c98d9528ba615cac68fd530a95f164fa80cb134e5f147ad57efae7627e421184252cbd44c69249724a48b5afc06280c1248a44c2aadd73b13f2556c21184252cbd556e11c94a113ea3dfc4fb89590dea449c9ec8235045e08841149609129a5a9cb5f8fcf22625b6c7818ee7309d5c962b09724a9e313c4a785725867663da9bdd24913d95d266c18d711a4234a4ba4983b1b1662dc9bd5343a68627aab9dcf7f13ee5cecb5f93d920a65c944f88f7f13ee26dca5089f5044208d411c82292ab648bcc5c97ef2e765afc9ec90532212147c28889ed09ca63bc4f594891ff266c4a9181e103ba0e4c14e9900a91327ac4f693d913ee4424a4492af204e248474c975107265d3c9ca95232c4e3b9c93e8ea72b7d5c96ab2882b10da20a491a84e513d948d682c8944ae770304b9d92351e06597ab9dd3d91efe27dc11a8221045208e4b9d9725084a556cd425725ae763b9c4f8922f246a0a747bf94a113ea08d4829822927b227dc88489ed33623abcb69958f3172147c288886d320268740ee89eaae775284b9d89f4a46b08d411491309eff3dfc27589ec9eff27b47bf8239045e48bc91a9093294227d48299109046a08a4b929235245e02c44f48235045e414c114823921260aac884920d279a27acd558339324d5c96b92805110163c1416c9a1d33765304d3189ea9eff52844fa855d266a69ec4f750939d2e3a444fc841d212548d6114823513da48d4b2f55498ffe5e9a7b9c8af2afd3f0626686f513d55d66127857509a25d62c66d923111a5e82a83c33b1f8a474cd115333a66634d46a059b5a89666d2bbfc55d2efd3c6662b9450a4db01442729242a75f27cc9d7926d13d60cec1038f1933b227c278cd1d3304e27c2c69cfc52122634ad02c3ef012a0a8cd025317a0d64c5a9d1c1731f593d563d98613134e3d52783c0e71fd14ebe7478e9723a5636604083af07a60da2c02c12701160492abbc9ed02e655da936d26d2f0e6014c8c906b16fe27c44f589ed03164d9c4f94ea39d463a74a6f58bbb13a4e52936d26d3176636421191d2b1b327bc8358b810f6641845ca863716fe63649d7851d0a524f644f594ef23a63f4c7838f03082227d44f693a32fb64164ab392df044a4e7478c894f13e20f64a8358bbaf0e6582936d6ed3232601278cd6bf203642c2c6cd8d913de202c28e852913d653bc4f69787300a474ccb099191e0641848358b9517021ecc31b89f1007627cc9d180512c725f6cab383ef21963c641c4974f20fe4e5408b821b24fa49b2c6ccb7f20d65bb4c8c9804b2c3) (ReplayFast.packedGroup 6 0x4cc4a2d9450b2a32e54a5f94e8a7570ce49d5587993f24f64b4c921f13ee61e44fa53cda79a65448308b9518121bd48358b812b5a27baca8d951192e5f6c83453cd98ae4c9c4fc906120d62e045ca8c09183a3ffc632932d20d24f3464b57dba6464cb462b8c64b3175a9c4a85a39b32a68e27c5cf8b0ace662ab0ad3352c29675604599d5023567064fb89f32b0e6702979c17125e562e694b8fc8a44b406cb5f89ed24de290cb6d560ba0fe0bbcb95526da4da27cabc2d3b52f09563e80e90b0a53b09ac1fb929cb3f3430c4f856bbaad65c829dbc051322155ce1ec90ab06c6569c14a961aa42b255490a509da13a427c44157918f9a68327bbc64513d20cec4f989ed00a23ddc1f788c30e8626dc065864f2b666474c4e8fd10dba5e44ab9956b276e230cb5d89eea76f4edc4fa85452b623f244f796b113d65c7ccfc8091286d67e64f589f50a8a699c0c5966933f13dde4f68f7713e601447a48f4b07de230c06589f12b3e409c32795692d4e563cb05917f2b4e27bc912833b30520de4a1b4f779e923d2cb5389f11eee230c7a589f307de26dc065864513d2193cab4958f313a6474c5c917f2de627ac01d89452fb6253c9e9805132da699c4f7907f06760f64ad093e725264e7495158b993ea62e49db596db2da564c4f75455b4ce425a7bbcf770c8a27a2ad8c3992b6155ce32780cb2ae60114b2e94551fd13dde4f68f770c9e032c4f9804b03463a3c74683ef245a6274abd9115020250da7bbc6510ca627bc3a189b71eee5c747bb916d0c9e194432990a713de666419d85850e8626dc06599712b6655a47e9958f209e3f148bf89f52bb63ac4a98949113da27d419d82612dde3a8c14990972e7a27ca751cea32b4a0e5ca42571dae3a27ac4f6818d22da194c328864f0e8626dc0659175097e62ec329865122ea429c3a186dd0df245cac5dd5b32ad23f4c8278fc533d605744f9829324c60fbcc5d571d93ea413cd489568a90b27d41b8855906fa59740959097290a5caa7bbce931d2a541a9dbc6530c8a194432789ef0e8655d482789972ad21b74c4f86c50f321e7cb838f7b276e1dfa8e8c4e323a166664f7899933323ddcb8e5999b33227ba912c6513333194cccc4e9dad7e4972c8ec051323961de4fa967d0d8a241492958c592826312b9dc7bf258168a64f684eb02e655dc13380513451537e19d94dea48b360ca3a50e3a42e00ec92557e193ea269cbf0585fb0be27e2d26c72b0f5a6932bb4c9f9202a42eac35c9ef0c2261aa9e5c72b0fa64f2aabcd45f13d957beaf789f69d673accabc5a658196191411d52fd8b0a105429d58a7a9ee629ab31c3cf2cc5629ec4298a6b54b0fdc27391d0aaef27b402884eb2aed551e7e2803333a53b1644a8ec4af3326fcbcc4fe192323f828b5c9972d99615e9ca9749810e0e3280ec3b1075a5bdac67c2d10b0612d2cbad3f926c1669e164819f29fd5ffe25384ab095e08ac1118a4b046208e44f982c90b0a1d0c4fb97ff2da626dc461917f2e22669c415882920b265d44fb85852da6265c4f7597593ea0a54b95929f2ad65c8486795691f9a65d414a89f3059227bcbf689ed07de0144ce7957ab2eb27accf589ef2d7a65d4ad698cf13d165d64f983ef01224a5ccba901cb19f00ec84455b780a243c2accc9e90c8a5662cccc817333141e64fc9117157a5f8a8bad17f0a8a680485389f8a97b1624a5e54ada95a45d2c09d2f122d964661f580c906860f02846d0b31f9242341c94fb39ea23d347a78fb311fa3eacaca892eaccf27b4028962ea33f27bc3e0919ea64b14a428795bca7774f64a77852b27755126a249324ad3f27e4408969eaa8768a481058879a6a27cc9999337310e54facdbcdfb336d67467e2922d005e6742817c9f307ce40bac7ad9dd13ed54ae19f83992f695fbe4f982a305b2490a7aad451327149264f68189249161764f4864530b965063d887b3328227aaaadd3350a3648f2b25d64b13ed3dfe8c68a7b218957060c695c0b22b096cc8a51b7936e1cc446194b9236d4fe64f789f127f23dfc4fb94a113ea6a4411c822f245e556cb7696d31eaa3f5445697ef0f6627b48299109046a08a4065952b13d644c4c7a954333da563c7a08f450b8a2184b3380b12551550e60e8fff2646550ca2d8c67265a08e4829922f294227d47bf89f72ab65fbc11796ed27f26a44a95991918c647f4114823522125b4c7aa8fd513da27ac898981320f24cbcadb96c12666447c9058e130f66360c0658d351a82355cc1b933d183a3ffcaa1945b18ce646463191fd302641e4b608e3f26464cb46c198cf2e92368c4468613017e6182a95c8ad301e201c404904b2d4d3d56a5089f52fde3d5430687b32a553d56a5089f51efe27dc9df93f91eaa348460e8fff2646550ca2d8c67265a2564c8c8c6323fa4cc4110823513da4f4c9a1922f045265acc2b920b115a384c11c822f2ab65bb4bf78d831a6a4cdc8b58229044208d44f694a113ea3d544ac996b27a64d0c7bf89f7115a556c8299109045e48bc11c956b0d96551c7e58fdb1f926a94b76939b25fa1ce4d3297252ade48c2d52c221046a27b49fc94a113ea25649e99343245e08a4cb598571b06482c6908c1d1ffe4c8caa1945b18ce4cb4c8c8c6323fa4cc469a9337302641e4a9f8d411aae60dc99e82391efe55acac49aa51c26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xffccd058939b06361ab3ac36b2b4a0d944f493b529321ecc9555a6793d612fcd3357ed93ee10048a55a83aa1251f2b4ec80b22120ef443c55fb89d627b2b23c80b26fa0edc43d4fe783c2012493459418a9e14fc969597da9a23164a28515fa7f24452b58d4a12229412e694904ab2071eccc815a95b52a27baa7fc40929fd5c867e390592e414366130973c9dbb15d476e515da2fe265cd3454898b0e5222a54c19f2951488e12c95f29d570f64aaf581b906a4122938c9f724ee29e493857ff82e25e0619e97809ddf3bbc7769264ad6b4df41e38880aecb5d944f8554d89d645cab75c9692dd5513e058944ea2d745fc8b54ffb9ff627cac1bd4d3306d429e83b98f8b24f60eca69cd351a796a1685c8fc4aa634fe4a98991d13d9651e4f884bd2f72495c9be9946aa6354c427289ecaa6354c42c289f9350a1ce44f75a85aa6216144fc9a8513e2534c40b833f1052230c14a99272ade0e74b7f95a513de59dc4f4592793e254c4525992727f215fc2bb822b046216144fc90a729a6205c19f88231056553425e82c90c9e5ad4a98858513f227c42b397fead6b5ad47e8981b2d4e41fcaac92571f923aac91156b5ad7a024cd5495a8aa9b27c414a84bd05924f64206921f2a9a024cb5a915d13d227bc9da807d0f6627b4d5495a90aaa5bfc1b5937d21b269bcb5891fb22be65f40f3907ea9a76a14a98858528b567ae7e2921f33d5429e85389eead6327c425e9796a14f3f34a98858513f208ac5259a850e72429c89189ed09ca013c8108ff9136e1f4c87395db0c3e1d443c550a7b50a54c42c289f91d1e3f3474696b30456292c9fc882b219e429c4f684e5009e40847fc96b113d6551c4f85531a7f254c452781fd03f66a144f794ef03fe5af4c4d922d29a65acc4fc822d13da1394027968b118646bc81091393282668c7f390af2166082c10495a9067e448ca1d89932c8e57ec4f856478c9e27a4d3796470d1e1a44b4e89eb0dea5094d41564793d269bcd3896472959626e0269038aa634fe4a98864f323a27b2a98d3f92a6264744f65531aa624d8c4f48fcf27f20cf48ae93b500fa27c425e89ef0f660b2414a98230d161a34c939a8513da13940cf825d313665f49ca97ed13d5626e7ed95591f96626cb535531ad664fe4a989675245a3f14c4997ed13dd624e4f589ed09ca0974027968b3126091ab4ed3f913e2551c4f65675881a27b4cd389f0a3eb27c419391f4a2bf27c4a8091fab12706bc89c579793e20c9c14891fab24f5acc2c49927081a5e5c4f85927b24e624c4f64f05809a0492c49c2db09ca624ac93c4bd13e148360a1929aa9a7069ca695a8593ee159c95189ecab7f161420484b49d4f1fbca5d5aa390126a8cb535299a77e3f2c38d9298aea31e14b079266af8755ac36689f50a8a5f0a9c0c1292701602e483980aa43b5afc8d7921cb0732564d084fed9fda4a1a835d06b3072307498b54898192098411d57c58f2a4012aa1d54313d950764f792072f05615680e9394a3375e6c96689f527b2466ac3ecf8f1ef63f2c9df987cb5536aa44f64f79a1660d9a7b4d653319145ce4f6805104c246bac64d42d31925392d54c39d07326aa2882d1e5220a4902c5dd8f9204641cabb5c9f107b25daaa42d6bf09ca2532779da1f1de6565a751c9f3245a6a2aa48c9f305565e92986d39507420e94b7b51b193da0984b3359098aba0aacc84553baa761edc8d8503780a240da7aac9ef0c26269cc34551d866e54749f38ed31f915e8e1b7837d2189554ebdf972b2aa54a8e95189f69d933b24bd15061a0c260e460e9076aaf341d4c7f9579180d4c9e9938f54a8f341bc8bc932d29a251e285ed0bd13e144c689889ecb337666c4fb54e9a79a53a2c1dcd59307548166ac9204b06f3564c1b53339aae4812b60d6c126653cf6b608d42aa7f54fc999504baa7e350a7ffcfff18cd4c8e7ff9322a6434c846325179a642319a837d32126455416a82906ea0e754148395075aa0a318a835d06b20e94c7e835931ea0c3418483a58478e76611a8bbd17713e13b2e3958eca9e033c048bc560b85d2582aa24ce8d289164662c39918b3b33a54cec596bb2d627b27a0cf41209553fe16494fea1d343a44fc4f379e6e3cf277fd0c31dfd416e82d930cb2df65bc4f75879a2da61e2b0ac5612c2952f616d94bc9d63205cc4a55c1ab8227b2adbd5b713d954ae411952aacc70b1cb31556f904655bad1bda3713f1557e4cc955eb25764ac4f854b1858a52c2c4cc33b313168aed1589e8b1df22dcc7750518826414285cc2cb2171688e19e9a22b49369244fc545ba8b627e2979c18725e54a5694a89e8aedf5dbc4fc5137818a0b540d39136a95b52b44f44f7f9efe27e2bacc3d72eb13a6614e8e98b487256c4489a42abb7187c3a09382b2ff65fc4f8531b901e4c6ab77c1992ddd413e44d9607110965c669097dab2c7160ccb15999915e6802b8ecd212fb5564e4f9902f858e40ba7aad32d1ea951e6c9c90249eab3d54812575f85a65d7a9e6d061263d5f6ebed93cd1fe24c8499189ef18ae3194996933128a251e48308b95331e5e1a951c1732de15346636920733c53d1e3958f470dde1b04a6851f5852247d2cb6c6fb31995f6e9e68ff12642325c8349323265a315c6325465899a5192a2dc8c32ac94f369e6931f26424c8c62b8c65265a) (ReplayFast.packedGroup 6 0x4efc06f9794a8533f24cb580e926bd64ceaa591d7225a27dc45690b12d7e498c7e48fd532655496aa591d72c4a063c89689f721563d7c37a90dd21da22b485896bf0df23a941b383632b4e549430686070e9a1d44b5392bb322e4efc9319428aa4b569caa591d7031e44b44fb88ad21621bd47af86450f66549426893d3143a3c8417594a713e613c47f58efb32d661d47ea8fe7277e0514bca5525aa96475c0c7912d13ee22b485896bf0dea498cc3a8fd532654f8ea96894ea8533f54c3a5263a3ae552c86e8ff921625afc8968eed24c64d7a876cf950c8a1ecc4fa84cd052a3a94b3a93b533e603a4955909b11123d943388f7d2086178c87686ad02765ea485981b51de25082b12cec32156475caa58189225a42c486e89f72d7e5894c8f89f50a8a19144fa82952cea50a40af90b3352627caa14c9f5284250a4778880b27c5647e8eb954b031243747fc912d13ee42c4b1296bf0f6622b48b3991f26bd3b0e4f887a11d8544ce0588fe8a01f410c7ed85e3272a43b476986acab2f03a4acb4ec39d8641f48bf900f098619148eb87b32a9644cc9da97d92a4944ce761907d0a7e475caa589f309ca44cabeccf650ce25f647ed93951d9a3b4c90190531fd15496847909b2ad61b34a9252d181164b4283ed39d0c8a475c3d9954b06ce0daca3793b5051e426c9ca8671026a3b3490190531fd14d7e4fb8f950c8a1ecc3ea876732664abc7b293f325513bee7ca8efb04aa4aac84d88891eca19c47be86ad20864d7c3584ec3a3ae552c7ba89f2ae5b3d94bec59f3a68667ca807c4c30c8a475c3d989f5052a151475284092cea4f9c80797752e5a4ed48bd9553213200e4760807f1d863afcbf2909b0ce241f2855d0ab13e13dd60c690f0a15742ac32291d72a963dd497490ab0c8a475c3d9954b2f0a4e9c0c78f5f0df2581cae986f9031e19143d9912d273a68bcad390050c0e58e48c197a7108e27ccb1195fb205d574e4fb88ad2ba64e74d1795a7200a181cb1c958120b1574e4fb88ad0c8a42c486e96bf1ff25e3cae986072002213c42892b0a74f5e1497490ab0c8a475c3d9954b245e5d649d381892f0a19148eb87b32a965c5489690e5345e07840ee841d051e3f247c6917f23b94e9e4fb89f3274e4e74d17828f272a3e348bf853f2342401436286072d4e64bcb5f8f3b2dee0f84ad6956ca74f22b40c490b121ba5afc7fc89452e7e4e9cb534f75b34662944fb89f5052a5c54d1755d3915a58e482c894f11b656029d3c60720095e168eb87b32a9627d4bc287a1274d4ba6855864525d24e74d17829513ea6294974939d0c8a68bc14a89f52ba6161478989f2a5d306348eb954b21e227ca855c7a12155455e7c090ceb37766ec1f983e32ded42ae4f8954b23ae062485589f7225a1914b8a9a2f0f660a54144828f13ea4e5487293d922ae4ba47ba952109c265ecaa18fc508be5d227bacf8d22fe47744fc9a371eea49ca7c6cf8d06cd4396aa591d7031244b43229715345e0a3c9ca829513ea0a248ae90e5052a27d48ae954b23ae0624896828f272a0a243d995212aa2597ccbd8fc500fa57748d0919f0462086cab594a905c64e5a872d1dd13f222dcd1b8f7524e749cc45b864523ae552cc978947288e254c8f387d30f9a4394b2f956d111240428eed54b23ae062489681dd03c21ecc80291a1276a55acc3a97932cbe1f4cab683f307c65d72855d0ab23ba27c44fc93d923ae59f44db9a36acfb27cc0c4864513ea133414a9a2f352642cc0af8ef724fe45fcd0051dd93e242ac9ec91d72a964e9c4fa95d313e61ecc80293b50c0e477430393b503120e6ca9191331ff25afcb3e9368a3bb0d9c8bf853f234244cc36296bf26d1574e3d9954b084a108c80293b52cbe65ec8e995d2a74f5d649ec81890c8a1ecc26682951d4a68bc9da839b072e4e744f990b109e2521426e8a0325866a4c1248709274d42ae8eb954b21564774aa58f2323ba27c44f991d70f66552cb1a8f752eb2230c0c489452d7e46bc8589aab1e763e1c85981e303be4ed41b391ef2eda5d7429f8ecf2a3d58d64fa84cd2c693c8eca089f123ae1eccbc2900513e64ed430391332d7e64bcb5386dd2e7d42ae4f889f913e6230c32290ab132e6802855c1890f6627d42668295215668bcab5839d07320e5c9ce90d7253e42c477b854b09e252147918fc90e1209249a15133a7f25d640c491af21626aac79d976d2dee0f84ad6956c9d4b0a542a28362a2cf475c87086cd12b25afc38c916721615e164fa84cd052a15148ef978506c53dd63d990ab1f0e1b1430396a6aa3f0f84a9351ddaa96475c8ee951f13e2161478989f2aa3f27c44fc81890c8a1eccaa8951f132e22bcd00551f8f6627d414a90ab345e55ac1ce8399273a4e2486b951f1f9158d68ef956b215547760c4864523ae552c4f993f921e24e740d981ad036268bc8ee89f913e2569c8f1829530e147760c48585048e477410382052459547e778951ea1574b0cc5e93b5215540fe233846b2a855b9ebae9874ae2b27b40c4939d225968be3d996751fde45fc9634fbd812e50dac7dcff931f55b2616389f2b1131f543e69888a50327d4b349280b0b75afcb79985aac036344b2396e2aa7712f4a528fc1128d3d0e7a18f452a75521e40b898aae470d0c1e391cab07704bc7cb54f9a83653e4c1d59a1a7b2)) (q (ReplayFast.packedGroup 6 0x40ea801c7b3273a400c8bf89f5295667fc96394b3272a3f6cbb35821b04217528c9cf7d148658947ab954b2c1e464c4fc99bb0f6658947ab8f7d273a464c801917f2a96290cd378645099a0a5487994ab33fe48ecab5870734a252cc9ca8fdb2e5a608cbf28a6513e566ee4fa9a49105220ac8679059260152ce2a4917f23ae1f4cb6994b3337627da801c9f906ce0dac9da829513ea692480190cea3273df40ee81e12c4a3d8c3d98ecd22fe464c9ca976d1fb64ed490851938a86475caa581df03c61f4c8ac975d307e0fccb50922f2ad93b367be939d23ae552c1b3836b051e4e547668ed30fa668544f94fef9fde13944f94fef9efa3fbc14793951fae4e748c989f92afa27d452196251ec61eccaa5960f34f227dc9df954522fe3e343b388ad2d0155167be8fef051e4e547eb96251ec64e748c989f92afa27d4d3c89f7277e569c7ab95452d1e181c9e89591207617549ac9040ad1f3d8c7ab87b3211e1c1c3e990432dce178aaa2cf7d1fde0a3c9ca8fd72c4a3d8c9ce919313f255f44fa8a4334f227dc9df954b2c1e1ecc7c68767115a5a028acc08b02660f8c08d5a7993f269e44f94fef9efa4e74b12836b06d23fbc3d9917f258e3d8c8eb954b0fa6504c7ed93951d9a3b4cd0a89f2ad034ad481397a4aafb0a542a2836aa3273df49ce96251ec63d5c3d99193132e55f4a4889f72246433c3629681051e4564aa256819fde400aabed6251efa4e748c98f57132e552cabe89f71ec65a0414793951fae551436290cf1e3d5a062c2836b0a223c4c4f956e7a3b240eaabec585148607740f091d72a42138420a9031267667dcabe977f00fa0f8c1f996e6a327130cb1289f5052a5f244f94f7dac4a3d8c7ab91d72a963df40c4912d2162464c7be96251ec63d5c8eb954b225a42c44fb96bf118643f481d85d526b241028c9c9f72d7e464c45690e1207617549ac9040a32727e4b5f89f7031269bc4fa84cd052a15141b591930e165a044059608a3274fa4bd487a10436464c111968ea32725344a2880b232543f638590fc9efb475caa58f7513e55eee12497baa15760c481d562593e258944fc90ab0c8a475c3d9954b1efa4ed4bdc8f5f201e41f48bf923b1f023e5486780d501be48c47f490150cfa4e0a807d54b23ae5ee40c7912d13ee3d7cb1289f90df2230c8679564a2af4ed48bf943b22ae48eabdccf7d276a58944fc86450f660624bdc939d20fa45fc1ae923b2ad6403c8df90032fb2426cacb9a5127a6692445b9349219d403e3d98f7d276a5ee483e917f06ba19144fa84cd2942403c9ca8fdb2e5a426c01d9967250a29944f957d9a76a475caa597d8af7306243d98f7d2c4a27e4855864523ae552c89690b121ba27dcbdc991f1eea27cabdcc8c32d7e5bf49da89f5052a528480797b9128a27cc4059a933256659c7e492ab1dda3bc443390d7277249fabdcc9f5095a12a4bdc9a47303a3bc4c29500fa76a552ca308ecd1da6426c33891289efb58944fc90ab2abe3df49ce90f313ea27e445b876721513df6b1289f92abe475caa58189225a5b4c4fb562593e21e84b124f95a76a3e54955909b11123d943388f7d201e436ad28c03b34a169e62ae808b34f15896b12907d0a8a27d429f8543273a077c76191d7340e628c1ae98b5115a589c4fb58b5a7a65c644a389f3101662d2c51d54b06d20bac17098a3115a44ac4fb5a07ac4a41f42a289f5215619143d9954b340e4ed484786cd21da3d9433890db1fb64e547668ed32406414c8945a07ac4a41f42a289f5273a290c0f281dd03c23b0c855864523ae1eccbb68369340e1e54ad392d122ce4f6445688b711762adc4fb95350aba43b430391832d4e3f34c9791d330be511c11c91e7252e3f128b3d39d0f2a4b442a289f522fe290c7ca864523ae1eccaa5916721da181c3a6916325763ed47ef91d70f66552c9d486451f7654b444499c925514ea6c9789f32d4e4ea47d64fdf93ee27cc8e4854513ea5afc4b48f3b1fbe54b2b13c9f305560fbcd1058b59e7662d2c51d7192bd943b6847909b2ad600ec1269396ac4b42ac8eb87b32a9658940c786f5225a42c486e89f72d7e3fe4876854513ea22b4c5193b5211e55acb1380e926bd628e8558ec32c4a43b4c51954b23ae063c89689f721625afc29f85430dea3d7c32287b306a6498c9e9991722a2202cb1c9a5d13e662cc303956b09e2540477d9626a4c70d4caa591d7225a27dc2a289f5115a42c437a9263216600e4c8d89f2b147552c8eb818f225a27dc2a289f5115a14fc2a1917f21621bd47af86450f660da4ad398a327a6287479097c722c64c444f9874d1df613c450183e12a4e0394c9958a3aa96475c0c7912d13ee15144fa88ad0a7e150c86e8ff921625afc37a89f309e213749af803b314649ac501950101ca5492c99d72d213554961f0929aa1db475caa59625031e43747fc90b12d7e44b44fb8ec30dea3d7c85586450f6643b4456952532664ed4aa591d7225a27dc85896bf0c8a1ecc1ce839b06aa3adc2689917101627ccc5984f120fe540477d996a9d6f0d549da954b23ae44b44fb90b12d7e22b486e8ff91f2a19143d999f324c603a485992ab21363f5401c8eb711123df4af7936f10163ee47d893e2b2670dacad38295051e64cc4fb88ad344e4d7ac99d93327a6287417594a713e650a49da8fd524d2) (q (ReplayFast.packedGroup 6 0x62ccae698c5067e19148eb87b3069a27ccbd296571eea0fbc14e9212b167602419f9625066e60aac04c7d330121914b12888d3166184c8eb87b32a963c1cc2e8f572086178c8ec903b21565734cca89f2a1571eccb1286132a96475cc048f0730ba3d5c322888d3166410c2f191d9207642ac4f892030f665894309954b23ae6024783985d1eae191444698b32086178c8ec93872075480eb0489f7202244ea9c3d99513e560263e9980903125894446864523ae1eccaa595cd20224e1c4f8920333d60b1c4f959ebb0121914b12888d3166475caa5991333d660ac4fb881520b267748559599307644ca901d2030b0e4e4a901d625111a1914c04901103121ecc30989f1260a475caa5991333d63fd4c1589f72406205482c99dd27a648049ca90b12d7e58ac8e495e113ea3d5ca509599317e3e5a9c3c9f920f242ecbf19387102e27dc9ec933513ea2214896914b2427480c9ca55cd83121914b12888d3166475caa5880b1ec25a4482189f713e6178c1f791d92b9a40ec90989f307de40ec38194a10e0e66acb829aa2a42727d49fc90d9115a55b490e90e0ab9b27cc1f7983b22bd42ae7ab870b215560ee44686450f6660ecacc58098fa66022c59cf651ec6640ac04d809101627c426187b32c4a184c982864523ae552cc5983ef13e562cec5981dd2b9a484ac59d1d72a963dd44f955cd811656bcae6811ab01327c4b12980913ee41e4c5982d10b064e4ac59d625111a191480889f109861ecc30993052a963fd4c5981dd240645a44f958b3a3ae552c7ba89f2a407475c04595af2406573609a99ccb01358944468645202244ec4f859eb911a1914808913b13e14c1601d930530b9589632291d72a96589419f99eb13e26024ae6964722121a14c7089f3272a4fe4ab65809b3d60774b12833b067e0ce419e864523ae1eccaa589f1349227d414a84cd3012202c9d09967316627cc7e2907f1fa25a9c30394073046025c33e8135342960264f8962506760cfc19b960d3012442489d5809a8b627da89dc9f3055668828c9da4913e967aeb12833d06725be48eb954b225a27dc19f833b28b569b64fa89f1052a69b4cf55625ac4a464c1e389f0a327464caa589f1227627cc40591d70fa60fbcc70939527f255b289dd13b2c4a27c41eb83d123264e740ef81e3293219148eb954b274a21f48848685301227dc80189f9307e0e4ccea9395053a27ca801c64510fa4424801959f13e60a749ca93f9316144ee89d89f90b0a1ecc32296252932464c4f883d107ae44ec788880b13f2130c52c81dd23ae552c3e989f3329653c4bae4f1183be078c4fc983f09864e740ee81e123ae552c9d2887d22121a141c999d5272a3c448e8857b14f65bdcbae97bf219261d28e8c1df03c627e4c1f939d03ba078489091d113ea5bdcbae9875219343249da97c4a27727c4261962514b2464c52181dd2a961f4c89d880b1ec269042c2969113ee26dc7f789f5329650ec4159174b483202c4f884c32a966904c0b969113ee26dcae089f7136e202c4f884c32a965c3cca555c193ea3fbc288994aa2771f4cb1289f107b20f5c52c83d123264e740f194990c8a475c9d2887b22764044ae08585301227dc4db8fef13ea5b9c86791751e8e59d47d4cf6321555b9e32287b32a963d5c11c92a92cea15fc7f48549318560260ee81e130125b92ae0c6452c4a52643e990112326290c8eb954b13e65e9416495c11e260a8cabd8ee72cbe62c60459744a9cf63f4a734f0781b23c1a8c9d1932c4a27c41ec83c7293219148eb87b32a9662c48eb954b1eea27cac58c189216244b486e96bf13ee3fe445690e10fa61f343ea9a9131623d84b53988d0c0e178cc3096e7255562c64fb88ad325e21f44a78f5f316262347d485e3255247647b1903aa32758944f88a5923ae552c4fa84cd23260624858912d21ba5afc7fc995323ae552c8c98189095642c2ca9d95313ee06244f884cd07b20f1ca4c86450f66400c46188071ec243f4955860720b23f1c1119846b2a727e42a2999313e61f4cca5977721860244a509952aeef104cbbb594b93e60fbcca589f0a32758944f883d9078e526432291d70f66552c8c989f9031242c489690dd2d7e27dc7fc926123ae552c7ba89f2a4c3400c46188071ec243f4955860720b25a9c93087532da5464e4f889f5099a58941ec8b7f07ae29641e3949928be19148eb954b0a8a464c0c490b1225a4374b5f89f71be6664c82089f309ba13c488d87d307de6494405994ab24b307498f8c2532623ffca6887d3172a481c6368e131b464e94c9287a122a964966f28d711a6a27c44f9920b1a424c8c98f8c2532623ffc9969331266e446488f8d83267a4d1471f89f5099a5efc8868c57324a672c63091ff2f3e31d4c7c941b31fa362c7b4594baf9e6384ce78fc89ed362dc6ce92452d263da288dc54513e213342b0911b305e40ac1018209218659a4be7994b21660c141848394a08327dc461900313e6202c7b097cf21fa42ccb3a50fd9ec643f482098972075400e461887b128a58ac7af90cea327475caa58f7513e55896b1289f09fdf27e44579a369efb55c49615625ac4a3d8c7ab954b1efa3fbc8c996bf20063df48c981dd03c258947b187b31d9a45fc90891d72a961f4c8ac975d09e227ca908d3952eda3f6c9da9210a00727e480198ef3042) (ReplayFast.packedGroup 6 0x1514266902b13e61914a8a87b3311a3f3c39b860721865d84cb398271f5259a4955949922f56236c1789f1052a15144f9951530361914aa596a7274a5264d4997752afa5b8c9ec988d254b4554aa0c1892eb215f4b5f9540b05f27c414a854513e64ecca8a981b0c8a60bc44d98d529326a4cbba957d21f65b42c17c54513e64eccc17841120565454c0d89f12a964a947e7931521865be401995e8a54b15144f993b3305e4f644f882950c8a552cb5393a529326a4cbba957d311a563a87dc7372acd5b46aa596a72c463d7cac7581b8e6a1be4cae588d9ebe063c82c988d244255242f18fc926ae3f6cc0d558f8a8a60bc0ff915503125d64924979b2d7e3f242ad958ea76719144f895152a96097439c95751046230ccae976113ea4ecc7af81a1245e27ac7e0902b052a4884b0096d11f9e43eca03954721863ea404b834f08224a9489498592ce95b4691786f92d4e588c82c96d122123f4cc889546aa2b1cacb125541aa8242c295fc72b2c493f667ec81eb0e4d5e8eb71836ab0ab61541b5553b88d21194aa1577183525c028d1d1a31f95423ec909204b477529c8bf9a3aadaf69bcb3a531593f2151498a504da09a66728dcd3b523715b76b6e91f0abbf46bcb8c972aa677265c99d57d193ee26fc88587ff256e583e95c8ff924494ec614a85452ee94aa67528ebf02315b8e4f889f5099a151414a96e32eea554a8a2c41308223eeed42913b87b201fc7525a1d9e6653e2cc2cd293309632623284692041550614a85452afa5dd4c2a5705b1fe637ab44c9eb27ba5a22a8ecf671ec6493a8dcc03b34e14f9e19b93e707d246e48d7951d1f9140e64fb8567254546260b984eb2a855f4e04a92212fa64622bbfd12d03c25dfa7b0d3892165428e40b98949f533d5c7d459859e7a649a84ac1dd21295476a8e9984ac4b475caa5962513d6301c8518f610fa640e2cf1cc5731f140e64f889f3241619149fc8d351a42201c4058c1d26462e5481c90372d220fbc83b906118da025c04589f71be663847ff92072cd6587ca3e932d33c66954a0397051b0663fc9988e3f10e635c463a93371b46447ca229119267a5e7ca0d8d8b1b3a5a4c7f995411c266324b299245316e63f462b98f8aa83067cabd5a099ae26822851c7d30f6658944f590a313f25504d0e89f5294219144f886f523ae552c7f4913b33ba230c857895b12aa27ccb7983ef206e5afc7dd959f01224514151829d0f9a46dca999029140a3d5c44492a8a27727dc4f8913b07de27caaa0d6252146552c0cf954113d61bd44fc87b32cfe69249d890cf2d7e583c980554193ea1f4c85189f90c8a58943d989eb13e21bd4aa091d72a96528414a84bd2fa2230c857945b067e577c46186f5112222243e687d52dad577e8088119012246dcb698fcd2cfe45fcc3c95deafa352444fb55dfaa96475c7f486450f665cacaef8f47219e3d5cb3a83992166425c09d92a8abbf52641b590b31d763accaef50a3aa8258944f5954b13e2428c2c282390afa08c42ba82372fa227ac37a87b32cfe68743668959301e67749ec918313ee181c8479a68afa327d43e991d71fd2191437a82952fa20a542a2833b2ff644b4d0e93c12ee260a44bf953aafa327dccee93d312b25f444f983ef206e55b404897a308264554861921caf4727cc1f782950a8a0cecca090f92e565e8c1c1907f2afa56f4ad2925d2932630a851d62513e255048eb954b21461f4cb1289eb2f86067c3d986f523ae552c95f819f29fe27ca95fc9f52a9e4afcd37951530de0cec88995552a42081c11791d321324a22c37c9f730de567c4f98a5f32f1428e85189eb0dea1eccb3f8959301e67749ec9183117227dc8ae8f40a14727d43e989eb0dea52848519a1d12b25fecc7a50a3a14606740cc918713e6024477f50a393d61bd47f490a333ba4f4c14a97d113e60fbc81b956d01223e7c209915533f248727cfc09113e60fbcab682950a8a5cac87c910d20fe0e0c10290c3219627b2c61d3b509ba630cb264eada6c66a12be8c6f533ba4f4c7f488c313e65bcccd283ef2d7e567ccc9956d21620a74be85771852a151419d9771225a3ab423f8f9ea147151419d89f70aba100485197ed045a44b47568f9f22920aac4f94f9f89023e7c7699874aa2b27ac4fa89590dea1ecc4cb88b73422545482f860d2c8565e69fc82c932f160261b8837d023155063e98645111a184c8eb954b20225504b12980913d6184c3d991bcb01327d44f891d72c4a27acc0486450676223480887b30c26552ca508fe9023266acab6983b01225c147ab9a6f306660ac2c382312bc65784a5c89f72d2a63a2c15d83b1eae0244322982b2ebe54cc7e991a730cd5d7ec1d9a6f1eae191419d888d2022552cc15975f1d626702bafd75f259627dc89a96f32d924872aa0c9f920f255047f481193076434c7ab9768ad2b45fcb4a5867acd627dac19c4110826674c4f952cb8aba469cc2f582b8676184c3d9982b2bc252e4b4a89f70aba4b2ac04c6130f6660244f887b30c8a16140cf833b111a4044aa58409097a52847f48119307602447ab9833097a1024af19867319d60cec1999631fa252e484c9814b2c75784cb182d12726633cce683c5079a04f4a5b5809a37a27d2b12d625111a1914c04833f316619c433e90ff32063d5c19d9768b16760244f896252a96)))) (q (q (ReplayFast.packedGroup 6 0x221c445889d33be442cc2d9307087e5fd29e5d7f71dfd4d46c919350a39f27cc327803b3086663c816824d239e3fd444b889d0cfe65d43e9872b115a269c9e593c9277e504c3c9878d0fe25f1ca96993f11f1473ec4889f2b3bf27cc88499df239d5f5ebeb9242acf358e4b3c5831b062492a991c9e926463d8c7b3953528d627aaa9ac9592a694c8e99189eb0d9a1ec44f589590dea492c7ab982120794e2e9fc938a9ebf27c401d83d9052a659c53297e4a64751ac4f44f89937e6a4439588ad13d200ec9e5998f11363e249df8fcb1fb61ff499193d3098613347af8fa2acc70d0cb314f9b85560cec7cd84eb0abe46e48c4841f030e09a4bae853a9f47529cb038fa32f31425620a8f12b0633d5cc18903c9ebf3d7c9a451b9abfe3ab2991c9eb0c9e27a4c21824d24d64e5404091f8aea31cac30e87912ea13ffe63698f9183a47faaa1c20f0426550a960c7ad0f9a1e349604f5d9ebe3d743d555358f621bd4a9a5857a7b222dc888510193d61ec43668f7b2e1727d44f586f512b21b34a1f970aa14f27ac6039467214d6a06867887ab0bf157419d8ee32eb24fe4aff82ab2a8e3a34c2f84513502440474c82632782615a771cee32f25455e13094a11fd165d612e824d27f207fc123510593f21a4434791049dd3612c774541db1be5072c5cd1733171451e7019147320e109cbba4f0183ca44e2a6ed33329b9468ea0991a2b48b27d44569a44ab7756ec78089f913e227cc2c383c706860b1ccba575daeba44e2780c6452b7627dca8a87b30e721eac7af8f0113e21ce483c83c70f6619143d581a113e60b1c9fc89b71fde27d419b9361052a088c37a9aa122ad3c06add89f327f227c4163858707ce5d2aaddc7b32a2a56ec4fc87390c8a1eac7af8f0113ed455e879915706d53c064fc981b219e516a878d0cf132e3c7ac09d385302558be39c9574b53b481ca2255bbab7627cc4f88585033e4fe416484e50c8a5454aa5872b2fd665744f59a9d32f6108c2129879210a57b4193826123a658bc87892971d7956ee4fb9515303656ec4fc873932ba3d7c867945ab11727c4abe9a93216556ee4f995bb04c227c44f98e132a2a606cc45872b32ba3d7c6d1911f1e02360c9058d711a4234d490386452fd65e1c60e8fff29a231b49fc8f6118ea5114bcf941b1b163674b49932326564cc499b9119267a3fcccdb8e9713d6063c19d91b91f9e3d2484a95472cee3a3c828900b20b946e670995153036622c395995d1ebe368c88f8f011b0627c44f9920b1ae2348469a92070c8a5facbc38c1d1ffe53446368f6118ea5114bcf941b1b163674b49932326564cc499b9119267a3fcccdb89eb031e1eccb53905923723f4c84a55bbaa2a606cadd93f9306643647d4983aab771914add888d0ce619fcc8192e71eae5e82c19d5150c8a5faa74bc33b1d2e1044cec59b79be666dc4fb4f6198ae31828dcc9f30c8a15144f889eb099a0cec343867510fa52648f8957d352646e4bd45095a23e35c44f8920b240e3074991932b1a424cc499b9119267a27aca2f8c0927f25e1c6f989f72a962e5481b8fa9304e41dc0488fc531fe425463a94452f3e506c6c58d9d2d263fcccdb89eb067613342a2829502ba3d84b3a59b793ea378c8ad99ed2b924d2c71f99b6b11709744fb89f113e65454780988b13d660cc7e793f90312158419d95c52a4605bcd029546a05740ac77f8e912a8d60cea8a89f713e63c044f8988b13d6606cb53983313ea58043d98189249256b43d2856106765584ae2902713ee22b44f5939d2a4642cc7fc8fd5350e00e47c1894f322e55c448e88d91f2558069fc991cb0675454c0d89f713e227cc780988b13d619143d9983313e20a544f584cd2d4e062490c8739206a3d7c86788792c0244248985833a0566474d02965ea43307fc4f5818927f21514815856106765e6c862822308226a8490c9546b117158419d981b0c8a4f3cc4586f50e721cdcb53825d27f258244ac89f50a8a0a54977979b22aa15f42ba82372d7e6aa4ad49675012669bcc194f01867627cca8a981b0c8a27c44fb8f0113e6545432289f113ee099c9d9982f0ac20cecc0d8645279e622c37a87372d4e4e94b04949912b227d4abe92ef2f3645542be8575046e5afcd54582f93d660bc4fa958f0e6e181c4129403245e6472ac7c9f7115a1ecca8a86453036099caa596a7274a563c44d923f2c4658347af85d9107e2104c9781892d7e511c8588ff903ca59ec95c927b22fa4fcc76d93beab1f48bcc8e4f018e56587c76597eb2d4e48bcb0288c5104227aca9b8879293222248848899113621348af9745279204041c0878d2afa5f444fa4edb8f2e4b02c17c26713e6552c815982f13e20d241a3908521865be49179496b05f27c414a8545099a40ac4f986452a2a1eccaa5982f1f9e1cdc303882521865d840c49567280e659c91792491f52025ca4b9547255659d48949669273e526476d8f00b05f60bc45689f1052a151426689f327665454c0d86452a965a9c9d2949935265dd4abe958f2a823d7c0c790592c0e4884aa4907f1f9223a492d8f0f22a25a7474e5541aa822512ac7c8ad2d4e552cac796d11ebe063c82c9109244255247e488e91e1e67848a8582f93e65454c0d864513e260bcc46889b31aa5264abe96e321f6552cb5396231ebe4a92c46c9f1052a) (q (ReplayFast.packedGroup 6 0x6244f982ab09d6520c9ec88cf28f659dc02883ef27f20984c9d956d28e241fc4f85483aab627dc32289f3055627ac39c948313d63d7c4f95483a9061f4cba096771eb6606c37d93f91fa6201c4149a8134d658349f689f129324424b78977d052a522c0b88ff6a907062415584eb00a20fbca4193f904c264ecab6947120fe27c2819c9f5132e22dcbaa974d2b2713aca6095929fef3afcaa3555b8e72556c46189b7214660444f489eb13e6558c9fc8189049a3fdc4f989e91ebe27aa7fbc9f522066a44cf68f770df620247fb934913e24f4c1ec903333de0d7480c559387de5e24d31522b93ee27ac01d922b1dea05ac93b555b93ee589c4f85755867e5d52a32c24d00765192ab1d56313e14e8e12e93a2aac7558cadd955b2a96564c3d987392c4a3d74add954b312a27c44f984eb0556677cb3b88072c19558eab1998f2ab5558e4f89563351a66facf7c9eb007667bad46c9eb13d2093485188c30e7226dcd4689e913d600ec1e7954b2d9202cc4f983e726c2638411b93ad0b0e440c4fa53ad93d64eb49f4556393ee66fcaa589f12b2727cc2759592a7ef27ac4f483cf00761334c0093f72ac566feaad998f2ab6193cc2199bf20c6205c4f4919313ea598c4159323067e552c4f889f30e7227ac12688c3136e4724d47822b2d7e65acd5599d7216166fe4f989eb1ebe27a2831d66313d2418cb7489f4a317462c7e4506393e63d7c4f55193acc61be437d90cf232627a44f98f5f13d5464eb7489f4b3af42cca3756638e72556c4f589e92cc6093419f89f70c9e552cc2180b133ae27a44f58f5f13e5675e4fa8997116e4c8cba6822b13e244b401d81e103ba675ca608fc8acc7556c327966313ed4a8e4fb856724524a8c2929192acc71a1cb488878aab7552c39c955b2cc6418c37a95df24f227a2831d55b0e72418cb1287b31eba6252aefc8c3067e1ce440b882b13e627c41f78261136e52e4ba195af2d4e27d4b79970f052a67841bc95a4b12b606c867506393d6598caad89e920c602cc1e58873312a67749e989f32bbe27d4cdf9a253379418e5ca93cd181241848bc89eb28be418cc7f91fd13d252fc5c0906f265a598caad8e131b06368c40b8d71223e27ccc478c6d240e31d4a22932f310e446499e931313e627a47af89eaa62727d46f18c1d22b64d1498989f11a4263f4b1399851be6315c6c5934b315a629acdec24d3379577e4f98f5f13d5625637c86fb219d49e6b12995cacc727dcb1389f0aab7556c37a96631186552c39c89f313e20fbcb1395bb13d249e4c4a8239222a50dc1ec89b704c25ba4ab2812901226a3c4fa85250a4e3a5c94982952a66577aaadc9eb2cc6230c39c89f307de556cb1389f0aab756ec4f49279312a556c4db96e92aca6a3c4fa852703125c7c12695b12d426532b31c9f72c4e27c293cd279264627d44f49663118627c44f995651d2e06640ce9506acc727dcb1389f0afdb27dc20097ed2cc549e693c998f13d627cc99189f51ebe27a293cd27928b627dcb1389f0a4f34c8c4fa89e92a9649e437a94a1299e428cb4b54cf86761514ad894cf118609844f889f32e7a451414a95df212d533e4fa94a10dea27dcb4884012cc6136c27494cf27a627c414a826121823fa293cd32313ea27a44f58f5f13e55a5e4fa94a10dea552c4fb96910aba5a5cbf6966309b613a4a6793d304c23fa49c0812d024e04ac84b9171225a4ce493c509daeda27c2bf8c07f2fe14c8e991910313ee589c4f8541993f21ce4c52510393f226dc7f758ed9bc6360c88f98ecae635cc4a3e542da9be0a3ca3e5831a24e43c29b8cd71223e4dc2991d32313d6663cc1852e5a5ca40a2b31d47b212e455a991d32303fe598c4f852459c7e4914b29942d22065062b31c9e913e6598c84e89e9007627cc991954b0c9e610c1268f191e260b24775842307b23b24af34f1997024c7c991909d331e30248358f1929de27a4327824d007654d4d4889f31ece0f6476493af11363e242ec9623349e47e29d7ce131b46447ccc793af32e235c46c1803b22b634847af8de329f637ccaff8205045e674abd4c33b07b200ec266957d2e6e5ea27b3d53513d23d9c8e7509d93e627a484e82c727bd427699189e913e64d9c84e8207201942769918da313e654d484e95352c22368c4f995352646589c6f98d83241627a4cb88b81263e481ca2f995132623c64c438d351a425e7cc6590a31c7e384c636915b183a4becc7f8c751a42482c4f48f5f18ae378cc7c94e6a13b31b4a2f8b8113d24c7cca8993118ae318463a9971240e3c64c438d712232384c69a9367297e2e54905915b29de34847af979f28364274aba8e3f1ffe378cc7e98b7341237ccaff91d2a13b378cc4391191c266a44456915b1b06589c88f8d8b1be64cf4a7d8d9d268a4ebcb4989590dea4d24cdb5611901a5904d4888ad137e5994b3c96a7128e2514b08895312d269348f0909d12361e4c9945103a206539278cd1791e32672a7b2c33b216656a283dc79120f554d64f8962713ed3d8eaff9a84a6cf062c9b356418f6a255cb20583193d61ec436689590dea3dacc184fe192ce254c7f04f679ece3d8c4f9953513d6193c2ec8f65134e552cc2192c13522648c9a8902d049a415c3f7963d2636409cc2d989113e5616e7fa985b09ca677ac2dd057115a27ac01d97a11fea) (ReplayFast.packedGroup 6 0x1449fc943701220984ab689eb0312457c2ba822328aa27a432295c313e20df4c138eff052a59d4d3797f6a8ab27e42a2833b13d60624095812d2b624e54a2a93e9099200bcc1f905cb07760ec4f989eb18123fc45ca906122f25344837920718da4caca2f930f1c7e27e470989f12416307483b98ff18ea6a74997983718123fc45ca906122f25344837920718da4cac4f5945f307627d445689f3183a41dcc7f8c75353a4cbc4f8920b22b6378c1308189261e38fc4fc8e131b06161c1118da332d634d4c4396272b1a37cc690979f31964cf49a2934b29ea382c6fd95c92d2636746c59333316e63f462b98f8b06f315cc7c98fd2d8234846948f3d306e53749fc9722a9bb368cb1398b729b960ee98789f313d60fbc02893f9286e27e40c48091307627a44f889eb049a609cc008efeb0771ecc4f983ef00a24fe4a1b809104c227ac0c4915f261e27e4322983b34de4f2ca7889f1304e133477f96691f4208140ae99cd322a58c4932813f03c64ce29e5c9f307de457cc1d9a6f00a24fe4a1b809113d6062498789f9044627c4c1393ca9dd32eac3538ba8af7b5d6cbde57e7883e5f9a81cc6f512b667728abc0450276455ac3fc2cd30fd3d0e4f48613111a3d0caf05033808a44b2987d30f13d640cc37a89f320724fe4ad6991ca6f702341ce95a8a0734c3c4f587b120661bd44f989e9318e623ad4bd0b907b20cec77f96ef352d4c3e0c4930f2066099c81c833713e60f9c39c937b1dd244c4c7b90b313ee4cd4b0a88c3231e3fbc8bf89f523da27c2987d03913e640cc74d930f2e323ba4d25530fa06627cc74d90391dd227dc98792a2ae33612cb5f9719289a251281cd2a3206627cc81c93f92b5a647281cd2a30e7240cc133818913e61be437d937b219e27c481c88c327864c3cd2a945aa07327dc81c922909d6159c9d189f52d3a47544f9569d809e69247b280932731695637c86fb219e4dec322873922623d9488480972c1a6954b1c530f93e21be437d90cf0c8a00e4196930f04ce07840c4804921ba05bc4f8984b0df21bec86786452d3a5f3c26699ed13e94c3e98789f535260a547e0964723f53ba61f384eb05563ba2951c9e913e64a8c7af89f4a5474a8c4f9903313d2623c3279842a5474a8c819873904ce602c46189f313d209344cb8f8b13e23d7c1ec803b2316538c9fc9290a317462c9879a372ade20acb0b96a7101661dc9e993e4a31727a44f8803b07b209344f8937b30723d94049808d231560e6c2597192685602e4f9903313ee48a49ec903913ea159c95189e9311e193c13389f1301627dcac395ff1d59602ed249a372ade610c39c922927b240e44fa89972eaa27dc0b984eb0ace0aac93b824d224a602cc1c89f100763bd44f8803b0ace05cc275918923d6612c9ca98f706265daa951c9f1206627cc4f492a30df61be4867982513d21be437d89f32066445c951818f0dea0934bd499ed13e960969878f5f13e95a76186969ca547063c37a89f709d60aac2b392a307ce6094126922aa54740e44fa899724524f644fb82ab0df61be4c4787390c9e433ccd792a32776561caff8f9b2d3a013cbce939922123f3cb1c8878a22f428c88b587f80761334145987eac2f27d44618945128e23f4b0b9018a22f40cc4f9922927b2445c292852b27155e7615584eb24865e74cc4569da1865a74bce51eb93d649ac8f596bf2df9577e2e49556a06727cc81995df118626dca5c974513ea2564caa957eabbf27dcb1389f0ae8b5d144db90a311861ce4b87998f04c20fbc02898112b5e577cad880912aca5ac484b96ef13e23a5cd42574593d226dc85188c30e725c3ccc783ef00a26044a5c864529423ef4ba289f134aa0a54b5396f333c20de4c1496750b92433abeac9f7080a5f52819c73920665dfc3e9955b2e821becab1989528b5558e4f993f92ac6161cb9189f0aeff27cc9fc956320665dfcaad8645206626dc85189eb13e6558cc01809704c20f9c9fc80512ada457c0c4955b21d24fe42c3972313e143a6a2d88c30e725c3cd2a90e910524f9c91a577f93ea440c2c3972313e14f9eb5f921d076e4f9a8ddc05109d646ecbbf55638e7240cc46190a3136e6044aad89eb13e619140c495630fa65d04b3b981b0df63d24403882933da6a04cac956513e227d4a4c917f099a0a54c14988b3542664c10c9522aac727cc9fc955b13d61ce40c486452066230c4db98112ac601441f78261286e3ef4ab69a5521e240cc4db87392ab619144f993f907de01447de905504c255b4a1b90d913d663ec39c8189118626dcc08953ab1f7062446190a330221eccb8789f11ebe570c14a8383301267841b595bd29324ed485098610d423f2c7ed98fb292543c64fa9a9121e25a9c4f88f450df65b2c91a99dd334a5afccf093d31dde64ec1c1908cab8709841f789eb13e2133414a95c309e2137492b89eb2a465eeccf95257872659d4186830524ad570e1f7993b22e642ccae18ed6a4af69bc92b553b80a20984a9d9592a067556c4f9903307ce27dc4f587390c8a062419b9483119e59dc02893f904c262ac7de923328966954b42548393d60cdc39c818913ee520c4f589f70e720cdc0c483e709d60144bc4959334c609848b9912d2efe158c2a996ff217668f2a41c9f5132e5d34ac9503393e627dc4f58739031240ccaad89f713d6))) (q (ReplayFast.packedGroup 6 0x4ac09695af012e024485c9a971dfe4b9c0cc96ef040a5a9c84b907f1dba582414e829127a6497427884dd2d8e4ce494057eb93e6570c98789e90c8a4fe437a95ad2fd643648eb805107de55b481b8091335625644569609290a43844059407248566ae4fc833b13d21bd4ad693f90c8a5fac8eb9037012227e44fa89f1297266ac9fc89f11eb627e2cd5c72b07de0144ab699ab31c23d0c74b9533052a1514cee93d321b25e344fa829513f2151481b809100a2436416590c320ba59a42a785593012477ccff836b2b7a47cc9be98c2af1b5e348bd921d22a945ee8bd960b2aa65b5c8fd5407a43a0a8ca9958e187de01444f4864527f21ec440596a731c2181ca0388671d2e4aacb269a6f22ae674cb778fc8ae8f5d1c83f5739a8ce5ce4b9855c393d60624ae1825d261e27e42b089f324925f4c4fb922909d6527c9cc984b01263d92be9d5c313d64c3c4fc97d313e6062419d856126f6097492489f120fe0fbcb109130afa74c3c4fc89eb13e25d64ae189f30312097419d85612fa613ac1558f3b35524b7abe9d7d32b8627cc98789f913e248646f193f91eb6368c88f8d831ae230247f8906f2f0e45e499689eb28be30745bf931731fe47f46909331240e27a4a228c09262e27aca2f8c5731bd5116a22953f22324cf49a2991d2b5a1bec4fa9a91067615849bd825d24923fec70999b72d2636746c5941b1a6a5e7a7adc5872e955f4e98789f906765f4cae189eb261e27e44f98f5b278a65b4327824d04ba4fe4c218561224a27acbe9864f0e564c3c4f98f5b049a610cc9189f132ea65c44038809205a5a9c89a972133ea27d2cbac9f1261e27e44f995c313d65f4c32798431eb665d42be81ff27f2097476e824d278a648c2b0902b13ea22b4b20902d1fea492444e88972e9e409c7ac9a4d23926774c1c910b12ce54b48c89435265144964fb92292b0e13ac1558173083a449493889f100766a1477a92e301263f2478e95a8a65326bc42e9328ae9f5ed41c4974f04224c34cd8502b93d600ec0ff825d1dba158481594652e6e4fa4d2f930d23213d6e4fc8f5b20ad65c688483e71fe95f4e4f995c3311e27a43d9991d0196673413383ef00a227ac98789f903120cecbe94ef593ee05ac77a9270ab8727ac0c4930f13f2570c4fb855d13e60aac275833b25be0e741cc9a62a0af27a49fc996d2e9627c27adc64f0b0e3d6aae1d5c31ae24c3c4fc905713e627c4c488da332e2482c690963b2fee30247f88e3f1c265e1c69a8f6122f24cdc8fe911933965e7ca0d962731d9570e98789f920ae27cc4f8989132e2482c690963b2b8627acbfb93f9240e31b46048ff128be384ccb68d3517024cdc60e9787262e45e4c7f94d118ea672cbcf98cb13f227c4c488da300763484126945f1c7e0f64844929118ae42e41af98f933b663f4c7698b71a52534ab1dc9eb2fee378c4f9920718da30247f8945f261e38fc4fc8e131b06161c6d189f11a42482ccb8963b1ae2447ca7289f12c764c3c4fc911f1ae265c44f9920b1a42161c6d195c32fee27d4d488de30fa61cac9038c6d18123fc47098d8332ba5e1c37d8f6122f247f463a94452a7e446499e93451a6a5e7ca0d8d8b1b3a5a4cb1399b6a9cb2e048358d3518ae45e499b945118c2446463a933d288a4d14bcf941b1b163674b4995c929ca594ca3a98b731fa63e460e9316ac77415c4f889f3261e27e42c3822b0aea15f4ae1996d13d60624126803b27f227e4b1d9376a0af30247f88b7f20d645e4a6895c32fee27ac4f9906f240e31b4995945f261e415c60e8d71262e63fc63a9445265e617c6048ff116fe41ac8bc94d120de481c636932b13d6517cbfb95c3183a4c5cc7f8c75288a4cbc82b911f1ae2378c98789f91b06161c6d18d212a7e446499e9345330a63f462b98f8b30b3484987911f1ae2378c71f8e131b0666146c58d9d2d265724a729653316e51d2c2fc9f11a4254fc88c985f31fa315cc7c585fa7f25d2c6d18d7113d6062471f89f91c266614c76805130bd5fde4f589f31ebe5fdace5c9eb339651aabfbd5c313d630247f8906f240e31b4995945f261e384c6c18b7f20ae41ac6b88c1d22f2447c98b94d131fe31d4a22932f2fee3cfc6d1947f31fa5b046909119330a4cf46c58d9d2d263fccc5b9244a8ff27aca2f8c5731f13cfe4f993f92fee5d2c4f857f7a61e570c82b89f90a8a0cec32789eb031227cc9fc8575044627c474b829535420dacb3a95bd07a269bcbfb93e92a8e078c0ef8ebf1e7d65b63e995ad303665b2ba5c3e7058e5d2a82bc9e92b5a1bec3e9981b0f66193c3959923339a415c446963920b244d4346888528fe504c33693c8a9a7534c90253f793d227ac4f8803b099a4fdc16383cf24013cfec1f95a8ac770fbc0288105025604b4b1d8f3f0a9e6112ae1c9eb2b864c3c4fc89f327f227c4c1d85872e4560ee6d18c091fe241bc9038c6d26562e54830917929a227cc4f583ef04c260ec98789f928aa27d4690933122b6378c88f8d710312517c71f8e131b0630748dd90771be663fc63a94452a7e446499e9345269653d47058dfb2b925a4c6ce8d8b330a63f462b98f8ab8727dc98789f913e609840c483ef23753ace75993e8a8ab27cc1f7805127f250dc04889eb261e51544f889f9304e3a5cb3491d32219515698789f93076151419d89f307de) (q (ReplayFast.packedGroup 6 0x4dd44cb89f713e2570cd0098c7226e27caab2c9f726ea4f5c7a394912b861024a5087b10e724f64ab2882b1052433cab493dd27ea3f34b2491d7243e024481b89f2a7af27ac9eb824d13ee4dd439c8f1f20f2570ca4893d9033e680488189b722fe27d4c088a7533de27c29ebc9e913ee4dd478f949127b2559441496772b86524478f89f7220627d420694a127ad3c7e4f58f1f26ea5244ae1852b0b0a51aa78fc9e90f664dd4a4895c3081227d44cb89f71e3e20ac41496df2922570c211842513d60984b2f89f123c627ca9bad375331e5244ae189f913e227cc89bc423084a597c130819f09ca0b2481b83ef00a2022c048916d226e45cccc0537593f227c49ba89f32b8627ac0cf824d1de600ecd0f9491084610948b78a7b09ca0b24d42968b06a2081ca18994320fe0714af6537593e24dd44f989e90f66570c4f584c30fa65024395949113f2108c2128a7b033e13949fc82c925ba551c19d82072e966a6caac98b8a6eb570c4f5949113f2108c21282612cbe27c48f189f2a7af0984ae1819f13e640dc1f7808b012248b4abd5491a922663cae1819f27ae4dd4058826133214f5e9eb955513ee22bc9e39323132e1ce4a4886cd0f62570cd0089b730623ddc37987ab13e26864c5e87632d024efc2e39556aaab27cc4fc9555278e657c103822534d2150c2ae833b1dc66504808937501625244ae1819f21aa48b4a6c8f371e4e663cc3690d901fe40da808d3d70e564f1c4fc955522ba404419d995f040e44049e389f92aaa157477195c3206227c2aaad3d713f24dd49e395c30e5655544f891272dda08141039099247627ca893d3d713ee4044880523ba7566a12880c8ad220155569e395c313e23c4c4f95375a6ea4f5c4cb873920225554ae193c713e23c4c4f95555916e44029bac9f113f227a49eb94910d9a1ec49e390112b860cec395937522ba55542ae995f1dc648ec8e982070c0e3f34818918322014dd69e393d713f20cec4f89375224e5bb41178205040e6762893d37529224f5c4fb91270e5627a436687b1202248ec30389592d1222c488059d9a9224f5c37a96fb34de27cccec99d2a6eb4f1c4f895c31e2627cac63c7b1318e1bccc185491a78e27acae189f11e2627ca9e3c9f12b864f5c9e3949113ed65ee025997aa5c34b849ba587d9ed661f2808d5c320224f5c11895c30b0a440c4fb84e12faa08ac39594a113e63a8c3e997072b8627dc270947b349252840cf9aab2d655c1e4f587b10dea631ad24da492022570ad24c72b2b8627a432287b329424f5c0cf8585044608ac118910313f227dc4cb84e128f627c4aaa97d5116e69ecd249755105620a482c96770f565c1c3bb8fc52e7e3f34cd757d593ee5f5421c92eaae0f27dc94b95dd276a61a4b838eb311ae5d348a553d793ea570c9eb953113e53a8e4f996d31d454f5e9eb998f34da27d4ae189f72942067c130999193e66a2c9199991206d69b6ae189f534da27c4cd389f2b38727d4b959292b4db4f5cd368f470e72570c2c299c30456671c4fa94a12b8649e44f9880b033e0fbcc02957aa4f349e44f959c38ca2194cab490e6a4f349e4ae19a6d27ae670c118822b0446671c4fa94a109ca067cb9e989d344645cc1f780512362425cabd829d094a48b492e8edf25a9670e2c28f47136e1ec439c87d3318e1bcc86790e73386576c30f8751279149e6ae19a6d0b0a49e49eb59c7b38e577c4f959c793d24f5cd3695c30b0a191493c55df93ea570ccd389f0a4f31ce437a91b724f2577a9ebd3d713ea570c0cf89eb338e699c1269737216668accb389f730e627c47d0930eb00b0fbc0289804b2cf570c0cf89f5338e699c9eb89eb049a5cdc8599a6d136e27c4cb38f731f420f6414a97f1213168aeae1819f13ea671cd3393d713d60934b9b90b3046268ac4fb92f313e2659c987c3d905aa4264bc0930ead6727dc97984e12d66674419e92ed2862025ccce9495266a69dad15d5c3033e27d4ce39a6727ae27ac1269737216669b44db89f11ee6659c7d083d9067e4264987c07f21e56276c4e930f3455671eae199c713ee52444f851e3a06e0244aa3545b87a255f2ce3c9eb2b86671c4f88f1313e55b4e0489036b38f27d4ae18223338e69b42c289b713d21ecc4f59409097e4f5c39c819f095612cc46196d328b66a3cc08882b10524164b6f993b216627c414a987523c64bdcb3a836b276a55acd37937d2142651cd518f1b22ad4f5e9eb95c334da1ce483c89f713e65944d4553d7ab864f5cae190a32ca227ca9ebc9eb332a27ca851d5c334da16144fa9873214627dad36c9f913ea570c2c289f32b86669c4f8501193e2669c4f94eb393d63f249ca8eb2a2af27aca50915704c24044d3697abaf563f22d36c08b026a047a991d5bb26454f1e2c291029ee70f6401d87391ee627d414a93c72722522c167807f34d964366909468a4bf036c92f50e182e211e2bf5d9071c0d4c3e9be9010ab87570c98789f32fd643844fa895913f227dc2ae82ab09d6561c9fc86f5331e436402883ef2d22643419d93d7072605ac4f88ebb21860c92870d7fb13ed5faebf595c313e6438498789f92fd627cc97395c2a1c32564b04880b115a43844f893f9331e5d0c86c8fcf00a20fbc1309805280e567a76ed0b91dfd4b9e4fa89f127f252e4cc790d900a20fbc13081270252) (ReplayFast.packedGroup 6 0x64627a3d149215a3d1cae190e313e627d44f8829507b21ce441186f51186668ca6392151eee5b244c9898f279e69343ea91e5213e3e9c9bf962310163f3ca8c9a969f773a348428fbab0c735dc9a58d8726a6618c9a650ad93ee589c4f85149b31e45227e1cfc3291e42b28a4c261229227cc87189f5294260128a4c9f9067609848a490e313ea52847c75149a29227e44f9805109ca438c4fa85452cb2438c4fa89f90a8a45244f980512242570cad791490472066c0d190e313ea27ccb5e8ec7206d56bead78f7eacb346bcad88fc8a243570c4f980512292438c4fa91212b5f0fbc1c395aeb3f3408cb7a5603af2243aa894d79120e13b461ec8ea4a293663c87189f513f215144f883d9052a4524040812706c23b444f98051294244a28a4d0e313ea45244f8829507b21bd44fc85450f62570c39594b92c060d241a389f333f24f4ccee880b2cb254649da9a8506c2104cb779258b3f3438c4fa8f5f00a21ec439594a113e20a541ec86f50a8a67e4ac191df2e562994861956b250a404c76f8ee1006e554c7e483611fb64ed406d92c3222a504c1888723250d580ea5c872b13ea27c414a83d90dea1514752957d22764ed44f9965933ba5294b015259a0fe3f2492c8f1d242e59bab01d9f92aa657e601b832d250967e64f88295082659a4cfc95f8acb35964b0196a6b23364641b0514993f20cec87189f513e227e41ec93b12afa570ca5089f7080215741bd838106ea4524b2e812922e153a6830902329d164667689128afdb27dc2ae97ecad930f2c4f896c9323227cab09d0eb2c265e4285cd34f2b9243bc6f9532b9bd24caa9a6d7cd21d6382c8e1969aa6e74dcc70455c9ab924d32995d5c91bf94d066c59340a0df41bc995532da0de4cb29a9ce3d26a55a6e71e969a9e6f38fc9a9531d9c7e4c72bc8ce3f2d353e9e43c8fa710f562e606098b8a477430c91d4fbf9f7e5e42d1dd19734755526aa48fc6ae4344d4b904ee39dc627e28dbd1b713f13f667ec89eca6771cc499d594186766502cd0c40933415536aa689eca8930304a244f399e723cdaa82d0752a094eae16293aaa0a306448284e8d9d1a42e2d0eda1d13e541d683590749f1f04a40228fe8a09b27dc275904cb2633fe493754e9a9d264c28e5d6652d4d4026456895312ce253accdc9f72bee13acccd816b201148e67979238a7e34fc410a5419a2324cfac6cd8d91e5d438e87195c32832161c87195c328320d0c1e589f30166472c4f84f7b9ed63dec7c78fcaad3f27e44dc969eb54b155c1359aa4b31b01440d182df3319438e871945f249a27c4ae197ad031e1be437d96072cf2589c4f8567993ee22b41ec96790c8a27ccb0f981b1d8a58e482c96232a6e4e94aa491091132014432b95a704c248bc80c97d11f7a253c7e192c12f225afc78056798df21cacb3c96392cb2580c9da91f8acf327dcb3c915b1be61be437d96070dea1cac99d8e3f1c265e1a8fcc9f1049a47e2bc3d4bf13e227cc9058d212fb634d499b8c091fe25e1c8bc8c1d17024c5cc7f91fd1b4635c47af911918ae378cc6f9a9d2f3e506cd058d77316e416c3d496cf17295eb6871872b249a570cbd690e30e564934ae194850c8a1eccb0f995d0312693412692bf0faa460cb5389f323d25cfabd6c9f735225eb432287b32b76587ccae8189349a0934b5387d523055eb64fb9a9113e2438c39595c32f5a5a9cb2c9603049a4ed48fc57ad93ee4934cee88ad336627cc87189f127a600ecae183d92f5a40641478289272a093493591f900fe5be28f4cff923d1460eb0f9537274a1974444865b2aae460c4a389532b1254b4a1a956b133a1d82a42c9f1290a438c01d95c3283227ccaff936704c2093491995d120c95eb691797aca90b0624871d24d13d6663cae1872b0f621bd491789f10d9a256487189f300a25214b1389f0a90b27dc4569a9133ba5214ba1880b2cb2587cb018261276a421c1ec9765255a087c972524d93e249344fb89f300a20b24ccb524dab8658bc4fc89f3249a4e144f8858521294e164f9805113e24e1492688ad05921394ae1962f13f227ac3d886cd07b257fc97889bf0dea2564b7d90e31ed655740cf97512e164efc8bf94a72b4e5f2425382612cce5ffc86f52f1ab8658bc4fc89f12bfe4bc47ce9576a49b570cb1789f913e649344f8938505924fbc144995aacf35994b3c595b8b0a656a926c9f113e60b2427295c313d61ec436683d900a2067c4df89590dea438c92697652aba44e47eb975104ce604c253914d22d1604e9c295c32c5e27e4c099972a27327ac3d889590d9a1bd47b588ad2b8626fc02884e504c258cca2c967b1f9568eed1d9252b2e722b4ae1962f13f227ac3d886cd12b21bd4926826700a21394cb991af227242140f99a031f923f5cb854f719ee2493a784c04521b9606e44d86450fa656b4b0f981b1e115e5e4f889eb099a5e5cbd55777aeee27d2b5bd6b730366142ae1d5c32922559475196770fa61ec420a89f90e7240d4adc9302acef27ccb3b95c32922559420a89f90e724f640588417083227acce893d7033e0ffc4fa89972e9a4c0ccc382ab067e09341238ec707de0e22cc3c0b1044a661a9ebd5c3095e5242b3bd4912b86559420a89f90e723a8c4f49303105259da751d5c32922559420c84172cbe09847515565aaca27d49eb949127b2))))) (q (q (q (ReplayFast.packedGroup 6 0x27cc39889f70aba46147fc84eb23ee5d6c155915d067640dc4ac88b7216e6554a6497b10b0e15f42ba850d344e3c5c02496e133be27c2b70c959116e251c37b91492996561c366833b13ee40dcb70953927fa508c9778f2d34221224d0b57b192b263048a488b7299627cc4fb84eb23ee15748ae86cd067661acc4c853b2be63cb4d08854304c65ec2977c43708f65442c6cd5a731b163064f99587318222ecbf0903730d60cec4fb855d259a630445c88bb297627cc27591f72eb6561c2c392ef0aea15f48ae86cd13e20aac2758959067657f491d83d922de3f3cd2f92ed00fe476c83f976d0092677c92e887d07c20dcca168369255a569c0a29238afc35a9c4f88fcf247563064f989f709d647dc2ae958730d60cec966858512b215d42be92ef22ba1b34b0d92532b4e5ec440598c113e26a14b9999adb4be56d2bd8c9f70912561c4ac90372292532c4a39a1723b63f3c7b189f0b42f569c19d8fd31f3245bc4f894c927fa6a147f59a16a85b196cc344edd840e081476e5a5986760f64d139a5b34b250b27bdd13f049a3deac35c207040a27dcc35841d13e66a144f850979fe24e06a0a8c06b3f367e4835586b93e60814103923b13e168fe89f824d347d42d670991c2b15f52e4b5391db315d57e6afc89f0a35327c41ec9a3aa46f151491b50e3833e0684cee559593ea1b340cf81992a665fcc842807f120668eac6cd8d92b2962ee3e887d914095a7eb4f8fc8b50757fc7dd51c193ea22e48e051cda39a44a2c7cd8f9350662eabb1cde328ad44a698e9128ace3485c94a58afa97662bab8dd71b2ce140de4f889f3229202c4130903701225d8c871941513d63a348d485852d5e42d489f986b229250544f98261016227acbb1903701223a348d485852d5e42d4b9e80dd01c64e0477f96ef212e0a44bd8586b93ea1b344d38959115a61accd697e133e15ec62a297b0ad5f0664a998eff054627d4acf88ad2fe546a68a489f31d1a02c4130903701225d8c871941513d63dac77f9a8513ea3f4c15186cd134e2564456959f2e06569c8d497f3129a42d4b57913f30f93dae0cc82052be559ce44587c32ce561f64f599ad23b661f27c8c9eb0f823e447b591a2aec727c44f98e8d13ee13ac13080b107de601481b82ab2b0e02448489a852732430cbb197bcb227644ca81966ab0fb27ac36689a7115a2564c3e50a585224a12871d149282a098405890e3214a067c2c293fd216a50ac89f825129de081ca78852d0a4214ac28a89f3245a4a74ccd88c3280227aca5c86cd132e5ba4cf69067105620a47e696bd33e150064fa94012279666e8a490e30b0a02c4a1594f10a5609844f98521253a01440cf90b504a2666c7f4513d9fd65444146913d01ba038c87954f1a1c645240588261214a1614a158207033e42d44f9922d00a213941288585033e0984058973d29e20fbc070998d2bce45b415184b532820c94794986c9edb3db47b850e3a29250544f590e313ea4f344cb88b7287e22dc4cb9149282a27ac4ac826101624cec398938120c242d48d29a310f2a1bdc37899c933da65544fb94532d2267dca618fc902d646bccd4948d00965e4c20e9506a79b4f34c4789f2a97f5a9ca115061916e06640ce97f32a0e27c44f982a32b3d4f368a4941513d6438c4fa89590d9a378c7098d71172a4f34603906122f2098405894bf192e31b4a689479240e64e4afb915b115a27cc88f938106765cf481b9927229202c41309037012227d4456941513d65fcca9982a32b3e27c2c93d0b501ba038c0728c5734762e046309073307a5f04b608d2b22323cf4c93933f336a161c6d194f7268a35dc96796932b923cdc87597912386382cbe68df335125a44b7959b584c202c40489805067601448ad8e132be60814cda8da3268a4274102911f1ae250cc9678d831aee0e04c41932524754276b4995c91e6e41c4bc891c31c165f346f984eb235e4272a1ecfcf00fe65a4d449a3aabef452413080b113ee27cc02884eb2bee15f42ba833b0aba50f41f7973d333642d406e80e30a12522c1b38f152051643eb4f990eabef27dc4f984eb229209840589aa527020cec2ae82ab287a5cf485a95f301ba038c12895f7333649dc287816b1ef150f60ce819913ee0984058855d2a0e3a5420e82a933b650f42a192c91fd257dc1f9857d28714b260e481cb2591438e13080b1270227cc81b8091352e27c2b4fc3ad0762280a8a4d5c322925a7c87189f5295e45244f9999513d612fc96b84e5347256fab09d34b1aee3cdc9679612a95f4524ae194af1136193cc218ff5101a202cb52888f2fbe27c487189f5272e663ca57539793d6133401d824d272e057ca5093d4b0874524ae194af13e2193c87189f5331e1f4cc2189eb2d6e0934c3f93f713e552beae19149295e5fb44f990e31ebe27d2bf6c9f3311e5fb44f9805113d64524ae1872b2cca26fca5c922f239640e4b048955215a58b48848895113250dca1a809724ce1e147df9889213e4784959890111f65bcab16d22f137e01444068ff51106194cb1695b32a921ffc419885307de025ca1b50ad93e662444f857ed93e627dc27590e313ea0144bf65149a29227ac87189f51ebe27ca8a4d98f22921ce4ae1882321c627d4856943b13e63d1c4fa99a113ea27c416484bd23ea014414a83d92e56560c84b8081245e) (ReplayFast.packedGroup 6 0x265c79695a726c609744f893ab247654cc0b7939b1ed6434493e850d29bd4316bf996f313e257cc40583d924761434a8c939b24fa537aa5ad9552969628687c89f512b21b34ac388ad229263049b181ff2eae158412e833b3142431475e857d22fe61c492995a7124227cccf6958721f227d44ac88ad318207fcc5089f30d9a0cec2b090c522fe494c49098712b4e15f475e936304ba5afc4f883d927563a6491d953302de4e6cd5490d124fa51b2cf6d6f32fe6202c4f883d91d3248eca8c816f273666c493e93c128d943e68a498c126c607fcbab85612b0e43e446189f333da63040ff89f326c6097419d96bf13e26a5ca58923b009254cc97c59edade6202c4f89a9707b20a54a8c58c1ab0e40dca5c98c1118626dc39899ed2b0e6304461833b0a8a56c44f989f11da244ecd4b83d9052a52c40408e9b2bf25464abe95332bae131c265880b072e0e6cb79940f2d7e3cec98459ed93ea1b344ac9a1133da193440486f729fa2544a76950eb183447c6b895872292425c64b89f3318216142c38e131b4654444fa8de322b622b43668959183a34d48da9587229227cca8889f512b263042c288ad1a6a3074366915b1bc6161c6d18e13223e35c484b8c9713e2348490597db266e4464d34917f287e494c62b892135124c8474c94d1309a64e4b7a979f18c2506cc1e933f316e4d14b0951b5b2d227c46908fcf0e5e482cbed923b266e69a488c917f0a0650fc9298c57236a2484990997729a25bd4c9c8c612f3e60f4a0d98b7267e35dc9a292cf2d26572479b90eb2f22470c70597cd1be613ac15590e0b4d335c44f88d212fb634d499b9119223e69a4d2c8df32dea45e4a6899392f3e506c99f934526963cdc87597912386382cbe69693259e35dcc5b952f30795446c6085750afa27cc19d854513e244ecd4b83d9052a012419680372bf255f426393c12a22051493458c1a292561cc6089f5115a3b8c8bb9587318227d44ac88ad0d9a3b8cb769253124250fc19d92cd266a657c6f9915b1bc6452484b8c5726425344636920720de325cc9c932f13e6447c6b89037120234d4c438c1d223227c4690920b31223a64bcf941b1b46613499f96f5268a31849a5983d316e35dc96796932f9a382c89491cd2386381c7098df9033e37a4cf396550c4a624a8bbd7f304c257cacbfc9f12a020f64cbf917720da6a0c7f583e101b64a6a771c9f3040a081c91d89f0a36b1e4430191b4add71f6444e96eab18344344f98edd13e153b648094ecafe7067cbf95961adea6582ac3c9f32b0e6304771899930d627dc81b91490e62648c9bc93d90802107429289f5287e586c8b786cd12b21fbc96c91db1ef54de6c60903732463b8c4f9881726f2161c2be85750a4e5c6c4f894a3116e234480a89f52d4e540c1ec91f6a9473b8c81b98c1102e161c4f899232e36149c2ba857d0b0a27cc4fb855d230a3fe43988999216e5a9ca5192db111a47dc97a537993ee3b8cc359379116e62644fa537993e627dc2ae91851ff2630481b99231dc61cc44cc986b229242dcb539379033e57cc0e69a3513e2669cafa89f52c363a9c7fa5379b18240dcc9189f313ee15748c28ff91dc61cc485b96a713324bd44fb986b313147de74689f709d647dc15595870aba4de423d94171dfe02dcd2f904d006e4a3c94a94431d7e0f841c452f593ea586c3f79422a7034e048354ee393ee1574c3598c106763b8c2c385852ff627d44ac89a70d9a470481b992325ea4f6445d90c529765a9c1ab94c4a5eb63044fa8959134e1b348e090373246476c4fb9197297e508c97a89f11fa21cb485b880b13e63fe4b9982ab1ec666b49384ee3a2925fec4fa89a721263b8cc2b916f2c364b6441b970cb18361ac4fb9149067663049ec8401083e10748b797130a4a144496c89f5132e535c9da957313e15c4e8a489f70aba61ac19d8ebd13e613acc60840113ea2564366841f083a45bc9ec9713089e48a44fb98c122921574c35833b1d7a27cc15584eb080227d44ac86cd083e10748b793d922fe45ac2be95a513ee63049ec8401082a107c20e89f50d9a27cc2ae986b06763af4227916b0afa13ac4ac93c11fda4f041cd839709d627d419d848729d6503cd07807f23513fb685980491fda251c40597e0ab4b5694ad39255091e53ac24493fd2a6601fccfe53fda7fa3cbca6683e1344e56d4ad1804924b948a6929961b091e53ac24495a724520e5c859940f00923cec9e0926ea453569428492d92fd2092c9145713a29227dc2ae986b06763af44f982ab09d6630420089f512b210749ec927102d65c4c785961b2b4e09848955229a452535abf0d73313e144ae275833b2be63cec89585092b493af62ba854323193c2e13089f73182107c20e916f27b210044fa895913e613ac15592712e2661ac19d916b0aea15f48bf816b2256569415584eb00a20fbcc02912d24ba3c2c75e512b89d668ce9e09a3321654c2619d95a52612537ab89c16b299654cc0e4880b34be5c4c8955229a76a6a0abf4c2632fd16a0e7f594cd06d163064fb98c113ea27ccac39a8313e163064fb855d318227ccac391851ff21cc491488b7216e5f82914d8c113e648a439889f70aba46147fc84eb23ee45248ae833b30d640dcbad819f0b0a459497e89592be6150c8eb826304b241ec45b86cd22c66364d08575bb182)) (q (ReplayFast.packedGroup 6 0x3ac4c9196a72be662bc7e9951b13ea3ab420997caabe745248e095872972630481b99232d4e3ac40ff97572a3627d4af98fd31d5a104cbe54ead9d5a27caaf9d1492382561cc6081ff2eae52e481b99232d4e57cca8d89f51d62476c7cb9037318245248e09587297252ecc91966b2d4e161c7fa947723b607fcbab99dd294a27cca8d89f51d1a3ac42b092db10363dac05b905c9ed70f647b552dba06e561c8a491c129726304c9196a723b659ac0ff975733ba52942c394bb13e63a34a8d89f50ac2097496d9913111e3dac11980b7217a3bfc046816f042a511c76c8ed52ce2555a7cbd7dd2f9551de3e094770b9219cc7cb4f6b93e63a340ff856104ba3dac0b796ef03324344a239557242e429404693f0a14b41fc8528fc89ed727cc9b18efea17b3a3412e8233016e3bfc0b796ef21a2511c7e495570522485c85e55f3a2924704ac394b9318240dcc9196a72dd63ac40ff97570ac20974af98f6b03420674848919b231a5e6c55d896722fe27d4d2289f330e21b344ac861b0c221e44c4887ef232e59ccb8694bb1236523c96c92a7241245bc419882d05465eba8e0d8c12b0e47047589096a383561cc609037229227d445686cd134e25648e09923315e43dc308970d29fe067c2c2944ea9ff648ca5c88ad297d425e4f99097033e1614a7f89f0a12f27ccac394b93182452484b9037192e384c69a8edd0b0e15f42ba8da332465bacb53951b1bca27c4690920b1f865f6c7a698af266e3d1440a88c5319a5e845c0888711164e048bc933329a264e4bcf98cb3092447c99f9345305a3794a1996932b923cdc87597912386382cbe697fb1be53f0e7e197fb1be561267018e053092126c7ee95ce9f8727cc90591492b0e630476e8587206e648ca5c96a72a363794b758da30aea15f469a8e13212e325c7e18f45102a2314c6697a11702221c4458d21235a5f6c88f8c1d266e67e48bc94d132725e7cc659333267e4d149a58f3721d65e448e18e0b2f9a5a4cc1694329f8745244f9958731823b742c39037324652e4b53951b1bca5bac6d185750afa34d47099097192e52ec8ed966b1fea677444d889712b6360c88f91ad1f864cf49a2934b1e6e43acbc891c31c165f34b499433183a4cccb7a94670162452484b98052dea3d4ccbb582d9b06226c31289bf2b021ffc4198852a66734849058d3522f25344c9c979f266662dcc1e8c5718c165de7ed99769ea740dc8a48f530c224e045c0888d0f821724c164fc3a4163484bed933731965e7cc9c94d118ae4c828d6ce031c0a44748d69849124a012419680371fba1f447e18f31225d546e45686cd134e2564a1187ef11f25bcc40a88ff2579573ea80919d2b0a44bcae7951b07c2483276ec9f113e63b747469017016e59a4886501793e63b7474690169dbb3b744f85017867648dcbcd83d90a8a0cec03f901706fa6712c60d58722920cecc6093d9273209740ff85612eae4d8c75e85252be606840ce9533271a3f4c4fa980d0d9a2564bf992532692240447e9727260252d275ed149067663049cc936303fe5d5c709856104ba561c84b8ebd13e63eec4fa8de322b63074ab985870afa14246d189f107b2696474696f522f23bf44f881ff2eae4d8c4f98e8d2d5d3bf677e8d7113e23484bed8d3513e6482c99b911926c63a34ced8df3223e325c9e0946f2b7a301c62b945118c264e4bcf941b267e4d149a58f3721d65e448e18e0b2f9a5a4c9678d77316e507498b8b81016203a48634efdb36205bc0b48fc521863bf4a8c94deaae7561c8a4939926c607fcbab825d13e657cc0ce96af13e13eee4f9841308223eec4f85399b1824f6419d958729724e64295851f0a4a14444f8957300fe27cc746938d22da27d4b66c95932aa5ba29ccd8c127b20cec88f8d712b0e452484b8c9713e634d49cc89f51bc6456c366895913e23484905989107b25f6c99b8da322325b342c285091c26696460e96f522f25344c9c979f28364cfc9a2943d1ae24b3c6bb98b7307a315c630543dad26572479b90eb2f22470c70597cd1be6107ca1e8f62ad9b35c44f88d212fb634d44f9920b266e44648a498911b460f64746939913ea2564366958722b6378cc6093d90676447c84b8c972d9a45fc28785050a7e150cc38943f24a6315cbf495a712424c8474c94d1309a64e4bcf941b267e4d14838850f2126107c8b79594a0e337cc9a59071033e488ccbf5071a2b6384c79b8c1d20e25bd4a1756cda29227cc4f898911b46482c74693991bc627d4c60833b2b0e425cb668423084a474c976918cad9b27c4d2c8d711a425f6c69a93372232456c19d911f192e384cb668d211a6a447c6b88c97040e676c62b8df326425344c9c979f28364cfc9a2934b1e6e41c4bc891c31c165f34b4992cf1aee62dc60e9960ad9b5b346f98c1d2dea45e4a6899392f3e506c99f934526963cdc83897912386382c62b97cd18c25a4cc1e98e5259d50bebc88c61238660f470598b7285e5f32bf4c4f12fd15656284850f13ea1b349ec9587206e56548b552ed87b245bcd4292ed00fe0df41b3539993e6630420984111f7627c2c02d6f528fa0984c02516b93ea4f6419d916b2732494c9768909120e025ccf358c1ab0e4524c60825d03fe5d5c9b190f913ea22b436698a1132e3cb4ad389f3218a628487c89f5229263040ff89f30d9a) (q (ReplayFast.packedGroup 6 0x15142669777304e4212a81c5872d4e2034b3695031f8e1fbcbb9963ca03b27ccaff89ed2066551c130818909d601441a480c1252e5534c5c90b120fe0a3c14f901d03be4a0cd1083e51ff9579632195e4a7ff4ffc4f44fdb93ee27c4b1389ecb41b570c4f64f099e1227b2c87c28f321d59fe4f587c12cfd4ffe2e493fea9d353a44f6597b818a65eabbdc3d12ef5551e4f681892466597caa3567f8dee59faa20d441341954a63069528a14f429c7ed98f8a823186ca08539f8676081c8e9966905464e7aad6d61f2b5a3d2cb0f86452b5a3d148274fd59faa504c4fb89bf13da0624130993b03c25afccd88ff90f061874af758c99be663246fa56e5819619148a7576393d218e4a56866f0cf253caa19cd83223e50cab2dd65b2ec54dc66c19370ac1f583ccab575393da099cba98118b19327b4028826107de0624aa6903331925b92cf1cb7f262e517c64b99e32f8169961309a64b33327e44cb9998a823183434594109e6b1cc44db8f3527d53f9e62b9450a06706248195073acbe0984a0254739b06447ca3955ada0b256b2b8ac33b0aba27b402882612e2a571a967d11f259d429e6038b7f13d2429c8394f0983c23c22ca2d9452041525e0c482c7009e033ca4b519da33a641c19680391fcd46767018e05233a641c24d81373509516ea2d983eb34f1614cd35a73b4e627d2a95c29d2a553afe75f8ec1023169ced39829306d53c967928f0d24353ae67e48eb92161471e77f96d384c20304b6959a78812669ac4dc0c53135439e32190e6b4b7696c7c291c6ae470324b915a858272280a873c63f21cd41ce8d99072acb743bcb2d5587ab0e27e4d4288c3340227cc7af9148b40327d44cb9a00b50b27cc4fb958713f21cc4d42839d298227d44cb88b7314a5d34baa95c6a98327cc7af9148b50b45244f989f7350a27d4ac389f9116e1cc4c5289972e9a5d54a6089f709d60624d315a8593e63d7c8a45a2d84c268b2819c1e104c240cacd7c9f9116e66ba8a4d149350a536c9ec958713f2266439889b7290d4526d4289eb2b0e452440491b6a2936a14a6d93d913d6561c4fc914913e669ec9b189f11d1a3abc257950b243e53bc8914eafab0e27e4d4294db27b23abcac389f9350a536c9ec8f03067e26dcbb74f039e06301c7f889f118ae4c848a489f31d1a536cd3d936327b637cca659587350a27e44f596a31b06447c6b8971d241634d499b9119267a4f6460e8e132b62368c1ec994f1a42097464b94611dca54648a391c32b0e27e4a6d9a8527b2265cd0051c39bca4d149a5935321d65a6c8e18e0b2f9a5a4ca19941b2f3e64e4a288731136e5bd4d47976f333e51f2757c9f5132e6802772d3d92de65afc4fc994f2d46430c7738ee51d5e4084189830f2f6a1cc44db91b7216666bcd4786f71dee5ff493f4f0393e2536cd3d936313d64f64b7995331e06567aa65d1492b0e27acd3d825d29b64f64a659a7b13d6536c9ec96f32d7e09744f9958b350a27c41ec958713f2653c9b1988f0e6226dca5c9a01236e5dbcb88970f2b421bdc32699552ffa57e47f2929335524f040b48ea924de601c8b054cb93ea2564cd794cb34f9601eaa59806ab63561c4fc9a8529b64f64ad889f334f627c41ec8eab350a27aca6d93d9297a5bccb5f80bf13e25d2c2c085792b0e27e4d2b833707b209744db94b9340246dcbb7955f2b421bdccaa839b35524f04d2991612e8e087492f9500ab6327d44cb9a00b4f7447c4f98d71350a536c9ec8c071fe227acac389f92292325c39889b734f65c4492089f51bca45fcad896a3236e360c7e686f72ffa27c4690971d2416653c1ec955f2bf2518462b807f228e51f4990987927b653447098df3327234d460e953f2f3e5bd488c941b18c24cf4a19983d268e62dcc31512393ea1b344cb895924a6448c7965a85b50a27d4b48958713f2205cb62569193ee5a44d42958713f227d44cb89eb0d9a3cb4a6d93d92a7a3e644ac90452d5a1fe49ae935b13e20f644f98e8d13ee1cc4d3082ab23564cd419f95a724a620aca1191db0962106425184172f925a64d1f8f9112a24944aa7928b22de01fc9708fab1f661eec7ec9a12b50b561c4fc9a8529b64f6439890bab50b27c4ac394db27b227e439889f7080610144f989eb1d1a6a14ca783d92f0201fca459461085a5bfcb78816b2bf25db2a11c9f9284666becd986f713f2265ccd986f1335d536ea6d89f5230a5eda891c9f9224642a47cc882b11fa24148ed90b733154616ac389f9116e265cd0057b793d6536c4fa86cd2b0e27e44cb8959116e494c8228f2d2f6e3e6441591db0e6268fc4fb974d1f22208c19f95a713e60aac27591852e2e49d4b978171335e65542488fcd293645bc7e2807f203e518abdbd4db2b0e27e44fa8997116e54f2a6dd4db2f6e561c75889f8af6f536c4f589f32f6e48ec4f857b7ab0e536c4fc88c3136e5dba91dd58713f20cfc1ec994f24760b2425e97b7338548eeac389f9067e0f64ca788c324763f44caa94a52bf2670abdbc32d2f6d670e4fc88c30e6226dcd3d970f3385508e39e9422a9b727c4b1389f69d570cdca30523384c248ca91dd58713f227cc91d807f1d561cc4a6d594fab4e0a544fa86cd132e653ab51c9f91046230cb515415ad3643aaac3d1492b0e50544f5558793e2561ca5c9149238207fcbab98c1206e) (ReplayFast.packedGroup 6 0x30747a78d711b4667e4aec9179265a34d4b138df3204a2dfc98f8c1d33f245e47f39938a04b4094c439983268a5724b49943328363484bcf53fbad7e592aa08c33b13d218e44f8941127f60e7c9be957ca46f4c6491b59e993e227accf493651bca27cc69a98231fb627e475889e9118626dc3989811247a5c3c64b89ed28be2dfc604906b263e45e460e931731fe64e488f8d831ae24cb49979887330606249058639240e47b46d193451a425e7ca0d94332d264d3cb2a8d8731ce51a4bc18c572e09608e4f889eb13e6609c1f7936533d2133414a89e90c720cec2a294b126325ddcc84965f2bba02449da89ed04c201448a78125227e1a4cc1190a134e229949be97e4a6cb67a45bf931f181241ac8bc932d13d6481c64b8fdb13e2666419d975913da09840c4945f26ca27cc69a8f3907de014460e931731fe64e499798871fea27ac4f6945f16fe3024835931f22f23f6ccf489f133323ce44f983ef183a4c5cc7f932d192e64e499798871be6482c69a818926ca368c13084cd052a447c6c192071016634469091312f3e31b499e98d72f0651a4b0194332d263fccb2d89eb13e2133414a880b31a220247ed9999304e52c48e98189067626dcb7490cf10ce3f4436e97631dfe597cd3792972f2d596eb2d96551b0e6484cf198849feb548c7fa96bf2b3e64ec8b990b11e760a748598fc903be078cb50854f307e5404bbd4ff596fe3024835931f22f263fcc9c8df313e2482c6d1833b1fb622b414a89e90c72447c6c1894f1a42237cbcf9957267a409cab08c6d31ae5e0ca34960328665a4c7f9965b2caa361cc738d711fea3caccef55239fb666644f898272962474c02883ef031209842a29759067622b475889b72a465afcacf993b22e642c414e90b33202077c0f1945aaa470cec4a788df32ae4abc7fc99372a46501428d95aab35f50cccd759e99fb627d4ccc8de316fe4c7c604906b22f24cb44f5911f1b06325c4f899e9339a35c44f98d3524165c8c6d18f391be627b4a2f8c1d262e63fcc9c932f310e660c9a295c92d2650cca0d8d212f3d3ce62ae8f38a6cb09842c380c926ca5224cb282052a2d3ce64f9975906764c2c79c99f6b39b3f6c4fa9999115a5bac4f4863913e2184c44689a7339a27d44d3992313d222343098fdb333222b4b75863913e25a9c4f9989f0d8a5c8c49b9703258a465c41896a9112e5aaace6c9f32e463fd443d88970cf627b441899cd295a44fc3e39a6f2d524c1acf4cfdb13ea66646f18b7f263e30248359179265a27ac88f8d83240e325c4f88eb11ae227b460e945f262e63fcc9c932f33d237cc4f9920b2e46368c69a98871a42660cbcf9345283650ccb4997cd26e659546c398e728d26a84bc159e993da589c4f85aa1a8be315cb8253a1913627a431c89f106920cfc84290c32d6a4e82b6ed6dd295947b64f889eb099a0a541e382c723da21a4d5099e8a7ff3f6ca5c89e90c7222349ff98cca65750cc99554e9a63e53a48bc98ff204641d2b6ac9e90f82491c36689591fb622b4b758639111a269cc9191fd2daa4f84a864f4f93ea1b344f487c10c723f6c7a78f510b961a34883909b11124df49da9a3b1232246c88598bb286a450cb9d54bf915a52e4a5f55d993ea3f6c4f48731132e5764a875aa1a27e6a82792d0c31e49632ea0d98cb268a639ca0c92cf1b0e5614b49945d1df14caeb49932ab35f5a4cae45a1193f2230c4fa8959132e6844cd789f9118627d44ac9a110e761cf4caa996911fa5dbacd7d9af24825c2448286f1217d4e3e2659284ae9752c419d85872e964e3cb4155c993ea378c8ad95c926575f3479b93412f2243aa9b9c9f51bc6456c9b9534fa69e4cac6f990b921de5052946c25f31364a32a39cde513ea447c6c1947326394a360ff966925195f2e9ec88c313f207fcbe55353836a508277cd6552cb7596c77c89f4a69f65249a7935321d65a6c9a096372169572e9a094332b953be66f28ef8ae7b161caf0518793da09844f896f313e65afc8c3901b2b3e5b4cb9e808b053a54cc8b98eb8a96310441a794b0ae435f34ae49414a3fb3f6ca5c89e9111a420c9ff966aa63b361c98e5319840a081c77f531dacaa3be699590b91e6e3be48755415a6a64d04a0a4ef9af224d0485a90ef1be6515a9b9d4571c0e63c29b6d46928314dc688f965528ae360c6b89371343a4db49b994331df25f34c78d34f216a63c2a0cd08f31ce5064967931ca48f268c92358f1b1e24c648755419a23e5062b01d04b211e34d4a34531da68a5a4c98e565bb2924d3c79b90eb2f224d04b2d90b4a63b5f34ae4931d2682580a792d1091e4948ce4f68199246567e698f99f913d942d670690b4a63b382c98e53419c1642d279ecd2b1e7963c670998f09e6f384c79b53539c264d4a98cce132631632ec659340a67b632c99e5075a0ea47f2c7fd8ff23f96486c908d78b46768cc4f650e790ea439a91bd23713f15916b2297209d973b2cd064f398afa3ce2a94d52913dd5c8e2c397229d2b3a54a2451ffa9d230748ff957913da637c8119504b21327d4c1384cd2eee3f1279cc2651e7140ce81989ecb3ef27ccc1395ff33ee6424ae383ef055658747e2839d072e0e6cbf3907f1f925754023803924d2497409b920eb54b27cc985975913da6a9480e5547abfe551a923c89112ae491abb9c9f5052a)))) (q (q (ReplayFast.packedGroup 6 0x5b4c1518fc52a6647ccb6d8ee7253d6216c429920ad9b27ccc7f99e9172a481c64b89f116fe5b34bc189ed183a5b4ca5896cd13e667a44f696d3192e481cbc18b9518ae2dfc60e99f913da0fbc19d89e9281a47fc6368bab17523ba47c2978b340a5584b9286a12a66409c9fd54b193ea0a542a294b13212301c98b8c5731bb2dfc60e99f913d247fcc6e9704a7f74fec8b956cd93e60ceccf48b95240e325c62b96cd1eaa27d44f682612da63bfcc4d8c572d9a3d544f98de513e25c8c6d18d83192e2dfc98f9321183a67e4993945132725b04905911f1a6a3ccc99e934531d6423ca199473310a64827aad6cd16fe4c7c62b932113e227ccb918da324160cec4f498ff33d22e5488f8d83240e325c7ed915b1eaa27b460e8d7104c25b4ccfc932728a264e4b609983335e5fec6f98eff1a6a6874a1996931fe64d2c79b90eb2f224d04ca496551b0e639cc4d98eab35f447c6c198ff13d23d546b88c9716fe4c7c62b9321183a67e4993945132725b04cc189ed2d9a27c44f997231b46378c9a299aeb1375f048538c6d0ac2626c82e4effaff60cec7ed89f1099a609c82e96691dfe4cd4828815d2b9166be7ed89f11a6a589cd0e8df3335d5b3662b89f113e65c8c6d183ef06763f6cc7f94b933d22e549038c971d62653c69a96cd13ea37942a294b120d63f3c06096a7230d41aec8489ed04c20144b139533339e37cc8358c6d012a1584c4d928d2b3a634c2be8575278205bccd8506b9ae22dfc98f9321180e41aca289939343a50ccb4997cd183a447c6c189f124164c9c99b9983268a429cbe098eb31ce361cb2a937128ae696cbf598f0ad9b52e4b6650a7983a2dfc6039317214e27b2c7fd9e9172a481c64b8fdb16fe27ac604906b31fe27e44618731136e48f44f983ef18ae6324bc19505281a54247c28c6d04be54ac9248fc8b19327c44f589f307de63fc4fc8fdb136e230c398923d333227d4b87829530223ac46b88de516fe4c7c604906b22f267a488f8d83192e27a4993945132725b04cc189ed319201440c499cf2b0a34d479994f928664d1cb9096931b46439c8f6558593d627c42668fdb13d25614c83860d0f2200e40f09343227e3df2c7fd9e9240e325c4f998ff2f06315c4f583ef06762dfc604906b172a5414a068f8518da097c2b0924931ed63fe4f889eb13e6609cc7f833b33d23f6c79c8295099a52c42a297fb13da0984b6991c7321259a482e905102ba22b499a95c99ff26a7cb0792af204e567a79ccc9716fe4c7c604906b22f2315c993945132725b044f889f32e46368c90598ff13d6447c6c18fdb1bc634d479c8f331be64cf49a295c92d2650cc8478d2128d163fe4f889eb33d227ccc1398ff052a13342a2932f13e2609ccf48fdb2dd220ac4f69715238e6194a91532faeee471c4f658ff992e27ac7ed89ed28be2dfc604906b263e45e460e931731fe64e4996932f13e60cecc648de313e25c8c6d1920b1d6235c488f8d83240e6a84bc196c133064d1469a9a1d28665a4cbe693732caa361cc738d2128d148de4fc833b304e659491b59e993e227cccf496d5219e27e4b918da32ff637cc2a294b1067634d414a920b13d21f0431c911f1b06481c64b8fdb16fe4c7c9ff8d7128224aac45697cb1bca31b483794c716fe4c7c9038fdb2daa4aacbe58c6d20de22b46f289e933d21f044f990cf13f227c4b9193ff282235c46d197fb1be61514a588d35052a482ca5c8639223e360c64b96a71a423f3cc20860720d264244339861266e301c88e998320d64d148bc997d269664e479b979f21d6506cae554c7a33244d47e786073212531c6908c0726fa41a48359775266e45e4cbe9585330664e49a2979f2696506c99555cbab965e42955c9e933d21f044f996d5219e27e44f8972327fe50446b88da32ff637cc2a294b1067634d49058d83240e325c7ed8b7f263e4aacb5f901b13da3074cfc91791e763f6c4f6826113e2567c14e96bf07de52e44f4863910165a9cb998fcf3082187c303953310ce5b6c8b9964d1ff25c94c808679266a53ca79dcf3b031206840cc819d2a66301ccd9965f26324a5c98b8de518ae5ce469098ff264e5c14c9c93372f065e7ca3498ca9e7727b41308f3b0a8a27c4b91833b052a27a431c917321623a949da94c726fa55f4b0c90b334663ad49c752ab93d267a43e089f32daa433c4fc89f12e464ffca088d711b465fec6f9854529620cec69a829507de482c7ed94b90c72447c6c18c9716fe4c7cb79880b1012201cb538d2131023f3cc20861f0c0e219cb2692ab30c21a443498679223a3c14cf489f32daa433c4fc833b2ff60fbc4f487c11fb65bac4f88959248e592c4f6894d204e1c04ab090cb27920cbc7f094349e0b3794c848c0720d645e49969069266e660c9a2934b1e6e43acbc893412f9a5a4ca19941b2f3e64e4cbe825f012a158482e80c51e093a962a2833b1d4a56f41eb9a32a98f593433d887ca19f27c47ed94b92dd627a431c88c30e6226dca7098112e1e5a9c4f696f304c20144b5f8967233246dc86797231fb626dc39889e9298e58347d389930cf61a2434191e5286a5cec38f99310f1546664f487c10c7246642e486752db93d3ecb29908adab27c44f9920b13d267a43e08fdb2dd6447c6c18c9716fe4c7c4fa8de3342222b44ac86cd2daa491c19d972313da) (q (ReplayFast.packedGroup 6 0x4b4c1bf836ab06b3f6ccf489e9240e27acb0f94b92d4e5bca7e8c207018208ea903cfdb33d25a8c99d89f50a8a27c414a89e92c3e1334bbb920727b2231c89a96a721063f3484289f32e465e8e9d2888d26fa5e8a903c9f1267627d414a8fdb33d25a8c2a284cd2eee27b40c497d704c227a4b0f89bf240e27ccb9198272ee601447e898351fb667a44f4961f13da4cec4f889f5052a5f5c26696a30a8a27ccc1397731fa25c8cbbb88232c1a226c8e35835b06a409cb4382070182431cb7992af13ea27b44f89759052a15142669777304e409cb43820701825dcc94b826132ca15f48ce8c570312431c02897231bca307478499932ee234d464b8b7f263e67e48bc94513272517c60493172e0a5e0c79989f124164c9c99b8295107e30246d189f1241637cc4f4960d2902442444d8d71276e506463699e331d55dc6c9d977121614abe9578ff90dba408486e9083035e64d49d2583593da01444f897732e4627d40c4975904c227a47ed89bf306a190c2a289f1052a4e94446937d27626152784c9f51e124374c5481a9284161564f698352562190c7fc93a5204243749be84f130a93f460c489f52d4626fc40588092d4e3f44be7966b0dba081c06092972f2e5e3c86398a926a55f5e7ed99e92d4627a4b0f97d713d652e4b53954b118a5bcaaa5c9e933d2587c7ed96a326765f5c4f594b92d4e1f044fa84010a8a27c414a89ed04c2476cb358fcd0b925794b37954b08aa115c229902103324214b6c92d2afaf57fc4f9533b93da30747ed99e92d4627a4b0f89bf192e27c4456933b2fae27ac603967f0f8252e4b3592472d4e581c69087ff26365604b1f8d712a3a27ccb91993d13e2589c4f6593db27a46cc6f98da313e23f6c4f9920b16fe4c7ccfc9179265a41a469a933712d24c5c4ac88ad22b609844f490e32c1a5b6c44d88951ff22e5495a94e912362394c9c964f1bc65e7ccfd936caa3b27a4cf4961f1fb65f5c4f5967f2cd625648a84f6d93d63db4a8e85cb25415f5ecf4933b2fae6a7c7ed88ad13da09844df8821100e1ffcac088e52ff6583ad4fd7d713da0624cf4933b1fb622b4b5189f1353e5afcc9d89f3304e3b9c5298eff1d260d24acf4ee79fb667a4b5189f313e2609c4f68261244a4ceccb28ee6b53f3f6ccf496a32fae15144f8829513da0624bac88ad04c227a4b0f89bf353e161c2be90c313e6609ca8189f11fb667a44f4961f2fae6a7c86189f3304e5a8c52989bf10125a9c7e8936b069203044719729276a5772a81c94f11be4dac957950321063fe49d28f0920a266c49be908503ba077c0f193b12d3e0daa77fc2611dfd430e7ed99e92d4657fc4f95a9f93e25f5c14a99e926763f6c45689ed04c25a8c4f4961f137e6594bfd89f3304e59a47e89a9f218642147e294272c1e237c4a75a9f93e213347ed815d20a26a7ca6a5687acd2430cb434fd1acd2202c40496a7306a3f448139687a10a5a1abebcde333d24cec7ed88ad22b62dfc98f8c1d33f245e44f682612d4626fc9038c9713e227a462b9451264e64e44f9920b2e46368caff8df32fae208440387ff26365604b1f8d21327a583c6b888db2a7e46cca5f966d113634d45ca979f23fe642aa5fcfdb33d25a8c4f989f113da609c99d826132ca52fc7739224a97f3f6c456894eafaf3f6ccf496a31bc627ccaff8df313e25c8c4f698272416325c5bf931f183a67e48bc8c5728a264e4993818928be4cec8ad89e92c3e481cbeb8a53297e302498b97052f065b0482596bf327634d4799990d1fa24214acf590d9b46540c6b8990d2831412e64b8b7f263e3074cfc917918ae5144c9c9327240e27b4a2f8fdb13d267a4b0f94bf18124c5cb8297832d825a8c4f995ff1be627c4b918da324164cec8ad8d212096551c36e8d3528d250646b898db0c26269cc949080aa8f325c9038c5716fe3074cfc89ed28be3f6c4f499e92c3e52fc60493172e0a5e0c98f917928a264e499396c12d4e34d4aa357d79fb667a4b5189f313e227b4c13933b04c26594beb8ee724495f5e7ed99e92d4627b413099651bc627ccaff89f1304e325c5bf931f183a67e48bc8c5728a264e4993945f13d2587c90397d71a6a621cc9791db18124c5cb8297832a8d642ec859418ab3f5afc4f8959f05460a74c5c8fc49dcf27c4acf82a3070a474c7e28ee72221551e64b8b7f263e3074cfc917918ae5144c9c8f331fb667a4b5189f32bfe37cc4f897231b46482c99d915b13d23484a3494191ae2184c44689a732524e92bebcdf313e23f6ccf496a32e46368c4f680512416325c5bf931f183a67e48bc945132724c9c99d915b13d2587c4df920710162024b538d21297e34d4c4398351fa25e7c60490271f8a4c5c14497052f0651a4a0c8d71107e0fbcbeb55ff93da01444f8982703125d641308fdb261657fc91995472a9a40cc81f8fad225a41ccb2f9085252e3f2422b81df03c615f4c8759e99fb627c44f499e931fe684462b8fdb2d9a22b46f289f113e65c8c6d18d83192e27d4be58b7f263e3074cfc917929a264e4a3c920733d22e54c7f93d92756151414a89ed2da66424603931731ba5e0cb60920b223e31b485397c11e7a4cf49a288c31a6a63ac8479433310a51cad08c9f9333246dcd0888c30e6226dcca78fcd10121bdcaf293492e1e27ccb7989ed2a964f4cb5f959f04c2) (ReplayFast.packedGroup 6 0x50944b3998ab487264cd2158a993ea0a54c548e99353249fac27c19f309d3fe6cf489f113da3fe4cd389f29ff367a44f789ed13ea3fe40cf89f312b20fbc02884e513e209844f487c12b8653bca94996f040e081484c997b06763dbc8bf910f2fde474caf482ed05e25dd4acd4f6f9fb627d445689ef0d9a27a43e08f6f33d1570ecbd8ff913de27d436689e90f8267a44f695c3033e16147ed82611fa250ac062916d2dda61a430689f312b222b47b7d43f1ede3db4adb543f9fb627d445689ef0d9a27a4c34943f24a618349de597b93de67a44f695c30b0a27c4cbd8f1313e53fe64f889eb13da67a44f795c30b0a65ec78989f2b2f767a421284230b0a27c4cbd9a1ab3d367a44f75957b2ae4ad47fc96dab3d33f6c4f499e92676491c4fa872b2c3e27b47659777331e1bd4a5097612a2a5794b3591351fa6461abbbd9e92676491c76589e913da587c4fa8fdb2d4619144f889eb099a06244f982950a8a5ddcc0c86f90df641647e996232c0e27a44f6872b1fb65a8c32289f12ace57ac9d09497058e4e7cb5a974aac47098402896231fa627c4c0f908b078e489c1f58fc527224aa2b11d3a52c464df488497f9006642147e28ebf23e1606699d8fdb2d46491c4fa854513e20a544f589f313d267a439589ed0312133476586450f666064ad691d7304e0144b919773274a5e8c9be84112fba59a4d4997f923a65afc85898b9035669caad6c9f113d627cccf4933b248e3b2c4f48645111a4e9416395ad2c5244243d98613260a27b40c489f5099a48bcd16915f25fe5e5a765c9e913da587c7ed89bf13ea5a8c4f8880b1012201cb5389f32cd644d47659645245e1b744f591d72ad613340c49389304e014414a85452ef2477cbb99421082259a477b91d3252e41fcb8090072f1d559eab39850a72327a43d989f10c264c14bfcc295099a5fe49c8524793d267a43d992471fb6191499d89ed13e61cacb0f9a912d4e40240289207274a2224c9786fb2bd6588c8848899288227a44f699e90e564cec130961f1fb66a449038645325e1becb11910920b21ffcaf588ad2d4e55244f98051301e27ac0c489bf3452583c46d922f22a25afcba95441a45e1e84a20592f93d24cecb0f8fdb33d26a44b538645240e4e9444489f313da014439588ad301e27ac0c49009137e1ecc92396a313e20984c979a4d30326694bac896927e62814d3a8ff9133a4accb6192b5354a4c2c2be901ca40f27cc99d8fdb2d465c8c4f8533bb3d2570c4f659e99fb667a4b51833b33d23f6c4df96a32676481cc40960d1fb627c44f48821100e59b488499e111363f4caff89eb157627ccb9189f50a8a0a547a280cb230d3d164f488071e8a3d2cb9e960526fa0dec1b5560d93d267a47ed96a32676481cc408821100e27c44f9972313ea151414a89ed2c1a226c80d8199033a471a80dcfdb13e2208440389e92c1a4424cf0889b13e6406cb5f89ed04c25a8c8d78fd12bc2032cd328fe92ada3c92af0c80713d23d147a595e12c0a4df41bd836a9e4b081479255ff93e227ccb91901b2d7e27d42a2829513da09844f481892bfe64ec7a791af216259b4bef8261244a3fe44f889f5052a1514266977713e65dcc80d910911366784ce79027272a4ae414c97012cbe06a48a7588193e23f6ccf496a3240e27ccb91901b12d25afc99d89f50a8a0a544f6826113d2587c4df98810f8252e48ed966b0b925a9c8418fcd2a6e567c8cc8349067e0d1c84296691d8a54cc91991f32cde5b6c85891df1ff24f4c265918122823f8c49292b9204e6784c3d9660a33327c47ed99e92d464cecc4089e92c3e59ac7e694b92d4e27cc4fa854513da4664cee8199238d67767ed9207310227a4cf4961f2d4667744f8933b2d7e406c4f685750afa47f44fa94b92d4e27ccb919083274a4df414a854506d609848d79a32acc30f94b3059dd93d23f6ccf496a3240e27ccb0f988129725a9c841933b13ea1514b3591992d7e406c7e691fd13e2476cb9189f50a8a0a544f68fdb33ba4e949e9937d27620dac9428199238d4a164fa8545052a27b413091af21623f4483f9669250a3ad4aa956ddadba27a2acfc9f513da09840c484cd216206b40d891df229e0304b34588193e23f6ccf496a3240e27ccb5f933b13ea151414a89ed13d60624266993b304e5dccbbb988114a6567ac40c9ed13d63f6cb5189f32bfe5afc0c4993b04c2406c85889e92c3e620475889f1246e27d2befc9f513e2133480d89e9111a2034bef887b1106032cb72910903526784ab6990528413ac67ed8261244a3fe44f889f32d465dcc4fa84cd2e46406c2a28295137e27a4758882307de5834cf0889b204e673c95c939531e60a642928f4eb10327c44fa829513d61514266977713da0984b5f8fdb2036062485889f32ee6609cc9d8abb10162024b53893931025aec8ef84112cd2474cb2f9297229e06bcbcb52079fb6481c40388c52fae5bcc4f556b5a38e0dfc44d96b52af95f5e4f68fdb33d25a8c9038fd3267627d40c489bf118a5f5c3ff92b11ff264dc8a7913f0db64adc41088072b023e947a28f4b13d25bcc8a8894533723ebc37f91c526aa4d5c8a9904720923edc3099194a40f27a4cf48fdb240e27aca5c90832c3e5a9c4f896a313e65c8cc1a91fd274a0cec9be8fdb11864f64cf496a3267627d42a289f1052a))) (q (ReplayFast.packedGroup 4 0x5274d4a929913de27d478999e908461094b2f89ed2c5e07fcc2789f300a213940cf825f2b6e6794aa181af2d194a664f597c312b256dca059298ad1b67a44f684e5033e597c0ff89f105925a34ce990851d2a62e47bf835b2ec93c4e4f889f31ff227a44f7961f1fb626fccf482c913ea22b44f6819f09ca3c4c13084b52b6e27acb3f97350f825f0ca5c966b2c0e502cb5387ff257a50fc470915d32ad57beaf78fcb127a5162a05c9eb0b96502ad0dc9ed33d21094211841527b23fe47ed89bf13d2686ca15804b29de54a4b2593bf2d7e6512b17cff933d23f6cb17852b28553fe67ed8ff913f226dc4f899e913e60b244f6805107de27bc398819f04c266644fa829511865f8cc08970f2af646c44f78fdb1ff267a44f983ef13e20b24ccc89f513f226dc4f6873109ca12f4461970f24da409c028826134fe6a2c95a98112ede5f8c14a973313d2609cc548e9f1fae0e74ce797b32eea61d431c8f35124e4df403e917d1f9652b42e2941eaaf727acabd94e1339d46c64f789f31ff227e4cf483ef13e20b244f68fdb09ca230c39889b73022067cb9991b122e6084cc7b57e393de3f6c7fc89f9136e1cc4bf154e193d21f047ed8ff9333227d44fc94e10e6226dc31c88c3348646dcb7594b90dee42bcb8798110b925b74348868f220a) (q (ReplayFast.packedGroup 3 0x3fe4cf48fdb13de3c4c2c296a29e273f6c78989ef2d463fe2789d9e91e2627c44f999a713d93c4e4f78ff933d227c44f489f513e63c4c21184252c3e597ca4e89eb0f825f0c4f6819f09ca098402889592c6656dca058ff91fb626fc9ec99e9082a59ec4f789e913d61f04b3f95ef29723f1cd4a87ff34355276a4e99e91e26108c212965f13e227ccb918ff913d227bcb0f8fdb137e10549ec82c913ea130c0ca982722da474c84289ed09ca0984d32942b2c661cacd4896a72cf63f549d298b926fa64aaa4ed9e91e26108c212965f1ff23f6c4df841527b227cc4fa89ef13e227a40ff825f2c6659ec4f6819f2856) (ReplayFast.packedGroup 0 0x13de3fe4ac389ec9ff3)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800500000804000000000000000000000a000000810000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800500000804000000000000000000000a000000810000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800500000804000000000000000000000a000000810000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 59, 85, 87, 174, 183, 204, 206, 219, 235, 250] 0x40008000800500000804000000000000000000000a000000810000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
