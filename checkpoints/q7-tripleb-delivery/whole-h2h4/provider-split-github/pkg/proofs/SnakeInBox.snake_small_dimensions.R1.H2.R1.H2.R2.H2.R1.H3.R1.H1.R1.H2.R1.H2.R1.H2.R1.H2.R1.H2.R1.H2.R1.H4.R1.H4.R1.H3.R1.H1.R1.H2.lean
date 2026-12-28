import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19e334658c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a626c49883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b899)) (.fork (leaf 0xea1cc31853) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc598a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e234467891)) (.fork (leaf 0x1d21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15629c51883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f44087d)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe61ac31843) (leaf 0xcd593242))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17627c4d893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xea1941a825)) (.fork (leaf 0x1822e45b839) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22e454889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1962ac45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1f63cc6d8d3)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d633c6584b)) (.fork (leaf 0x1021842e821) (leaf 0x11f88e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f636c6585b)) (.fork (leaf 0xf21d439865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2dc59837) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1161a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0x18624c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17e2ec5b8b3)) (leaf 0x37c3f8600bf1742d85703e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ca1d432845) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021e43a859) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba15426845)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1be35c698c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x85)) (.fork (leaf 0x1622b454831) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1da3ac7186b)) (.fork (leaf 0x12223c46889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb5563234)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b63346588b)) (.fork (leaf 0xfe17c2781f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61cc29833) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1322240c809)) (.fork (leaf 0x17a2d459835) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e234466851)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021fc3b83f) (leaf 0x110619430))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2ec4f89b)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ca19431825) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023846e8d9)) (.fork (leaf 0xee1cc33837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722d454839) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10316d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a473869)) (.fork (leaf 0x10f18d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb155b2b4)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19a32c4684d)) (.fork (leaf 0xd619431843) (leaf 0x120890))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3945686d)) (.fork (leaf 0x1b22644b889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ea1d439865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635c69853)) (.fork (leaf 0xda1ac3284d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15229c52889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c638a7)) (.fork (leaf 0x11e23445883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c6b8c7)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e2344678cd)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844f899) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xba16c2a853)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021c437869) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x6704e)) (.fork (leaf 0x16e2d459893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a228448889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb956b236)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e3346584b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec39853) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12620c09803)) (.fork (leaf 0x16e2cc51833) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233464851)) (.fork (leaf 0xf21a432829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021f43d875) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3545a895)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ca1b432863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722dc4c839) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235462895)) (.fork (leaf 0xfa1b42682d) (leaf 0x129822))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1de3ac738e3)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a2334658c5)) (.fork (leaf 0xe619c32863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d439855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b435865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da394668c5)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba16c2684b)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x109147) (leaf 0x5602c)) (.fork (leaf 0x1622b448831) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11b806)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d633c658c3)) (.fork (leaf 0x10c15f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1722d452835) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x12622c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3ac568ab)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ca1d436865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e638c59873)) (.fork (leaf 0x1be27c4d897) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x104177) (leaf 0x106605262))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1722d41c835)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1ac3384f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x105145) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c54869)) (.fork (leaf 0x13e23c4580f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb355f2bc)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3446684d)) (.fork (leaf 0xe61ac33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1722844c889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21d432835) (leaf 0x130830))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x14227c1081f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba35469895)) (.fork (leaf 0xda1ac2682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622a452889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15623c45883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63ac6d8cb)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c48821) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1da39471865)) (.fork (leaf 0xf61cc3585b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc214426849) (leaf 0xea1cc32863)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c436851) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x79072)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a625449883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbc5712e0)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d633c668cb)) (.fork (leaf 0xc217c2d84f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61d439853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d21c434865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1662ac51883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea39452865)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1da3345688d)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda19431845) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c6786f)) (.fork (leaf 0x17627c4d88b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ea1d432855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x620bc1682b)) (.fork (leaf 0x1722dc54839) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0xda1942682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2444688b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1da3ac728e3)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d636c6588b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf21d439835) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xba1540e815)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635469893)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c53867)) (.fork (leaf 0x13224444809) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f63cc5d8b3)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca19422825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xea1942a845)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1bc2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x87)) (.fork (leaf 0x1822c456831) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63b47586b)) (.fork (leaf 0x16224447889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb6565234)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 1 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d63346584b)) (.fork (leaf 0x10915f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13e2644b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be36c6585b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x19222424809)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61b43582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3945a8a5)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ca1b434865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2844f88f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d44c839) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21bc3584f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a473869)) (.fork (leaf 0x19e27c4888f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb255d2b8)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da374688cd)) (.fork (leaf 0xe619431843) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x10e1ed)) (.fork (leaf 0x1722644a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ea1d439835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43584d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1722a453889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de39c53867)) (.fork (leaf 0x19623445883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1da3ac668cb)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c66851)) (.fork (leaf 0x1ce19c23827) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844f891) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf61cc2d853)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c437831) (leaf 0x12c828))) (.fork (.fork (leaf 0xd212422809) (leaf 0x6b056)) (.fork (leaf 0x1762d4598a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63ac7186b)) (.fork (leaf 0x340580a012223846010) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba56d236)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d6334658c3)) (.fork (leaf 0x1be17c2d84f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa25449815) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c234466851)) (.fork (leaf 0x1d21a432849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be35c4f897)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de3446784f)) (.fork (leaf 0xca18c22825) (leaf 0x122894))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1dc39867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x720dc1a833)) (.fork (leaf 0x1822e45a899) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3646a855)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x10ea1b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44680d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1f63cc758e3)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a23346588d)) (.fork (leaf 0xce19431823) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644b889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc32855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19226444809) (leaf 0x115623444))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be35c678c7)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233c668c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf61ac2d84b)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x10a16f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x5b036)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb8569236)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1021842f851) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b634c6585b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2b452825) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3a473867)) (.fork (leaf 0x18622c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1722dc5a8b3)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1de33c4784f)) (.fork (leaf 0x1ca1b432845) (leaf 0x123896))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e26c4781f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43b869) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c460881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63b4758e3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb4561234)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe619c31843) (leaf 0x121812))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1d432855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xda19416825)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21b43284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1722c454889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15626c45883) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ea3cc6a8d3)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1c234467891)) (.fork (leaf 0xd219c32849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14e29451883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ca38c52865)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023c440871)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16625c49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbd5732e4)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 3 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1742681d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61d439863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc59893) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a432829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c629c51883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea394628a5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc4087f)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe61ac31823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b627c4d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1942a835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1b43282d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1762b4558a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1d239c728e3)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021842c851) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e29c4b837) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c63867)) (.fork (leaf 0x18628c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ee3cc5b8b3)) (leaf 0x1101bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1d432825) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021e42c839) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xda19426845)) (.fork (leaf 0x1f62f45d83b) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7)) (.fork (leaf 0x1822c456891) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f63b4758cb)) (.fork (leaf 0x14224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb5d64234)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d63346588b)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x115195) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f63746d85b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x15222414809)) (.fork (leaf 0x17a2e45a895) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233448851)) (.fork (leaf 0x1d61b435863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021fc3785f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da394568a5)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1a432845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14227c4d897) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x202384688a1)) (.fork (leaf 0x1ee1dc39837) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45a899) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x10616d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2444788b) (leaf 0x139842))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xb1d5c2b6)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 0 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba344668c5)) (.fork (leaf 0xd619431823) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1422644a889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x128820))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622a453889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c63867)) (.fork (leaf 0x13623445883) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1a233c668cb)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a233c66891)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4c821) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xea1cc2a853)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c437851) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x6a054)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1a22c448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb9d6c236)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b6334658c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a25449815) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235464859)) (.fork (leaf 0xe618c29833) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc59893) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c234466891)) (.fork (leaf 0x1d21e434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021f43d86d) (leaf 0x134838))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2dc4f897)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de3446788f)) (.fork (leaf 0x1ca1d432863) (leaf 0x122814))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4d81b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21dc39837) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1622b41882d)) (.fork (leaf 0x1f22e45b839) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b42682d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1d62b45588b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1ee3cc738e3)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba344668cb)) (.fork (leaf 0xce19431843) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13225c4a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439835) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635c69893)) (.fork (leaf 0xe21b43584d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2dc53827) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce38c53867)) (.fork (leaf 0x15226444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3946a8c5)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5702e)) (.fork (leaf 0x1e22c456831) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f63bc758ab)) (.fork (leaf 0x16224446889) (leaf 0x13b846))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb7d68236)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1021842f859) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b634c6589b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xda1341680d)) (.fork (leaf 0x16a2944a835) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14622c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1f63ac5d8ab)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de37c6784f)) (.fork (leaf 0xda19422825) (leaf 0x123816))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e634c59873)) (.fork (leaf 0x1be27c4d88f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x106a0b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac3382f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023fc60881)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19e27c4780f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11a804)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a23344684d)) (.fork (leaf 0xd619c31823) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b22844c889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d42a835) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7a0d416825)) (.fork (leaf 0x1722dc5a839) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba35469855)) (.fork (leaf 0x1da1b43584d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d22a452889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19623c45883) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1b235c6a8d3)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1a233c64851)) (.fork (leaf 0xf21a433865) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844f821) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee1cc33863)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c428831) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d459833) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13625c49883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbcd722e2)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e3346588b)) (.fork (leaf 0xc217c2d81f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61dc39853) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21a432849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x104a07) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1be33c4f88f)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda19431825) (leaf 0xced96242))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c4768e9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ea1d432835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f22e45b899) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1da1b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762b45588b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2444688b) (leaf 0x138840))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ea3cc728e3)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d636c6584b)) (.fork (leaf 0xd619c32863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d439865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xea1541a815)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de39c718a7)) (.fork (leaf 0x15224444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba354668c5)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2ec5983b) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12b826))) (.fork (.fork (leaf 0x104147) (leaf 0x4e01c)) (.fork (leaf 0x1e22c456891) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1a224447889) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb6d66234)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b633c658c3)) (.fork (leaf 0x10aa13) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e2644b893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c718a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ca1a432845) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63dc798d3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d639c728e3)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21bc2782f) (leaf 0x12a824))) (.fork (.fork (leaf 0x103145) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d239c64869)) (.fork (leaf 0x19e27c4788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb2d5e2ba)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3446688d)) (.fork (leaf 0xe619431823) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b22644a889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d432855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1722dc5a899) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d22a453889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x13623c45883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1de3ac678cb)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x20238440861)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c436869) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x72064)) (.fork (leaf 0x1762d459893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d638c6586b)) (.fork (leaf 0x16625449883) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xbbd702de)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc31833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec59893) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e234466891)) (.fork (leaf 0x1d21a432829) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021fc3d83f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee35c5b897)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ca19431845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc39837) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x110a1f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c72869)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xb0d5a2b2)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 0 2 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19a32c6284d)) (.fork (leaf 0xe61ac32863) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3946686d)) (.fork (leaf 0x1722644b889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xea1cc32835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b435865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x10d1a7) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1922a444809) (leaf 0x13683c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c678c7)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c2344678cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844f899) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1a233c2884f)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x10c16f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x6604c)) (.fork (leaf 0x16e2d4598a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16228448889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb8d6a236)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1021842f821) (leaf 0x11f80e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ec35863) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14624c41803) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ca1b432825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021e43b839) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x20230440841)) (.fork (leaf 0x1f62f45d89b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c69897)) (.fork (leaf 0xde1ac2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5)) (.fork (leaf 0x1822c4568a9) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3ac718ab)) (.fork (leaf 0x11018f) (leaf 0x13a844))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb4d62234)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe619c31823) (leaf 0x121892))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1d432835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45b899) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea35469855)) (.fork (leaf 0xe21b43282d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d22c454889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19626c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ee3cc6b8d3)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c234467851)) (.fork (leaf 0xd219c32829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16629451883) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239452865)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e440879)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d459893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16626c49883) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbdd742e6)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bd229fc7cb1396262a29ec89711360d3229dc86515e114e657988d105e623521c6c39307130e341c4834a87270c24233407395ce0fec03980ce87230e4c1c8834a8a6f0d7c1b2834e8a633d6c7b5441b8836377227dc41b1bb513e620d8dd8876b0ed468044f7876a33fa27ac3b519f913ce1da8cfa89e30ed467c43c3878633ca277c3c319e113ae1e18cee89c30f0c67644d1878633aa1e4c3c919a9133e1e48cd289930f24668449f8792333a24ec3c9199912661fc8c74892f0fe4639449587f231c2249c3f918dd122e1e28c52879b0f346214489879a31021e7c3cf18690ff61e78c32878330941fe83c1182d121e1fe8c12890b2b8434f448195c2184223dcae50bb911e657085ce85cb2b8c17242d395be0b4a08fcadf023d0b2e16587d315ed11d63f389b888db226457a446787d20f62223c649158e1e02213cae70072033a211c6750cee2c12210caf70f92272c4c6441f9bd637b420ec7e915e9106e6e980011ba9104639987350e6e1ce41ac840f9116223c582440792260fd41ee4197832e2baa1ffc06500bd0f464ba8977069905de0bb86da80872bbc195804306650f2e3148af4879333241b78cca8787339c674813395d604cc3558aec877b335c59f8cd88777340c68283b782ce2baa1daccf5070233da06dc0db193d002e0058caf193e0edc00583d507f232bc1da8c6518ea321c0058cb1191e32621dbcc79166a31ea1dacc9f18b62cac62e400b87fe0eec1fc8c7707aa31a41e88c59079a31241e583b7077a0f0c1e483b500163da47b38bd88017002c5f343b5876a2fd21e4c3c917fd0f0e1e18c0c877b0ef460e43b7876e30b21e5c3cb18750eee1fc83d5078a0f341e78c8b191a31ec63a8c6518ce317462a8c43186a101c1e083bb182a305c6088c05031a300a203cc250cae30821ffcc8f19390ff61fe8c0106d2300a1fec3bb18090fe6635837318d90f561e283d118ad0f161ea83f9078a0f041dd8c271852308460a8c17182230140c58c0287f30f3c61b43d5879a31121e8c3d1079e0f2c61c43d1879a311a1e7cc2f000630c21e6cc3d06d630fa1e5c3b7078a30aa1dbc3bd076e306a1dec3c3077a302a1e1c3c907862ff21e4c3c907963d9c7b28bd68797002c5f243c9876a2fca1e2c3b7078230621dbc3bd076e30221dec3c3077a2fea1e1c3c3078a3d947b18bd4878b002c5f143c3876a2fc21e0c3b70776301a1dbc3bd076e2fe21dec3bd07823d8c7b08bd28783002c5f043bd876a2fba1ddc3b717ee0eec1de8f5f1eba2f3a1dec00b17b90eee1da8bea876f0edc1dd8f611ebe2f421ddc00b17bd0ede5f683b595c62fa2005cadf17b500260048b8300150ece0048b8100150e860048b7f00150e760048b7d00150e6e0048b770015001e0048b5f001500160028b15000d0e060028b13000d0dce0028b11000d000e0028b0f000d00060008b0d00050dbe0008b0b00050dae0008b0900050da60008b0700050d665728ae116010d3e5718adf15fd0d365708ae515f90d2e56f8ae315f50d260058add00110d1e0058adb00110d1656b800a86872b54005433795a2002a19acaad00150c66525800a861f292400542fd92a6002a17dc95100150be63fe800685ef1fec00342f58ff2001a179c7f5000d0bc63f9800685df1fc400342ed8fde001a175c7ed000d0b063f5800685671eec00142b18f72000a157c7b700050ab63da800285571ec400142a98f5a002a153c7ab00150a963d4800a85431e9c005429f8f4a002a14ec6bf000d0a6e35e8006852f1aec00342958d72001a149c6b7000d0a3e35a8006851b1acc003427d8d62001a13cc683000509c633f800284db19f400142698c76001a131c639000d096e31b800684b318d400342498c66001a123c631000d090e3178006848318b4003423f8c56001a11ec601000508ee2fd8002847317e400142378bee000a118c5f3000d08b62f88006845317bc00342118bda001a104c5eb000d07fe2f4800683cb179c00341e38bca001a0ebc5e3000d071e2f080068377170400141b78b7e000a0d9c5bd0005068e2dd8002834316e400141958b6e000a0c8c5b5000506362d98002831716c40014171800e16bc002416f800e16b40024147800e16ac0024145800e16a40024143800e169c0024141800e1694002413f8006168c000413d80061684000413b8006167c00041398006167400041378006166c00041358006166400041138b260022084c591001104162c580088207158c00441018abe002207ac4f900110396279800881c3107c00440df883a002206ec2fb0009031e17c8004818b0bd400240b785e60012059c2f1000902c61778004813f0bb4002409785d60012048c2ab0001023e14e8008811b051c002408b828a0012044c1410009021e09f8004810b04f4002408382760012040c101000101fe048800480ef023c0024067811a001202ec08b0009016e044800480b3021c00240578106001202ac0810009014e03f800480a3016c000404f80b20002026c0550009012e029800480870144002403d809e0012012c04b0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x162a219c433069515d600485750b2d0136026834e8feb28245da8a008f471e8c6114495892a329a3bcc7791e5d1fce3bc8f2c8fe3125465447678ece313a3a9c75318bd1fbe51b8a088fdb2bcc3e6893b11a11fae4208aee8fd307d45a081f88faf2bcc1f783f515de1f3446c47d59e1228fc78547d3822e02340fb47d19c660d9c71a473b9b161cec6c647bb9cee23f473c47419b161d046c647b992862bd23dbcaef065602cc19647b5800a0d3a3d9cdbd050e36ea3d8cd971b32362c6c68d7f16b635da3d6ce3310ea38d2392c72515d91eae1eb8b3107c11ea657380cf165a0332197caef06662c6419747a78aae147a3d2ca190e3d1e7e057857d04ad067e0cf8aea8d9729d45378b048d8b0f745b483d68ca723e447a8b048b87226444e85628b332b9c06b8b1901a5125e57686270b31122e26f8151094d103640985c9107d0fe636286cb06990a1e143879f15d90f56132824c8793077c0ee834a878b102c20683c38c4e19821dec0db0d090ee657781ff045a20f21dac3b911fa2bca1abc35715e1047636686cf0699046e1b485c281b7046c08e8ae8816b38cc1bb8e3480170ef43d283b507860f3467283c9092e122c00583c507aa0fe46628cb3198e31e464780db18f232cc62580b515cd036e6298c6701b631ec65a865318b9036e63a8c6318e6322464c80db1955122e2458c83191e325a24bcc8f092e3264656800b198d1e961dd8d0e877b348c69087a51a220ef468947a5879a338427784f7099f0eec68643cd899e1e9424a8cad079a125c64d47a5998612546538c9f198232d459c8cb2892b0f346478c96879f0f0463f43cd8782122c64243c1892a1e943d383cd079e1e8c1e047a78ece31423d2c75318c11e8e3d18c1f0bb630823d1caf115d630840248c1e8f43371c0038dc88f3b37dc0028df88f2b380c3ca8e03061a38123cacaef0f2a380c18b8e048f2b2bc44048e048f1f3a8c2f38ea48f1b1e3c3c68af71e0228bc77f478f95de1e3c3c68af71dfe28c4780478f95d23bfc2658f008f1b3bfc2638f008ef33cac29a8f288ed73d2c1d98f4c89333d4c0048f54892f122c64484990ea60f54632448b892e1dac3b3848a8ed71d4c631476798962b9c0388c4c841f083c576475398b60f2c62e474d86e60d3a3a1c939126e2c1239ec53514a21472397c7370e6a15b2390c001060e1c82391c8811609182e578885f10d2175438b835910f22c1215fc6090c162b9c579852d07d60afc1d3471790ee1c5a390c2bd05691c7e5048bb714051c5e43e83588e2b286450346eb8dd61c1a389c13307961c8c1074711900a1c2e50b8a06870b0e1443a8aee8e0f206c41083d88dff2bdc4c68bab131d0e1e4678af286fb0e1c1be834e8433086457646fd92c2258c1a646d58daa2ba2375c80507de2bba372c1bf03820d2a063caef0666010c57b847108d2031c044834e8da3027c1a746c1895612d458146bf8fce23c235ec819103e0d3223ec47d08fe0d3a35dc44308820d2a35ccaf10bce0d6a35bc88911260d62120c6650482198235ac24d04ae2d743c046b391a22bca358c98915ed1abe10e82168d5b087c1a746ab80de033a34fcee5139e3b9a34ecaf306b2181c2a388d68d0b07cc59181f6898f131c5108aee8d072bb42888507041d1a0637386e3160919fe405834c8cfb1d0c39e8b048cef242448283588ceb20344ba8a028cdb1a5c4c9464796860672014c02915cd18f64758af48c7725b44b5834c86ab0d5457846399a7e355231bcd8b0446363231ac61b0e5518ce3f2863191e22e3447545af8b5e2bb2138c8d915e508e657a86230472163a11bc23704e20d32317c42f0b4918b64788b8f11dd18ae4de8baf138118a63488686849308fc12486668c233c4c1ce8f148c031a441a645c195ea1f9c54d85c08bff0d643e388d88bfb2bd44a1858e8bf70f6c5b883d68bf3393c73045f79d5e0e6c75845eb9e6a17aa2f9cb730a3517c63978aec8bdf10bc28a45ed95e2137c1aa45b78b6e3cfa2f5c5b71e7916f62de8af28bd327244e38b048bcf253457a45e58a3a2d44289424f849e2d3c12542cd859a1f4457b45e395d21b5414a86d28b57096c2d545e18d922b0c50445ab8b560d622eec69706b1173e57884df06ad17062d688e68b572bbc2d582f5107916fe29985188b7b0eac5b283ac8b57096c2d545bb940e2f3450245b995de20fc5d9883c8b6f3ce41d08f3a8b6b1c3c386834c8b5b22bc2d645b38e161c1c1a645b18d9228222d7c27104da1cba11ec23d069916b6456834c85cb1074172426984d20d622d2c1c30b4916ae17983588b532bd44778bbf11d1169e57888611766217a29cc53915e51696297851a8b47201450245a19596203c502459f88162bc208ec11d0d3a2bda2cec30505fe0d2a2cdcaf708d211c4044847d069d0bb647382ed11d916665768a9f0e491656354834c8b270dbc34786c50d0d09560de82548b232bd43f288e68b1f23bc5d888ec8b172bd454d889911cd066e0cd8aea8b13218c5d788668b072b9c037826101a515de4b88973069915b6439886d06b115ae5788821147a217a2b4c4390ac7154428945618aa62aac576454791ee151a2afc92f12522c122aec3ef07b2155e1ca8397069514e629c88d50a8f23ec1ac40e995da144c028820e81cf039c074834e8a8b2d6438e45419536)) (q (ReplayFast.packedGroup 6 0x1ef248bc7870d921e0230dc61b0e6e17c62f88b970e55244e05388d4921b0d2c37281069217272c4e6835892131854301464795d6191c0cd48d18d9228645064433861202944684431886210ca355cae704de1aaa148c27f05222c0a482c02b014a053c01349018f0207543cb8aec91fb076c0ec834a91e314bc0e6851491df04b442048ed887e10f41a548eb95d2131408c88e982f62d140be48e7834a06a41a748df80de0e9a46ecaef058e131419548d98d92287c38f48d78a5a147a46ac28104ca053412b47a58d921e92469cae904de04340be48d1805a05a401348cf8c820f3a200c40112762bca466c31b063a0d2a3e7c96512ce0d323bcc7e10f790b2e16587cf15dd1d9e579892d0d651d4e57380f300d621b2391cd8f1b491c5e2788d7a8da335946bd46139aca3602268c4d11aa90eee1dd8d308c23345c69845df877634aa2c3cd171a55156e2ac87671b21156627887531af913c627887231acd13c626887171aad134626884f11a8113461dd84d11a590ffe1b5801307220ffa1ddc49d07763462209c5e70825105e4a7861285332b3c2ef41238532048a03ec29900f9105620b841485d3105c17440ff882e03fa16cc55b05b1121e2c3855885cf161c17343c18782328c24386d1197512761e0849d0c22329227dc4fb0ef11dae3b58778918b3b8477848b59dc63bba449cee11ddd223e7628ed491133b1476948819d2613d243ece751d0921e67398e8490ef393c73148719c5e3902431ce311c8120567188e428fe7107c70e441b9b56106a3d9cdad08351e8e6c48d9a8f43361c6cd479d9b123672005c00b1a991e560058d4a87831e541e08c808f2b31f464a44999e86126227bcf41093113be7a18f46899f3d047a3409d813a34d2244c09d1a65002e04e800b1a6d0f362448d1a813b1e5426784f709de02741e68ce28f2b122468f478f8912347224ccf45093116de79b85b68ef33c943bc478d9e421fca27dcefd09f51dae77d84fa89f33bdc27c44f59d4213d2279ce9f09e517de74e85f70f1e3aa22fbc5f71d69107e6f4841e89d7379c27544e19bca138220dcdb90835127e6db849e892736d424947679af21d4e6b187239aa61c5e69e84f19a5213461dd8d14893b32e424343bb8da20eec27884d119b632dc24e43bb8776341a368cca10c2331f464843fd98220ff2298cc0f07f9126629884990ed63d4224cc4991eb114c629886110ed63d3a308c4991ead13ee27d8f110f1a3c1a27dc6111e3513e627c8f0f0f1a3c1227cc6111e3113d627a878f1d5913d62fb8eb889e713cc3c78eaa89e717dc75b441f89e613d420f8df489eb1e7470044f38f2a3832275c4eb09e6107c6f944f38f3a37fa275c7951c15138627084eb083e37c2275c79d1bf913863ca8e088837106c27087b31b8913863d08dd0893f13ec24f87b31b85127e3d08dce892713e424987b31b81124e3d08dcc8913122427a809d19be13aa244c3bb1a15121e24384f309c2127c66e4487877634221fec4930ea61d9c24483fd090e1e8a35fc03715cd182e74c83f11d2d0cce3998af10e6e1ce439a860b0fba0d642ea88630e2e1c8a15ac00115de0ccc02186d10569167e4078815100a167c1eb45538aa61afa083c36f02c204b408343d582b60f523ebc3eb0fad180e1b586070c0518361b5860d0c05017e1b5806300bd168e50f85a28d5f179c48783dc857f0dbc216810f020d02561ca82be80f30dac04a807900bd18a61b786288b2f2bb409486ae8857000415e842b056915ce1b7815f025e041a12ac26104a9002626e8009081215cc2cb486f849a2d1c12845178a362dd428b42ed85da2bd2049c37301251cb63968aec8e531ca4576472b8e562bb2393c72715d91ebe00387ae8db71b6c57443a7874e2bca3dec0010f790e761ce8a4c90bf262c57b43a187422ac23ffc0050ffd163642f8af087670ecc2c6486d81a62b9a31fc3730c7d21a646b8af290cf23bc57a486591d22bd2430c8f115e921764698af280f70f2c571807a90b7000415a485591aa2bca2fac0030be9213e1cd8954908f211c5774845908a2bba2c4c58915e121364348af090872184578446988d22bda420c36f020d0e961d28af287530ea457943ab87562bca1d7c3af15e510961cd8424875b0eb4579483f86d6017a066c0cd15cd035e06b8ae6819f033c57340d181a22b9a06ac0d515cd0cae1958aee804f0da4013419d833a2baa194c32915dd11c62388af688d711ac57b446f88de2bda0a4c381029106660cc8aea830b0614574417f82fe2ba20bdc17b15d106060c08ae88307060c574468786de1a1a109c21315d9085610a8aec8547001c1514217842e2bb21a9c35315e120f61998aee86630cc4577432d865a2bba41cc98d15ed20a64c78af68daf1b5c57446d98db22ba2413c83d15dd1b4e3698ae89043264457b481f907e2bba40ec3b315a51ff64218aee86b70d6c578435186a22bc23f8c8ed15e917364738af48b1f002456c44c9930e2bda24ac58f15e90f3e1b5860280732bdc51685350d6100de01c803715de1734574409d8992027465e8cbf196a32cc6478ae701de327c6518c93079e02a663c80a918f5027624a8c9f0fe22b9c6478c93079e31e404e8c7a8ff706f4141825682fb05f457440ab815a02ac1a547f987ea24b41ed47f78dd2151a2c5caf50fce) (q (ReplayFast.packedGroup 6 0x286436945db8a5a17ba024c0490bb62bc224ec3c1093a03bc64f4a8187122922363c6450d8e175c4a94a218a660e9a095caeb025606940ce488185922bba3eac2cb16621ef21e6ca811a4e2bac5748d1315a20f346978d428f1f1f54510460b8c1622022fbc60b0bed156e540878e89c3298427043fd95020ff42ad8da489d7298427547f394c21fca244ca8109112a4654083cc87770ff454083ba813b2a0404e471795020ff438b455995020ff42ac45df87fa2a042ef44d195020ff4268449d95020ff424e43c195020ff41e044f195020ff42788d808ed71f543b544fb8faa13ea27cc7d509f1223e548888e91132a4444444f38c1613ca27ac60b1d2a13d25c1ca911d810b365488ec285970b2c1668af29703057c0b1834a96ff2bdc1a7847d058611aa0b5c16b02da0d2a3aac6371b2d1d463aa875106b12df606a8b1710d92a563f18a94914b21745d388549147228c452834c96ef02dc1a748eb95d200d413788ea96e72bbc016894c96e3362c1198d8c96d32bbc1b28031066121be2c28ac310dd2d96183830b06952d8630f863c96bf2bcc1f585bc815302a45734b5d82ca0a041294251850602641284b5987fa2a0469384d086c30d841b18b0296a7250449342df8a6e0b7c1ad4b5180de01c43594b4f95ce034459180d495972b2c57a4b498ba6171408d4b4380d2087c0fc4b4182322d02355cae7006a0fec3554b41806a13140c34b3f8fa2389c7078e14963316dc3c685eb16312ce629781c90d092cde3938b9d0e492b5e3cb870315ad2cd608e8a0096632004403834c946b287c51a47098e021c24596c0a704c215f44374b2b87c227dc188898c964f20145034b2189be139c4078b1f942e282a58ac41d0d711e563e286b080172a043ca8b1f1a4a2a4c58a800a963f12240054a9395a23442548cebb12de3af2540ccd701b633621fec3fd15cd29865408af314c22a4c577460b95ce182c5488aee96333d2424c4b15879a02723f5c6430c420f3a02ac05500a621b2178caef0b92103417887ea89b313642534b13823205f2588c0a7149103be65a80ef19652c3e57b8aef0f92211c17b84c8961b0fac1f14b0b95d22c04015819301f52c2617a82eb10c9164e1a6863b0d52164a4f1c9e315d92c1e560895f14d10fe6574834d07f21a3c5224b018056009a57fc1e30452198a57ec68f0da506360c6818b0cc1284633381d70cc10be617782f880772bbc4438a11108d00a6014803b004d136e26d84a6849f0594144824e945f28bc57dc4c715ed0c3e51b830f13852be617a82eb0c790efe06e83bf069d147e290851e95cb19c43378b04948f2bbc2b68a4706b129be537884695c7189c3984ae186da0d3a56ec5510a3d018603a806094bf12a45814a4d8502297a123c5cd149a2184123835895b72bd454f86270b991efe3df87bc837334e40dc8d3a95b3362c3a28d8c8e5f349c2c3463595da15b4397863495af188439243c1991e0f02298c30f16090ff6298803707f92b5671c8ad39c2a389a370cd390dc234ea01ec86d007a033a568cd39035a34ea567cae9069e239c01780fa9447288c5784acd95ea151c31884950fbe18741ac46318c622bd24eec5cb13ba27ba565c8fb0c3a1fc2562c74906b10b5657982cb15be0b5255dcd611ad12ace08c81f0956314bc28f4aaf87f21a22556c97515292aae6c587491b192aa6395828f0e492a6650f8a0284b709c412d86b2952b1f043de41d3862a0c441a541d183a2074c1a54a939bbe0b346f04a919d2e100474c4a819bbe0b2c6f04a7f90c2091c2e64a7b8f9a264a538c26704ba2c0a344c6890d0d125e54f8627092e0a3c3954a658e662992537cb85108929ae34c89cd09910cde57687350e590a961528337160903de65a8cb301e603dc1a74a678d0e0d32532c7391609298e7378e8080c3018441f4a619bbe0b246f04a5f82ca092a52ec04512090b8e171885a94af07fc0e38662949f029c1f783d906160c1c1e44a4d95e22bd43ed886105ea2132525c5470fe129261f583d8948f1f243fe4a458da6082436c4a3f942628745824a3587f2280a519cedd1dd5289e20587aa94471f9c51e884c94431dac27c85b70f1a133c2f584f693ff0794116866293f71cdc1ac49f985162c0a4fbc3dd16d60f624f9cd691afd27be57785cb143e27ae3f58ba70ff90be617c886693d3091c30f855315d909a657a86270fe20bb4134866691b7183c46d49e38e6e187c39549e1814e0fac1ee49df8d620a5c41049dd84621b524e2c5c7023519963358b8d0cc926f65778a170f9a084640f8211108d17fe57985390a8e183c2ff49ad95ee285c4ab8920935314cc28a49978966122a4cacaf30f9a2a3c35949918c460f3a26ac4d5094d248657b890b1241186e30d8aec931f2bcc54787ec906720d44198820931b0284052834a85930b2c1648af293172bbc25c8035065508561098b4304291cb6353872c931329042c7498783aa244a4c1ca11141503ee574817f167a061207cc0fb01f22c0a4c0ca770a6a070c28c497b82ae0d2a4bbcaf7160a17a4513883892e30904332822d1215259e140825692ab1b1c361834c92a7172408d4951821a253e0978840929b0cb45b18330926b090c131866692631b0c314492586b215b43ee884c92432bdc41088290f921a641ac491f92b625741a6491b8f86) (ReplayFast.packedGroup 6 0x16242ea8900978725242c54b5d92c6304a23fcaf7022e11fc2374abb9b2e1ec439d8aba965f14d453c81f092f3131c4bc896f08d126ee2b08551137529365ae8b2f149923264648bc318b51ba669c86e91a751f6e57a87db11ee18b2630ce33110638d262fc6371b252fe65228bf90db1317629583b29193232c46484c898b7232c46486b0897712ec5178aee93b326e45e189ba891b3b9477389d9091902d67198e35016a2b8262cca77173d2e1636d8b850db1315e3c2878b16093006002835880b301646004c5595ea151c451861f0929314e044847098a32b1c2da8b9e989f2bc429b85ce989b2b1c54e4c4b8442086c5814c499c661adc71a4c478d521a1a05dc64f023902e605d80b90661124627384911411311626384cb15ee28645744a679b6209d46d7409d813a349c697448d9dca123477344e789ce28f457847cf8f9e299a621c57918830e2c5244c3f95ee1a6c3e68b4d89922f0c35846738ce619e41ac41ef969a07ba61ec7e10bae0d3261dc627142130e657487870bdd1ea657383fb006a1ea261bc6410c8a0d3261acaf1008e102c1a841a78356069c5814c3392be16d4534409395ea17345dd886480db0d3c356806d00a7016403f805301252e665058b99140130c62c0816504ad0096012804b033130be1e48c0b108130b672e8eeb1cde3b747408c2317b5215642a88a507e30fc45774967837a259a615c28705021caa608caf5115a16425f8c9430bce0f6a5adc06f03e122c64588af491472bd42a383590fbe21822ecc5d90bae0d421f6c3ed16051e8e4518880849f02bc127479d8f461e746c58d8d1b0635dc5ad8d7496032bdc53c86b0913f24b444f892695fb20945014a6184c2072412b43358d620cd441c488f8c8219141e84573822215ca444ce331c6a1f444488aee89eb2c045748369004e0d3401b8afc859b13d416644e189ea2222249c49309c112262448d46813b02746a442cd859a223a275c2cd1da1107e2758a61083e387a4bac4eb1c3524962758e1889e73a4427941778d7e05da273c4e715d509d613a8ae69203249457846fb8df61b243c38900910304f45f847d5827e25d435e87d511021ef25eac58104c2029c0b28966979f04f460846f391321bca46fcaf30a86237a5abc535179d2d061378b40952b200454a4497892e2bb2556c80d1559293e5ab8a4e930f12c426284c715d21b2438f49658afa261a4a8c6f70c12233a459c14b12a110362068aee8a7f14fc57b458395ce0fac2c143ff801a0ffa2c9c13f0b25190e4558642891f22cc4b2448d891e123221dc43b17a922964528af28c2f1bc43028617079d2b5e56b8aec93d727ac5774adf8dea1a3c36186868c2b1bdc30a8605119d25364a68aee890301c424042d385920b4a168c2c915be0b42167c2c915be0b3a308c55b0c2130263788c08966f2cdc5764c29904a208c1a64c278f9a285c40f4c258af61452316c62d15e930863e68aee873f01dc1cf805d18423052611ce8f09e530861308ae6983f25bc4b48514983b2bd444d86230929306e0b18c19808a009a60bcaf511322a7c3f840d9814e036260acae7014e21b2609c6930d0d304609c88970fca2fc2607c57d0a3129f6546881c8de729f437982ca981b164c1a64c0b886a10dc1a54317862e2bda604c60917bd301e20583e28b2704ec09b86ef0b25301635f881e8c17182c4444c03901e2bba024c04915d5014e029805703e9300657380690b312e0e4ab8a3d11a117de73e8b831d1a17da10ac21515d901fe02e807f03e9016602c806703e92ffe0da82a297fb1e5c3c047f79a7234ec37087f697f71c0c380834c97f30a741ac4bf78042007c07b8ae697eb2a2440e4bf39c660e1471a4bf18dfa1f143de4bef95e21eb45774b6f9c662dbc71a437586e20dd45814385870a0dd4578482d9c6a1f444168aee8cff204433f4bed8d9a25b4500456b95e21f9c2b54475947a11d25bec15502b20d2a404cb7d15cd0c5e34d8a190d610c3618b830d15e22024577405b83e2016c0fb4beb95da35d439d8d7f1b2512765738c8f09392fa60d481868d5b08743564be795ee1a5c3584be58aa2070c28b4be395da2844554826897c3229c455834c97bf22ac31283ce9783362c6c687410e962c1252fc4af14bd1ec66cc87b11aea35fa129c253165e092a56ccad915560d623a8cd8b0ea236325cec5771739275e2588aee891b12341a789d717812f3e53e8bce97bb3a047758e8f1dba13cc5edc2cd1d9d2f663c48a2910392f5e328864f06990ea657982c507511d9e03780710ecd2f560b0894e97a7036c2644bd192821732592c70505972a7c53442c985920b2c57743a995e60ebc59283a8979f2bcc1fd806f07552f363cb87249797011c2f64b9397262bda038c07115cd2f1e37c8a7d14d12e4e42f8b9310412a763828a9d14d12f060018358977f2bbc57b82c7018d2ef63f287bc976f29e4534496592ca2ea2594caed042e2ca41094b1d95d6067458e819e976704345d7c26f03e12eae08884689753202c48d4ba7943e28325d2c27503e12e8e3ef863c973f25645ceca9b14d12e5e0928840847b06dc159823c971f0fac1c789f69717211c10882f506b12d3e2008b4e8c87190c4c844d5819e016406840ed89521352042c17d010a05fa043c1f1010e07d2075c0eb01da2c0a2f7cae90d36)))) (q (q (ReplayFast.packedGroup 6 0x130c29382769a930a2412b427787e609dc1d949518c422542675caf7151e33aa6a3c63b0fe9350e30d833706b135061c080b49a7f1cec6bb4d3d800a19ca3eec0fb030a036c358453b8fba14ec4e14c9d8296327269bc12915d534d60ea857d16f134262758edc98c3302c64c46ef8dde342243bce331c6a318443b4d3386022bc2698cd1315d234865758d2715a23482696ccc50c6e364a658cae9006a32c229dc2f70a7534ae6d3849e991704646454d2995de00d46664d259a863352691c6090de1336671c8cd89a3f364c68f437986f2312a690c5870c711fae0e681cf06951bc637887ea9a3f389c6d184931c292cee5038b9b141528ce50b895707ca2e6c5034711900a1c420f3ce810c16308c51941e183c2079c28c41f383e62cec0fa41038206052268ec6391ad5346e31c86d09a3338e466c8e588d6729dc3594d178f9a31d24dfc90b137d33166b58cc4963f2f6c78f8b1e998b35d45f58d7f1989345653b8a68963f3b7477584f912252c6e58d8aee87cb255c58f433195de0c041f2836106611d363a6890a95ab2b5466c4b1b907a2c6c1984d0f98162ac2686caf70a5e04642628c0b08d128ce4498bdb14661e3a674c25f039233a2388c9570e2228f45cd8b1e8e2328f43884d0b9586257c4684d098d52304a683c51f14e1046e61b834d0bae046a682c96915862e9e3648ba6998f331c57b468b8d161a945d84c9d83b23272663ca8f13592ffe5ff86d698bb09cc2018c5c8ff7026413087fa97572bdc2978baa951b24b44078926950f2a345438b0489db155c1eb44e9869a10563118950867b1f447074113998e2bda072c96915862a6c5e340df8226039419e80df09d2104c20a84ec9a07152c292851a99d733ac57b4d018f822ef267fc5c90da533f60a08af50a8e18742fe4cfb91f62292666caef07de0caa42ac7cb132517ee1ed85fb10a931ee35e8ccc90830e2c63d47d9822221023dfc7d90f7d2e9e4028ba699f30f2c0494cf78bce250c3d5487b8fba21ec4214cf58fbe18c2679c7cd070d2d8657a88fb16c133c654b8b0484a70a1c1294cef90f2182a676c0db0dfd2b567118af115de38443e88ad499d726f44d647798d7a1de2674c2890f3d339e34e834c8ef31f144b0877899cb1f143bc4ce3942e20145064ca7839a329a62cc89918b1163e4a5858e99c317a44e14cdf84360862359c7cd0d6525ee57b87cb12f51e8e386870f0d7a16d43f187a28a770bbc29d4cdd9b16328c6c64cdb9286249a667c3cb0431329e086884099372a9423a49a9871626a2631c37306b12ab6667835893ab22643f28aac8a3f152c28f49d193a227545824b598ada318a29dcaf10a762e1c42645318a622bd243bc87b06b114c63f3887685fb0bf4298487795ea25243c6c627154a024a2f5c78d0bd51486290854b0a3502a664d80a916b11e3e653878e87fb02a464d83fc871f0e3c43b45f9871e17e21ddc0a907751c5e0548c9b0e2d15660548c9b0ab1177e05485de89a302a464d84d0878302a41e04639993618e2278cc9b015213c2005cc9b001635746b945b7994e16da2f5cca70bd533661c78e4a99af326c6ad4cd599363562669c38f1c99334608e8a0c999f2bc43ee8901170e14ea666caf11292175c2c64b55954a255c3f389c28a3b14745aa851499972a9c0494b3387b22ccc1f04cc9881602bc1eb49fb8e6a27ea087c10f1081331e08c852f08d12c660938840815702ac1eb498b95de0fbc4c54913994e13ec58c41d183a2244a5e9c6371ae9217e06d885f178a2f4a662cd951ac21b42597ccbf165d330e50c86c914053306517817e997f29dc0378af2997b1a4c5804cbb993602a42ef8639152613424e2c5d313891c8e3918492996f2ba401a8cb686532d9c1944cb995de0d3c29b82b7066132de574810f196313140be4caf94322ee2656ca1712be280a655c7970dda245a654caef098a0ca25b7ce2116de388a653caf51e622a9c799438f9c8a0e3c7228af5113a391a1c7caf3071e391a3d8cd850f612f2e5e58af08bc3287c2f04ca595de0ee41168bb51089328e119822f069d32860a98aea993b043c4774c9b9a9e072c6a8475595da35dc6c18754993314b41c58514992f029c1f783d88bb715e41c585da96f32de42894c9588022bba648c04b069d1276054849c990f0fbc64344cb89963242649cbdb1db93246262897b95ee272c410415d82ba25ea646cab7157a2c12645c52f03ed2d0e1378b4296db0f7c5b683dc9913102c04d83da990f102c04d83de962315f458847bd869a2f843de4c8587320f5a641c111020d320657884df06260d4263fc0a90939317e6b58d7f18bd31f64928e2a98f714b421785db16aa147263cc5790bb531de4068813069931d657b8a1710412de65bc851898e71bd437b834c98e3189c4794bb994122ee450345b38b6616d40568aec97631b3434349c1937e2ec44e04c6f82c205a42ab4c6d880a0f9c1ed43ed8d2e1bfa1f2c3e507d93116719837d1c690d0602483410b19299e087846880bb0e9c02e83ae8927299c249449f94ce127a3d9ca670f65106e533841a945f28bc6228aee98d70d9c1964c69886212c42534529814e2b9a125c80515de0e2c1f48706815b0a041254041815a010401345238a4614a40d342cb91520b2a23bc13108ed319e024819698cb097c4b34c6395e2) (q (ReplayFast.packedGroup 6 0xa8e0d782a287871e5c1e1484f8aee2ef21d1c57b01320e8a422c161039a04bc3ec4757883a17322e2c26b03f50ade10e82b68b2f1a94344400980122b9a055c40b015513f657b814702e21a5c5fc84c885970af4634821582c20d2a004c2151b6a00242178af7185e2f545764009842a002457b895f09fa1c141658af489fb2f54576400980122bbc189857909be2d8c0b284a6856f045c342421580122bbc1f782150af202442868443056d085656183130af236d457a84df00122bbc2888af714ee257c5928aed0386286416486b101b62f9c18b86c90452041c2ab8214856f26344fb4229808a10ca10acaed038629dc6438af507de36d43d589f70bce192c4c68001056e2a6c5cf878f159a174c00185c50d5a1a1427e82150796284433482870eae08a42cb86d516860d3a288c579085e2d8c253816902c20af46db400995ea00246da898e8a0b011c2058c3510ea0d721d1c16505122982193c2c907460c9c5c540099b6a2bd4561800915da213c26f88450a1a15e41898c6f094e116c0048aed0e0a029c63685050a222bd46da80e50a0e1a12427caf714ee257c592450795da189c3cb85f1045608d4530828b14bd0026422850d18de2b0c50f85050a0e14441ca839715ea0b2442783130af2137c2538af51b6a03b4257845b020e03944c6868518da088462582910011213e57b8a7712be1ac406d890d06d227543c748458af20c4c57a8db505921eac2f3840b17aa2bb454f87050c4e1e5c5548acb05da2f8c1ac864b0b9627fc4fb8327127621144f3882684631b9c34082290462194c4274db7931a1572254c4af0952116c62586848cdb228c485866c9b6b226457a4cd1900a285c4ab8cd09b6734c462f4d939b26127a6a3c11d1a8d36c64b78a009af72bb45528d7a8d1b1a8c34687ce9b5f050c34c89fa9b5b285c4028b3a9b572bb4552881318ee2fec6bd4da98bce024a6d3c11d12c61bf46c3c7971b0d17c62f88aec803b006c00c801d159d0e3e71e838e8f5b1eb470847b385661eca610cc21103d25e63e68848810302044bc4b3387de2cca589c0b506e63122385cc770e1513be1378b12893313bc24c4bad8fe22eb431e498f9592192454643c9879235220f3c87903cd23260e586f90a251c6e547898f0fae1c6c4644cfb951e33ea6d2c49f083d33ee3078cfa9717096c5c582708c0f23ec30388a49b472bc42b689010baa1622279ce7d09e5352604c8d48944b28944e38820980f026c6034da18bce227a6cec9751c5535066a08c4880f3076c03c4b5996b22bc246dc8fb11b5366e48f8ba90699366654d85610b7d364625d84b9096620843588297171530be53b8c2e9b1f0d3448f86930d613626328864f17ae247c65ac7c51779262e5778309131527ee37689fb0e3913de29a8a770a29133e26784f685972b1c53b82ca996732d43398cb29b0f189c4a4818d023536065d68b6096f726a45bd85be88332dec28a44138602301a03ec41300fa10626bec96119393526132814d1a9135161e085869a5b38f466b4d238aae158a2dfc38b0b7d341601a83ef019d33a6299806f03e9339665a80f91965334e4b187010d1a1a8c5d84c4d829a33a2617c95918992f966b08d690c2634b2427c743109d2a8e214852f17c92626551898897132e244344b0791f6219a3d9c1a317f50dfe2a485250a2d0de6625837f06f11de6366877902391a2e77289cf1dcd15ce54f8b06802f005c0098c2e885b25b437a868a838b10b40e28572883f1ecc20f441b8836107a3f9c7b30fe516de20d87f289df16dc27744cf8b6e133a1c7ccd3071d335e6698e5c8913122466b409d813a335a24fcda9093d33566a28cd498a322a46284c33958630ca29dc53b15e116ce0e585b298f322641cc8c7881a709d406946b38d662bca652ca3d1a09327644b8ce49193232457b4881827222023eac13d0fa92f560de8bd491432284691485f886e327213bc56504ed1bbe4ae86ee900f217c57b41ff83fe3292248ca2f092105de06d81768d8f201c36349318e0225743548930823f036c08f447b809211ea242c0db09092cf659e8cc498bf317c662498f87d6263a4e9c63b1aa51d3e08e8c7714090e86329874f13a60e826bdc6a9179935e60e7806303e134f6031807881ef32d46598d3d01ed35ce06d8d5e9ae30e2c1f589f693a327447734bcd95da189c5e64ae3954a1aa457149c1938209b437f442195ee35c41ac890b084209b44e04d71939a1a944e0485b8a5e145216ec2dd10b5326e3548c9a83b307640ed8b649acf1e5c5084d6595d2052c46947139382270c553871298cb0534632414f829e052c1a54c8786020fbc6438b751911358e564881b14011e8e56187a318b1085e376878080af083c02b8216985b364c3914b3d967a317a1bcc3790d592c5e2a3890b162e0d623c7c5b518b1124e4498e3d0f1e334c61644678716119a1fec3fd0925357e57b8a170f9a1ac20f3ce6f03cd35764228bb5104d356e1888af09ab314bc60585149aaf25045114c7b95e21f9c63d4a8d92862a325d1caa513f6151c5d14ab38a5e2aca6aac2e30125354e63b8d0106993546605851c9a9f18e43094cfd828e33f26a6c95715ed352e4118bce962f1f7c3e587fe8303060c58b8180879b0f3466a4d3f95d209940aa8cb6967b34fc6c944c395ee11c459e846a84ef) (ReplayFast.packedGroup 6 0x193c604437f8bfe151c5c44327873210540b4836f0aae263402284f4842b029c0b2828103aa03b46838c3082d314f4274408b82d20852041c08301162c7218fca6f15dd0b9e0998196819731bc1cb839915ee110c28585010d761c6c06542d9839a22ca16bc72f1526349216ac6810da90b4e393872917422bb20e7cac91b89017e0e7805e859f0c4c513422b8a5e10bc2bc81c90a29025e57b8697139a20e203acac91852249a004cae70012137c03a83130af22bd404b842f0a5e14444cb8aef059e0e5c1ca839918de129c50f86c908b60b6404b84df085e01d42bc8313059e31bc253845b072e0e541cc851115de2bd4004822b121a36e41b489510b26274a115c4df00ea0c4c2bc8af5012e14bc2888aef059e31bc2178395094e116c00487970a6207245528627143e0e641c582d3085e14bc28b84df0af20c4c63784a7095e03b41ca884508e60dfc2a68557131a01146368c811606179c11589b70b990b4e11b85e7185e0b5416b82e705ca320401f80450aae1f640998727166e0b4a16ccaed0386320c317890d0a9e26341b48045004e31b435f84a90f0e1054369868f13a50b4e6518684846f2bd455285310c4e1e5c2e6841d186a0b4438086ed046e1a1456686a70e8a1c9a168caf50c4e2a942e68797155235ec11b8c5484571c9c59b822b0d090b3e04b852f085e15e400481c90a290ab652b8aff0dad0a8e20686fc846f2bbc2e589ff142227ac1568c3682f31fc45778af517c62aa4325854713ee172c4ff83f5104d048e44b8aef0c4e1e5c29e8c370d8e17241e18dbd126a068c1ab80f58d6e27aa055caf70d622e4c34882ef186e2844193409792ee2bdc03a83130af2002416484df0a62025c25a822907da2864055838b072a0e646378557094e07344ab831f01661ae461782d305ae0b9c17284730876146c06d8db681572bdc50c8c8707de2bd455289310c4e1e5c16487ab13ee179c20484050c96024c50883c30cce36f416d87df1b7614f41b181a30156072c0e184c881572bdc4ab851509ee14945c98b03138e27244cc890b000e23443388c8c812f25dc03a83130af214c457a8aa515ee24c4313879700120b2426f8aef145a02ac04b807512ee02ac57b8aef145a0c4c2bc853109be0e2c1ca839918de0b4425382d912ae134c05985e701ea07344c6855707b6011448283f3046e17b207ac2c900ea0c4c2bc897701560e541c582d109be2bdc5778a2d0732255c05985e715ea24fc4a582d909a624c43cb8123062615e426f839918de129c0538af7151e14d45778a2d12ae02cc2f38af5154a14c4498862707b61fe41f9840d13a61904381860d132205e446584cd0c6203d458a41238d622e4c5f38a251392315c0538122812f17943d585e70812102c20280930fbe1f9461b8a110786199c6de80971b760b6c29e85c9034627ac40f88b711760b3c16b84871b7e0e1457b82c90a4a14ac07c8dc31346242c15185549b87255c5c94dbf8a3a14540e584c89b6f14d435844c995521cac193c93506b10a8e1b982a285b72bd43138a11154a2bdc565826912161a5c264853509ee14740e58be2846f03d426641238d922bbc51682c907b61fe43f68327081a20344fe8237186e1e02059caf5154a14c457b89310c4e1e5c0498591083a30dc61a82ca81572bdc5778a2d062615e457a8aa51262189c3cb82c912de0244221898d1ae20b4416d812301661eac05589f70bce0fd404987e5186e0f0c165853d0b9228ae0d1881e85972bd43138a11154a2bdc56582ca8167110c4b78af7145a0c4c2bc8af5154a24c431387970a1614041cc8c6f0aae28ac61f8be7019632241ed85e70b22315461b8a10812f025c059835694570da457a8aa50c4e2bdc54780cb07b6179c24a859111960d3461b8bfb132125de5ea8aec92e3225c57b8aef145a1ac45c986910a7a30dc2e4881f104e068c4b840cb808a241401380c9019636fa3b4caf712ae2bbc5168c7517ce28944e4874304e22e2c47a865313fa315c40e405380d2014a151c0b3070a0ddc3568b0305220d3c13582a2882730dc508862312aa0d3463b8b4887db15e40488321888636da03acaf5112a01d44c78aee8597242c1f6826880eb0b2c2178443012226344b785790626192416484df07de08a435d8557039e018c41f841307c60f2c2f38af5112a01d43cb8aa51b7a199c508809304d236ec1c083210a6e03cc06a4075862615e41f783e315ea073c031883f079622542fe88f511ee23e467e84130bce0dac57b864909be2bb403a8dc70f261e6c4bb86910d2e0d645158dc3124e2ef43b48dc89b8f2bd457b8dbd1422242c2a38b930702260429b85611b8d37265a4834c9b872bdc3488c2894572bdc49788c31b8525de57b897714562bdc4bb8a890d61371e6dd80928597002457a88951b8e14bc6e485790626137c11482cb03920e5c28a4dc9931e2bba6e3caf70c922bd44a18dc70c4e1e5c6de88950af20c4c16484df19fa14c45528093039228644ab841d06a230d41e38a1109ee19b26e3cbd515d9371640d8b829b8717a45c94dc197ce2e2a6dfc087023e07c20bcc26f02f207c26dec049008e19826dcc1c30c5e081c6dc4dbb883a1f9c1ab4db98a5e116c3424c5d95da1544098820e985f025c05986b8968712e424544b5896a3172397c6110e5e335243ac6910d61))) (q (ReplayFast.packedGroup 6 0x2bbc05387f9081a274c320860301ea172c0ff882703ca19aa1b8c7870d361b621b6caf70d2e273437f436384f627e21abc60f13f50b2e3cb82ca866b256c65a41ef84ea07ba193c8570a15022e564808a85ab23e416a43258f1a2bd2191caf5154a2d8217ec41d0fce30d2045cac301150b461688aec85b7147c52f42298f9a19b2045c08b15cd03d657a854719ea0d62045c08b088611042bf898d045203d4045422b951e19fa114c313045215720f5c93f0bd106be44b8aef0f9a28b43cb89310c4e14f461b818d14560f0a07ac42f15ee2bbc3e68a2d0882110c4c6896f062615fc26f89fd094603d41cc8557008a009c35f881f0ff2179c0598bd515d903d657a842f15ee10e44fe8bcf157a27b455b86c912de2bbc51687cd012e1104221898d062615fc16787ab13ee179c1fa89bd081a211c2a380f50a7a108434889c1126218746af833515da26042b0809313421a1c3b287730cce19bc17e408b81162b9a07ccaed17f62f3207acaf715ea125460e861d069a242c4e0408b97aa03e463780f50452137c2bf8397062631a44fa89e507de022c0d785e7014e0f6a0d7c0b315d903e607a822915ea0c4c2bf80090bca15840d7852f11e2147414880f8835f0c4c2bf8af714321eac2f3808b15ea17942b08acb01ea0fbc1ec864b04522d0c364800913fa27d411581c309ee2f3c0918b4905b60c4c2bf80f5190e137c4fa808b15ee28643d585e70bca08ac05986c907de0f6432589fd038613dc57a85611596048c5a48bcf1a06102420284b500121d643ad8a110796188c0d7834d03d618a4099851085b7291406d8691020e0d3431180f88523189c576422b89be0c4c2bf8af714321eac2f3808b01662bb207ac0f515cd089e06d810682f31f045de416194e2095a07ac3130afe05844cb8af509be2bbc50f808b0d9214bc0bc839518de0e5c4fe89f50ec603d426f831318de129c1ca8a1f0d9206fc0e185a51a06153c2ab898d1a020da4636832714be09ac10840f595da0a442f38949154a340411581c901ea2fec2e489531692178c26440f595da2a943138797014e2f345548d7b026603d41134291862615fc55e89f5156e14bc4cb8af515de287c3648aed0f2e189c0e485170ac21fc447c82d50bc62aa42e487010e06354a115c7731af630da113c7d9069503d65778369008a009c4e983550d7e242407a421189be0c4c63784a7095e03b41ca852f132e06fc0e185a51a06153c2ab898d008a009c63686bf18960a4452f84d3077a02fc5ff417995ea2bbc189857f059e1eac2f2851d0a2a179c2b08aed03962f343cb8627155212a40bc87f10c8219143af87c10a8e0d341368a4482c32b9c0b08bd515d905864fa89fd15de2bdc3e68af501162ef4045816115ea189c189857f09be27d44fe838b15de2bdc3e68a1f154a24c405980970bce084405387f88423084457a416195de2bdc3e68af5062615fc50f808b059e1eac2f285e70ac22b2c0b08aef15ee1f3457a857f0f2e189c49884cd05b50586576851d0a6a14cc4fe89f5157a2f3c35881230ed21a443c984128117022c1cc822a82472bdc485882912f61772045cae713ea15fc1cc83130246022c1f787ab080a2bb428e85e50aa214ac29a854f0386340c57a85611136225c57b8009035e05841e588e503d6144409989ed13b105862bf831307de0f6432587ab080a179c1148c8709be2bdc50c86c9001203e41b78161020e04b41a684a701b627f455b8abd09561b044148b490522001c4858c670bd219c433441eb86c21b0441e41af8afe0c4c1f783d90c9608a428e85e50a6a070c57a856115ee1b2400487cd00722e4c06d8691020e0d3407c861d121627f45a4408b862615fc045840b015e3212045c123073200240458ae681f31eac2ae85e71aaa2632045caf50c4e1e5c2bf85e50ac20c4c26f84b507de08a43d583d90bce102432580a101260f0c6de8667083a0b8c42b835701160d2c3f58363094e145419183250a4a0cc407c826b019a01a40f58b97189d048e4fa8af715de1f341cc857f15ea226c44b83130d720e642bf8123059e2b9a091caf50c4e1e5c57b8aef0f9a0e642bf85e50ac2225c26f83131432002409181cb17f61dcc28a84f70d8e1724292852b00722e4c5f380db035e179c3d58ae6835f024c50886611b7a107417182ef0f66173c2ec8359103e27ac1b6837706e20e142048ae706e624ec1a789cf16060f6411381af0d022632091caf50c4e1e5c57b8aef0f9a158444d889709be0c4c2bf8a190732002457387ab0bce024c20e82e3012e24c461b834d02460f141b485c90e62068c3f589eb1342207c27b88328d732bb428e853500722e4c3488a25186e0d3457382cf15ee272457787cd15ea15fc50c86c90f56179c4fe840d157a2d243a1890b0f26187433786668d0304940a4467f95ee28b461f40538d5a014c1a741bf837e320a331c6691722198a105c20b040e1a12317c1650b02129a2ffc1b1069d17b637086e91145155601f83548a2309fc66f44e9927213a2285c41d0b9d140632489430a010b5647a85470b960b52280c67f113d07be0f78ba489d32ad4539881c89a72c0c625826b03e913362c88c3684230c7c108840d15f2339a264c5470bb2107431844a98bce102c5f144878216049400b44739426283222dc6f918b110ee329863087db) (q (ReplayFast.packedGroup 6 0x1eac57343f18bce250c1ee43b1858e0ec2028c93b07e1013e027805107ad060e2638a1f0305046e35e811a8ab3345c57b44f198fe156c6978d251ad613c459e835489f713e427d452b87d6301a288c52f08521452285cdb3093d141e4e88ee483030604574450580c606fa27dc4fb122617ac2bf84ce87eb0fd457345018fc6246a277ccab029a2ba20dccd391a762bac0dc85fe83e7072c37c81f285e30bc41ac408581f6021464844d395e2201451e83fc899b1e4c58244af89de2ba221dcaf50fce332a1fecaf10fce25242c6438594a2294c315425184c206f41284377902e2f5a1aec92f17e90d5663f855b1a5e34942c3863917ca35842ac83fd17a61c8a193c16b0ff50b6e63b888106990b460ae84b9094d09ee57a8aa9149500261898008845708ac57b425d8f221eba11bca65110e1042113caef145a308210aca3f0d7a28f45064211856e014a0dfc119175d00260048ae682f315e4167408b86ee2b82004c00909be022c168808b02ca08540e58009085e137c2bc86c9072e0e5457a8997094e12ec2588aef02f21e1c37686f50dee2bb405583690b920d2c11386d282f3002426f842f02ca15e425384b115de12bc25d80ed15ea022c1ca83970d920e6410a81cb0a5e08dc0df834b131a0da46368179042216942908b230a9e134a11bc0090a5e137c21781650af2129c2588aef0976265c57a808b072a0e5c3648399042a072c57687970e0a1c24381851718ee108412e8237009201144a98385069508de193827b0f0a1e2c576825d001210bc297821503961c1428b84210e06137c0b28579094e12c4577870918ee2bd431384bb0d92022c1cc82371912102c1fa82db083a133461a42db8c62024c4a5843b0ca62fec4488500846f2bb41aa8aed001210bc297821503961c0c26f81650af2129c25887090976022c1ca83970732179c5768aef15ea02ac11b836905b50d563c2878b04ba0024217852f042a072c382851708421c0c26f81650af2129c2588aef0e1231dc25d8af501160e541cb86c907320d544a5843b17f60e143e0834b131a011401387f918090d5657a86270f2e36f42e683c3083a215c640427b814e2984636827b0516297c08083bd19fe02aa193caf50c4e137c1aa8af50bce0f146de83270b990d561aa835d12921d5a0bcc70d0e1e29642d98c7702f114063e0831e899b1b1c3f08bfa88772bbc57a85c912a617644f5841d112210ea16dc11106950976004842f042a1c0c26f81650af2129c2588aef0e122bd404583990c8a274a045c165001210bc26f808b0af20972045c21501161bb45768009085e140437b86f50f0e05940e584df0af21b2457a899701da129c3d5851f097612c4257840516062bbc63b80ab0c8a17244a986d5009206d432340ab8a7a274a045c165001210bc26f82db0156002410a808b09990b6e57784b10af2129a055c0090a5e059410a81cb085e022c26f85790d922bd407684a70a2a1eac25d84b1095e29543828a5b0e1a1c3c52c840508122bbc5768c770156147c16d8a0d09a6001c51b8a3b00e201bc32988a48a031bb4576856f0a9e2322274c89519b5133629781cb085e15e428a870d0e1e140457a44c998a611a21c2c36f13a50d464b98686842b08542bc8009085e137c0b2838515e90b462bc842f18de09761c28af4842b2b9c57a84df001210bc2bc8165094e1b24045835105a21e1c65589170df6029c576828718da1ad412e82150732039429084b514bd08562bc80a718da10bc3d5840904290b465ea82d107320d440e485790012098457a84df085e059425384b115de2bb46bd80a70c4e2a946368bcd02661f642ab850706d21fa430689d2896b10242a7857485a307242bc80090a5e137c2178165094e12c425d82cf0f5614542f38db517aa0b421a8c00902ca19142bc84b50c822bd426f842f094e12c457789d317aa35ea04fc355013e0d4225ac52f15ea10bc2bc8399113214f428e8d7a89571074428835085cf0a1c17344218ac22bd21c2c895094e263c4eb42178f2e085a191c6491955048e522812285d3250c06542e595ce09bc68242cb95ee28644ab836c855f17e443c400980122b9a134c74706b106be1f78557180d02ce550858e80132bd40048af709be28644a1889512ae02cc5ea8aec80130abc1348af712ae06bc0048579190e28641f782cb0bce029c1ed42af97aa2bb2134caf712ae06bc00484df0af228641f7864b07b6179c0598bd515d906be00485790732325a065ca1104d10026573857915de002457a8895131d02ae3c584e880132bdc5778a2d0f9a137c00484390882110c4c680ab08160b3c64487f918de155c065804102421afc17488270b7214145e5809f05c902ae0048441088626344b784df01562f5457640ab95ee2bbc3e68a2d012e2bd449880ab0732155c05983690bce274c381838481572bd457b8aef145a1eac4fb85e707ea06bc0594009874600245ea8aec80132bdc0e489570f2e2bd457b8aef145a1f3400484df01562bdc57787cd145a025c57a8aa512621b241cc80b30bce0e143818c771aa619145a4895301ea176420e832281571eac27b80ab0bce1ac419280b301b60b8c4b881071276104a055caf70f9a28b404b879715ea189c55287ab09ee179c5c983250166268415780ab0e4d104e4c683d8870b1e5c57a8627154a) (ReplayFast.packedGroup 6 0x192c57686490c8a19043ba8d7b15ce19445788949069a1f942bd8c41064a2bca328c34d0fca15ec189860d15e60c942f383db07de02ac577458990e61622218c4430aad043e1a58431021d061e0d28115030d17fe577892d18410ed616283b50749160e1c585790cfd14a6294858284270f2c313821285bf0b7c1a745e9945e104450684b11a9916ae00488c915d10a461438281052219822b5ca3d1401143e180856a8a0725a451e8b3488330a4c1ac43d58bfe2bda1e8caf50c3e23ec54f88991b02305a167ca9f059d0ee640c8d7c8687106428c42cf9132257c68a42a5947a2bc2150cae912aa1b4a126cac307a21ae2114c00915d108061c5852a83fb2b9c07385e9069d06065748115034a0602014c029069507ce0a884da83772a9c57a41ab85920caa0cfc16f028e32ca0b5c63715562bb2027c4430a1e1104286898d009e0c4c4668af100c606ec41f404f82d610bc57b87cd14ee140c287896f035607cc0b5804f0356202c0cf8443088226342178af714ee143c2bc83d518a22bd20f9cae9045628b4358876701b609840f841bb87962f0c57a41ab83562a6c57a41ab885e2bdc0b58a77088611044c68c430af2143420987ed00e21f34281850f12de06ac1158a2d0d62036c13081f0835710bc0cf816b15ee110c220898d0af22bd42878ae907aa275453b8c32833f05ac2868579033e06ac09a8137166220440fe41ab8942013a0cfc16b03e62bc4189804f102205ac0f98af10626013c0c881bb034606dc286850f088611044c683690d7606ac41f83cb085e2bdc3e6896f14ee22cc2bc8d7113ee0f5c636855d08020fcc3eb87ed15ea179c12d8a9b0cc219a40cf82a111f223d457b87cd14ee0d0c1528653156a28a41ea84fd077216aa0cfc19f15d228b41dc8a2d045107f61678af083e72bd4286850f088611044c683690d7606ac41f83cb1292162a0d5c36900c61aea0bec56d0b1105ae44c8af4809f05ac2218441131a10bc57b87cd0a06143c4b7857902fa2ba41ea804f0356143c2218441131a05ac217857912de140c0be8ae915860f520d5caf5177a1e3a027c50d0a1e110c220898d02d610bc57b857912de140c0be8ae907aa242420083eb0d6601c441f83f307ce013c56386510f72249a027c04f1586067e2f3850d0a1e110c220898d107e0f2c2bc83d5085e2bdc53b850312de2a745768af50b162bac5cf8af102a207cc26f8409189607f410081ab033d05f657b87cd14ee08ac51686b100c6036c13081f082d7110c220898d0a1e14342bc816b11322bd20b5c24d07de10042178af70f9a207c1f5842f15ee29dc3eb83ef088225bc20087cd04b605ac0be8a1f1b8105f657484010f9a09946c8803702fa036c6af481f942e207a126c90902d60984126490987b219241ec83e3158e3682244c4891a7202745488d131a222d2c69d447995ce00dc23c4907901a36aa091c12315d10b5616a8ae88e8f1d1c57346e392c2369a118c6e30461240e5d18af4835f0c040d7437f86fe2bca351cd8f15ed16e644a8d888237047408d44f182761a8a268c4d109e1004600885b885472f1415144fd89fa2ba2478c1711b5d213e09e884e91d322545464573915215ca38dc1350e350d4638683508a03256c28048e592b618a2243c00f090d23261818b429177341457348b3944a2bda44fca6b15ed181e3038af2912333ec579487b90f62bc22f9c8971a01037e27380de81cb22640724017801e005a17fc5f30a250b8617f82e08957179c2554887862a29720e0c1c11a79105644d84148d5f0fd435748818046007c0dc48759b0e0d3242bc03511a5214651b8982908b00dc067483391ce060240bca3d19c51f6651e8cd08e7b23a4574442188421cf23e1c4b100850aee15d8af28f83029c57347b3936217323d7ca8315122c123c8c4e714111246508835886b712441ad45418a8221823c6c78d061a2d0c601478d90362bc23b9c2c909851da64668c428ecb15e43afc42f132d1d6e08e834d18ee30dc4a9475985920e9a31ccc8f15ce327c31c80a91a7234ec370856101ed1d5e0a88ae885d72bcc16388de85770aec1d342c185820bac3fe468d915e22b434685ac8e8f2bcc1f580650e6220241d5807716ed1cc657983eb00ca0e9a351c6a3155d1c6e5788a3d18f51c06579853307160e9a34bc895131d07de0e18c4b03ed12be4b4869682f72ba41378119095e2d140bd44118822281236bc2e7168a0662361c96f085e28f459341978266065a355ca19142e2ba401a8aee8c9b1934355442b92be330a1d6c06507590b86170842a8d832bb453286ed0be11ae63648a988d2f2b0451e881b17311a065188afa8cff14d453c851c8ce306f40af811111dd19be130853303922d6a043c1c90a66021a336c903120e2c12335c421153e144a314c7c3177918360538d7086a31b0c1a8459b95ee0d3c161859a87071be45db437b80621ab21bcc21d043e0de41bd8383069d180e03880868bff1a6c58045e980d620222f2ca6715ed031e02e80c68bbb29e44548b9e8bb3067409986470b9f2bb43cb8b368b4315fc2d084119792280a1fbc6fd10e908de11b8885082103c6573806b07ee03c4066459d869616742dccb8118310b5e2ad8aeb1a4e34bc16b45b39ad21d546c28aba8aeb2bc44a0881b0fce16322b7c3b7195d15860d88aea898f))))) (q (q (q (ReplayFast.packedGroup 6 0x54186855d15de0e345798a67036e0e5c3d585e7037e0c7c57983b50796017a1dac13f15ea162c57881db15d22bac3b2822d15ed0c7e32483970afa005418687ab0bce192c5338c371822018c1e581c9107d08b6561878e83b7002457541bf86d615dc1cb8af511322b0c07280ab120e20345da878f1a8e1c3436681db0fde2bdc51d8a3314d214bc5368a731512108c5748597159900563228af5071a2bcc44c8a67037e2b0c00a41bf95ee29dc19a8c3282f30c242ae401586d615dc324839715ea0e3457988990afa00540068a670c962f1c03187eb00be14bc0df83cb15d205e457a8c110be6179c4e741798b6a0d344aa8b9d0b2e0ed42c5849515e2230c463854713ee0fbc577831f0d72079411681790cc50ed657a864b0bce1abc36284c715de1ae41898af1063623ec4638a6a871b01940068013072215f41b58af514ce192c5618a8d0a0619143248a811ae20e341f584a509362bc4577886115d628f43f38ca509a6196404985a915d2012460885c10b6a1f646bd8af703b60184323852d076a239a546c57d0c960c343248c408a072b0c0068013072215f41b58af514ce192c3248d7107d62bc41f88a3d0a061f8c32c8c109513005400687eb0a0908de51d8236950735745774a6f94261fba32cc6590cae16323ffc99b0ffd02360468684847f08fc12c872a94d715b418f4a6795362bd252fcaf718261a4c4cf8828941325ec5044a5d8042006413086ad00d206f43f44a59986e359a52bca8f19e518ce57a88970c65262e16487cd1315213e09f85ad109d295601b80350da51e5657b8a8f0f29256e4ad8c9d05662a52426c84d0b19094e31382528c372bb437687970c35294e5688aea94a3277c5c543278af60c9a526c3ef180d0bae57983fb05d5290e0e581c31af528fe573806305c91c564ab87149467018c41f81c10796198a4e3caa518e10e764e3839c946329e41a146778cee2bd2515cae9027204d451685c9054128a60dd8a9b05fd289e4bd8c648e8b1d141118aec944b0e6444c8514941315f4632433d9c462bc440a8871067a24923cdc2c3069d02ce521879b157e02ca502c1c116c927e66138aee93eb0fbc1808c88849f160412749ed901a23924f1c71115e1276622c84611999275e1fa89f68ac723f42b1406d8032008403649d5997a2bda3dec7e50f79218e57a87e717a110fe26286c915d10b6621f82d88ad714544b7842f0ad5205640a886316de38aa4e9cc7f0b0d15962b28571160513b60e9888709d905f6186817d15dd27466bd8be093970c5457847c995ee1f244e58406939f1b1457749c195de25465b283ef0825101e4a88af681a315fc203404d81a21edc026462b851a0a7431549b79536226453449a7969a2bda3cacaf712b61e52042c0d109aa02123e1c7c315dd0f5e1eb85e70649268e6c18d968653285c194447b862611ea330c6e90cc126662c3863886ab349c5758ae91a260d524c7ca3d10362cea450c8a10dde30a21f2c80f07c916c650c85b0888f1e0c223498395e220146d145898baa16224bdc0a715cd0ca63558a2f06522bba410c11d15922bdc4ab8a190d36330c5dc8afd105230a44cd8c7316b90ebe33b83ae900f201c5c98821145e1cf2248c6270f2e1242426c1e510990ba63cb862705d10bb6313894305d91246334894304c612424bbcaed0f2e189c55443298652254a2aacac319590b7e578853709c6155416f41f983ea07e429a8d72916731dc3bb8771140511ee186830111650a6614c847a92e318744854953945e1aac19542bb95e601bc29982ba92a320845ca8838928b1a6c36e493b901e285c20847238e2e18dc39146ef8d9a1bba2c7caa10f3628ec2c74197832e304a1aacad106a9112e225845103e124d651e8d6292372ba408c8cb08c6b287c31a491383762a6c28d490d814e2b9a46ecaef07f600d446e49098962137c25348ff95da1c145e642b985720b72479c1bb153e146a0a2c16f028a05c457a8aa501e9235e44c889d10b51cb657687450e5900ce0198be8888f1e4c223410b82162c62459ca3315dd056e21c815a852b0a5414d871c90e71a6c15048618bce25145b6485792920f0a40fc85715d120460dd8a9b16f113761c588d6844f172411344b58fbe23fc4304285850a137425a47ed91322e3c57945cf80122932129c5cf04a62cda3ebc60f0c7d1ee64b585f28c6b203c35940a395e2186c19b863515590046051802d00211d9e0e186848d671b24564841083bf25ac4118a0a83bb077c0ee81d5149e155c0168aed014e0e2c1ca8af30a622bc42ce8aea8cff2bc438d863b079119a631389430f2e192433346618dc2318c0dc465183922cb226cc70517f902b636483b7015a2baa1ffc3db0bce0c921e4ca3d0d7a281a026c4d5009a25321d9c26707650c6e5d68af485a3278c2b6415b8972056a0fec1bb153e0bfa0adc30309b1021e0378086821f0fac0fe407d863a0c6c466812f021d01ee18482d080ab192c2bd8c650eea192c5768af5154a19243228641179a35ec3138ae7069a1944578894900aa2bd45768775154a2f34099815b0886329a02ac6610fca0004573826515da1a9c552857b02b60c34466831d0612077c1e48aef04ae0a2c02a8af30a7a17cc47989a711f62d6202ac39703be2b9c1f583ff00ca278402a8c1500f6038403e466195ea) (q (ReplayFast.packedGroup 6 0x223c561823b0de62bd2106c48f014e0fbc364878704c215f44b28967076a058c2ab855d16ca018c02f820d1a6a2bdc21385ee81330264130857f15920a5a259cd6b0f6112ae5c0896689372b0c4af87a486ef0df463f82d6852f259c1da81630aba155c502428386ee2a4404e800b09362bc41418377052d126e6b08d6d0f3a1fcc2d98c7f0e5d108e5768d770c6e268a14bc30112f62a4404e8297190e15f464f855d07821cbc1be8d6f0fe612741308aeb076b057c4b34283876a0ddc2558af1052e0984141837715220274005849b076a108c2478ae8893735846b6879d0fe616cc63f872e85072bb414181bd093512ae64f83c10e5e2a4404e8d6f06fa1fcc3aa85b31ac21ec46b5848f1a6112765768d750e76268a24dc57d0f3e06bc0af8aea891f2b241914423989a2baa1efc2c3065d0ed61bb8a91013a367c2db837d093a1cba1bbc37715d50e166bb8aed001618dc3d0437d801635bc3ce4187898a061a1bbc49d0ab602740058d1106ee35bc3ce87f30eaa0afc6ba896486ef127416b42bf9ade360c55d4297801a0c140088aea848f0f6c1e28af4847b35d4576800b0f421e7439d8d611ad908ee579838b05d508a6578871b0d7a28f431d8a00839b2bd43f38540837f0c04189863515dd06de2a78c4a836700243ab419591322bd20bcc9db0e8504be09782be82bb22e445e840c82b7139c24d85ba82af2e14574411395ce166464a886c81bf0df46544015802a2b9a03dc8191779013e575828702661b5a00acaf50c9606fc2bc811315e205e457b80150c9235c45798ac318b100560898af1037e0054325807b0c92013a03dc70d02f22bdc0898af1037e005457a864b032a30dc09c80010fca19240ae8a5b0e1a1c3c2bc8d7106262bcc16d8aef097227d44648157006a056c03d83ef01bd06563868c370e0a2bb40e5817915ee044c57881bf0af22bd432587e5032a06cc6b88303091e2bba0d9c1bf0af2044c57881cb0e0a2bb40ca864b0c923102027c4430af235c40278af281bf037c196419595d22bcc2e78aea82f3044c57881bf0af2192c21786491ae20c4c57981f315d504fe0e182b6822728f408981bf036604fc2588ca515dd04fe089813f194a2bba09fc1b702f2192c57a81bf0af21f9c09f8195022606cc2178a6707de0c240e685cd12d22b0c2978ba7018e2bac2d58658839b179c48c8156836f192c57a81bf0af21f9c09f81950226299c1bb8ca515de055c2f385cd04761af20bcc1bf0af205e46858112832b22a43f6823d0b5a06544a4858c82af0fbc18483da822704fc57a8113115a30da089caf50fce06fc0d9813f1586055c57484b3085e044c3ea8c36827f0dbc0df81b3085e15e400a8af50c96233457586490ed22bcc0f9894915ea06fc0d9836f002a2334575864b0c921da457989730e1a2b0c4db81b71132299c0e68805027d073657a87e7039907ce4cb8228839b28f44268246836f1c3436686a512e610bc2bc85970d0e2ba414b84b303e60e120d9cac30365013e2bc84410a1a013c4e041b395ee055e4ac8af50fce06fc2bc801514ce192c51e817917062ba40d98aeb037e15e40bc8b8315ea12ec50b86ab15de06dc57987a3026e055a0d9ca0d0ede06cc3668c590b5a2bcc1c18a690a6a32fc0e687690c9e19346cd8aee836f06fc00a8ae90c9619346b2876882f32bd432581b704961e8c579415794322ba435581bf13ce12ec2bc8af50c961e8c2dc836902f2055c46940c795ee2bbc57982c70716031a0e6c1cd17650c7e21b8baa83b71ae457741bf8c8a19040df834d076a2bac32481db15ea19140df85ad0c820d3400a8a670c962bbc57a87e507de0c0411885e715b630441e5800107be2bb457783ef025a0c7c2be89f687bf00441a543b595ea1f9457888191292170451e8658871b15f4306431f95da0a04341423187be14241ed41db8c8a19040df834d15ea16b40558c7713da2bcc4278af707160fac16488de837f04fc3868af51af619043228aeb063e0dbc00a89690d9a2b0c3fa8a3d15e2074c5758a3709ce1c3457a8d7b0b1e299c5da823111620e2c2ab8a6915e6221c0228a6d14e62ba42cb81bf03b624fc5c684ab18ae0b5431e423186de192400a89690d9a2b0c3fa8a3d15e2074c1188b1115e50c7e126896515d104fe1b786490c8a00543258aef16ca0c7c577836f16ca1c3457a8d7b027e2b0c4b480e514861e3c4db8af70a6a0adc57783ef0afa15741308a5d16e600b429b804d130e2bc218fcaf307162c4215ac2bd056908c64b486cd15861fd451e8af1176a0dbc00a81d315d628dc3868af51af608c44b4870d15ea2b0c4db8a7314da22646bd86cd0c92163c5338597037e076c2f3857d098d08c65048ae883b72bd456588a30b96108c11885f51116315c36a857d144d06fe57a88990c96196c32b84950ec215f463282d4802b2bd4533864b001a004c1b5857d071a2bcc44c8649072e005418681b70aba1eac2bb8aef0bce06fc1da831f037e19241cb857d002a0c343d585e7071a2bcc32b858b15e2076c00a838d15e61c3457a8a67113204fc1b581b70aee2ba42818af301ca2bd2281cac30f1e29a457b853515110ed656180e5015620345da86cd0f1e351c38687ef15ee28ec32b8a690a5e173424a8a73151226c43298ae90d121e1416a41bf80260034324857d0c96) (ReplayFast.packedGroup 6 0xa54315807115e20cc410d85c483ef151c08283730c1e151438e85390486125418d85e7121e2bc4180894d0bf614dc4c681278ac2049c0a4410586b2242c42a404395de0c041f7857f008612c40828459087e117c22e84c5097a0adc3428ae90652088410f821b085614dc4a681f706020fbc2bf8275017a29543488985173e08c42b241f7965e07c45cf80b90ae207dc386823080872bbc18083ef09fe0adc02182c308ca1a1410f82450d59010e27f8aef06020fbc0218d29199a0cbc574835f04221ab413a83bd0d92286452a42318e1e10146148230848b14dc018c031129905561308aef12f60b3c5778301048a0e240ac84c5006a34a40aa89d9057a163a1c4c97b15862bbc1808ae908562bac0af816307123164386870f18521572167c5a115861c14167823a8b432bb44b38aea8b1f14141a544d98c6e13622c6c3ab007a2dda2c5cd2515260c8a2c3c92b124d0f0668d8a9307811606473834f0362055a2bbcaf50c3a2c1a2adca2d14f514365798a8f10b9089e1138aee89e32ba451684f08a171db43bb87248a13250c6de42f585e60bd43fe437186e22ba2281c4270ea9140657a8949012513c62e4824e89b335d468d446b88de2d8c23544d195da35dc31b8d7f1b250c8e1918cd51a4e3512263caf715d230e418b85c90df912ee1be8d1d14a634420cbc95d032d0eee25983ba896b38fc66b449f92ea38b224ec925102912266ca849e890f12246b7400b8912002a04ec09d1ad9109e04e8d6e8837027400540a98152184a1e0c0a90da10df60548d6a866b31fc308432387821842182ca2d083507e63f481f885d30ba457a430389a21c8a03ec15100f90bb639a890285af0c0c484407b92d601ea15fca5715e50a461808a4c80db007c0364283942e254a12ac2ed15e908f625a8af4842f2a2c5ec420d91521fb20f6c957102d052e144829080230c14008412f829604ba0adc30d02b507763108703119d06b655e858e832720343dc418f826e1c6a0c3c8010a0103be44b833481c7057c243409992f6085c564818f1a22085c2bf8aeb1a4e02642c380e3078102660c78d111522027404c823d1aea2bb4575818701de349c69782170afe335415f8da5198a038c6478cba8133061c10b8aeb0131061e0c78d111522027464f83c105ae35bc1be8d270b0e2ba40c3849d1b4a18e46624187831e3444548809d193e0f0416b8d6f06fa349c2c38aeb15d2061c1068d770eaa369431c8c5e831f2bac0a68265042e1d8c3be857f030e0a0c7088ac904aa077412b8323031e07744b2861b143e053434d8957032618342ed89e283272bcc20d8b410b9606b20c7c265006a0fbc26a88bb029a28fc0f68b41031e064c473801705862d944828d0c86472bdc1158af308ce183418489e2842f2bac10b825598fe072412a421795d60c8c1418e110f0e085c57583230506384421381d5143e1b24407897b11aa15ec2d04427891e2bb210bc965143e1b24576821700aa190432284270afa029c4438d7106022bd4579855d06de02aa213caf1100a1042211c94317c2249a191cc8f18fe156c04e8d110e5e35bc1be8ae915d60a0c7088d27097631fc6888d270ab60274397837d15d22bac0c38423050638445748cab0646197464384d315e9108e21184271ad636941068bea897735dc3aa8da518be108c07780a90afa0e8c31a80e288371a6c48587cd151e264a1eac80b079b229c472438590062d4a14bc6c9143e104212ac55b013a0b5c1be857d15d234c425d8965198a3692127cae90f0e21ca0c3c18715d60a5c12a86c917aa367c693848915d62bb46ba823d083634ac15f82d70782093c64f4255830e349c2448aeb070a367c1e6838504a90f365768d75047a106c69582bf05ae0f041278c9e84ab061c0538254870b061c5758165052e31fc16b83851a4e1e1c56186f9014e160413081c907461ad402a8d1108450e160c38d2709122bac1be84271ad636945ea8bea852f061c5758bd50799061e693848915d631fc16b837d0a06131c5618d27091231fc16b837d0506384450f87870d920a5c26382831c22061c4b486c915860e1446c8af1190d061e2638ac30506384450f86c90cea1e1c37c8c8f1a4e2bac64f84231976344401a8265029a142426c8645111e30dc28584f1105e03dc0c383d48a171b24561824d0c821362284caeb15da259214bc427083e127c62f8d7712d21ae441784d907aa0a5a281cae91a62109c6b5841f093e2fac4b244c795d61942211cc7f13310f366938489079a35bc1be8d75093a31fc285841e835b06b436e425595d60a040b28254870b287c560880f14050a0e1418d13152202741c2828308461fcc2be8d131522027457480a715d60f346328d75057d0e161c287f30eaa344c548809d079a35ba25dcd13152202745748aeb079a35242138c9f07823482211c2831a262a4404e83cd06f90dde5768d770c6e1e82141c2831a4e1222141c00b0976108c1bb87f3098e0a0c5ea8aea898f35d415f8c7f05ad108e1c287f3084635bc63f82d6897735b43ce87f3097616ca020c02d02c60c2c02044bb98fe0b5a259c3c10ab50e26579838905d5038e05383ef193e0a24530816302be155c2ae83dd16ca038c02f44279ade12ca141cd6106ee16dc6cf8283084e358436487871586126c26c8af7052d109e1068aea852f))) (q (ReplayFast.packedGroup 6 0x17542eb85a9069a1a3433b836f13aa1da416483ac863b0c744824539815a104a0e8cae91a221b840e84237967608dc4234257850209944bd81d504ad14860248133033914665768a3d16aa2bd2249c5f919de123676b81db091a124a210cd2f0b150cde5768aa5066d0d961c5858308420cda194ca3d12ae285c3f38143028e0a4c34c836509360ca21b2c29308420d9227fc7770ee210420e5c1cb0df23262261cac912ae130c49d4187914e061a26dc80b114e18a2261c1a104dd11d60ea897b11a90d960a1814712410a4e3f38a3d13860a4c23a403195de0c041b2803084d706cc13544b585920aca251c3010afa25ec233449f8df22b1c2ee449b95ee06ec4cf80b91051122e68e84d088e70c4c2bc875e868b0d1467840dd81ba130a232c31309151186402855488bf242c4d684070a6a1d6222ec98d1ae11166407842288af14b46a8445580ee16f221fc309054910ae3648472884b0f2c21d441994f215ca02ec2c70a5a017220bc1b5066b2bcc1fd806506690f7e6ce830a85c30b842b141b79c2a06da085ca3d02150f262eb8168877b02b42ae43af83c6071c36a438995ee10bc57784b1071101ee44b807a87130c2406343859a3a353a1bdc3b902d10de620a80aa86cf10b41ac40c38626030a0dbc49f036d0d86164870086bf28f45f642e78c1631f44498d2d05cd0d6e21b85e4867f1e5c02b42998532174219acaf3058e14b41d342a5861a0c041528a00866325bc65084a314010cae0ca8a68865310bc21c89bf15ed0c6e2bc8840861734b459f84b485cf39bc5ee84fa85af105c35042cf86ce253215bcaf10fc62132159c06f14410aae51e857482272b9c2cc80d7022600dc610429598ee27e213ac6cd140509ce296851c84df0d345f087e5175109ae21782d6848b0d3408e8c468463059426d40c795de2bdc579852d07d2031a083c00f11fa041a112c1c70ff908861c28af4841b0c241f78579082508264a186490f2e30ea0fdc009110e2ba20fbc5351461013e395804f0e5107be1848b3283b7312443b8aef0fa22bc205ac0b5188a2fba0eccaef069e14dc018c3ef006107466a28d1a837b198468d41b79a5a12d45b78e26836b00441a5417b99b230b4569415595de0d7c1ef41498626137c31741278e560b9c169410b8d7a2e62061c30d0602076a058c33519aa349c4e940ad95d615f418480b115ee0c045788a3d03b20c1c4c6830b061a02b40e88ae8817314d453c8518815b02b438a40b186020c2c2ab8b6503b2014c57580b10a622bc2058c2810afa2bc451e836b061a2bd43f389491022213404983cb18ba063c30e863b0e2626e429d841880a72bcc163852d0e61010e0dd85511385004e57780b90386004c57783ef00860c04029832b058e2bcc22789d901622bd4061857d1449030e57783ef06020cac16389d908ca1a1416480c315d502e636480b881872bcc547895702f6221c50c869b0f0e264c52280bf939a242c2a3860f0a1902e64758aea80272bbc1f780430602014c19582c715e60af4227846508ae0b244ec80b101721b943428a8f00261a1403181fb15ea09cc13580e5017a145a009c34b00261e1c69f40138d0a0d941af8013017e09bc0fd80690a6e2df408540bf92ae2ba450c869b06e229144c981270e9902f62a5854f06c1014e2978aef0d7e00d457486c918721aac1f78043060202c405c836506be02f406d81170da609d402981c2817b2bbc35f803515d21b2461c83ef00860c04058876681732bbc197832d16e6118423282bd006a1afc3728ae90d0a1b2461c40b195de087410f8537065e0cb4161837a80872bbc1f784b10892116421f845f08ba130426284bd15d228644ab8149037a1a14110821b0086145c55181bb0a9e06dc57a83790162117c22c814915de12c4224843f098a2ba40de8685097a13040218517036e0e6c57a854f03762a8c4ab8a1908ba1e2c3c281ef01722bc43f3871f147a2af467040b18162255c57787e7147a2cec4e1830d12fe29544a640b195e20c045b48331080a02e435681f1017a030c05840b995de13041bc821b044212f41f7830116d20cc420280b90d5a02fc058c425016205542bf8ac918d9055621f898706b5010e0a48aef047612c42628ae9037a126c0ca8af115ea010c0aa414983aa2bbc21f84c515d21a6c2588a190f0e29541b88957097a130422e845f08aa116422483ef03ee1be437a86f70a2e0f242a5854f15e20cc4180894d036a2a3c579838b00ba14dc2b082251a6e05220dac44908b207dc37c851715ea2bbc2588957087e13145748a19037630e41b882090d3611741f781b50afe2dd4661819118e60acc3f282ab0c62264c4e68547075d06d60fb86f715de12c44ab843f098a2ba450c86f507922bc41f7869b0f0e2954180894d098212f422484590df2145c2a7845d0a960cc461c83710376326428e8af312f60e6437b895714321bd41e48af106022bd4104869b07de06d437b86f512ae06446148c7307b61f142f38993139a2b320daca07179e1acc2738c7307b62bac1b4833f04fe06d42ab812d033107de577843f098a12c461c8ae914320dc4104878712ae12f4260845d08be115422c84490afa07dc24d8ac314f22bc40538af5041a2e7a0fbcaef15d21a6c52a83ef0a2e326428e8521037615442a78af315ea0e541cc8a8f03ee) (q (ReplayFast.packedGroup 6 0x1dc0d08957142e068c5018ab7026e04d43858a371476064c278896515da186c3768aa50f2e189c4bb8d430d82221458b41398ba60de2097cc61014235c203bc19318e61f345478957142e0de43498bb1085a264c4cd899f1342151c082863108f6187444e8076825702fc0258ac91276068457a8ac9142e255c407827506f102fe02580bf0e222bc45738af312f635c205fc04b017e078c50b81c701aa2ba45738649159224ec0a981a107ca28ec4ab880f10a2285c13a871115e22c840248af509b611642618c73126624ac12b804e817f2bcc025871115e22b9c05f8ae90c6a183205fc04b15e602fc3888af10c1a2b9a05fcaf500962b2449d81a112ae203c50b82750e222bc45798ae70986127c5f0864f07d61bdc1b58af312ae285c4c88615110e0e2c630807108bd01f65798c990a5a31842278730809f2bb4552862514ca013a025cae7009602fc03e85d515e102fe57a8ae7009604ac09d8af10f9a2a3c3f3895b017e2b9c4b2812a817f2ba43c38a2d0d3608ac515842f18e602fc115842f0fce0c6c63c8a291292256453f8304817f04bc304889b075a181c38e80bf0a8e0c14297829b051e256428b86d913e226ea097cae90d361e1c515822b123e0c1446b889080fb071c0f287cd151e0024574813903f611cc57a807d0882110c218898d041a275c541407d8b56285c4d3807d03261a4c09741398f9a24b409c413b80122594574412b95ea04ac025895b15da1bb46bd83c8825704ac57a413983ca071c50b880f109104ae0258af100122ba40d984df15da1bb43e68a8f15ce012455280bb027207940e3812b03f60c4c239813b12de1104221843118ea26341eb89a1179904ee3e685ab142e01f43778193025f068c0b4412b8f9a2a3c49683ed025625bc21784db142e04ba09cc473198d04be35181a3109104ae0048ae90b561e3450b85fe824f25ec46a40f1947a2d5205dcaed0dda187c39b812680cb2bb4376879704aa350a025c04b017601945738af307d60e2c07884410886128420940f195d22bcc65289a88097012c4b28ae68097012c03285d50c36242c28c40bb9592012c032880317062ba40248ae7063a07b436681a115e602ec1c584730baa2bd450b89570f922f84137832901e102ee57a86cd147a255c401838b12821f9c24f818717c209bc42685db017631cc1b583290d76240417f89e90c0a0f3a078c61506b1019657a8ae715e62bc43068ac915ce04ac576880f079a019409a84f102a2095a032c80f079a2b9c5798af1035a255c24f85db128619240958aed09be012463981650c8e04bc09d836b0c8608e421182fb12660194573831d0d7603c2032cae900ca234448b8a85146e133204bc6150c860d640388759012d04be639811d069a0a040cb40f195e20c4c26f838b094e0bfc28a817302ea153c29180f1080a027c473412b95e62bd45738af10c1a2b2424f85db15ce0e2c578852b0cd208240b284df07d601240958aa50c4e012409a85d9025e1e5c376897b15ce099412b81a503521d4c3da8d42825f04e4278412b871614ac10489430c922a9431387970dda255c3778cab04de2f84574836b0c2e032c18e86bb06ca26b206ac7870d92251203ec1e50449019657983eb15d228b434d86b100de0d82025cae7142e2bd40258aed0aa201f454787cd00ca04ac21485c309ba04bc57684290b861f345478a1701aa2bc420a84610ef21bd43498c13134a264a097cae90f0e1b2434d855b075e02fa095c07d0f9a2a3c032831715d2012c573896515d903560978429110e348c561845a80cb012c576855112de257c2d2804b15da15444b78af500ca01f42e18ae712ca097203ec04b15da1544579807d00962bb42a88af300ca0e2c0fb8ae707d603540258aed12ca2b9a06acae9062e0b24159407d88521372032c96f12be0bfa025caf5142e2b9c0a7842900962a3c3e68065193201f41cb8399112204ac0a7842915ea012c0328c99151e285c4be80d512c625840a7807d15ea012c097855706d205a206acae90f0e1b241d780d4825704ac024812f0aae221c18e871115e104ae57487870d921a6c2ad83af014e1b645158bf9053a23dc177837f075a18b416d85e706de1fe40e988cd04a62bc206aca2b0dfa18241d688f713f501f60a78af50096019428840779b521eaa032cac312be1bca025c14f08521bb457a8a1715ce0124579838b0a5a32641f581fd158610644af8383115e22b408e80a718820c340ad8a03094a012c5738af318820fac296838b00fa04ac032874704ca00f2025cae909e2093c3c3869b00de00dc3e78b5f01aa0e9c2908077058a012c2c043ad8c12226c452414f92ae053a12ec7cd151e285c57487870d920ebc27e84c70a8e1824286414f95ce2bd41d68555151e15643e68d5f01b61a4c18b814f15d1094e50b88050ada2cec51c8a4110a6216431688f511f2151c0eb81e3038e25e449c874314ca1e0c12e414f88c22bc44438253072e0e542ab88ed029e253a129c46115e2105463b8697142e094c4ce8b3a84a7138c21c856902a20c4c23285130cd6094c3d584b70a9215342908405034d15565738af5075a2dec579452b862614aa230c3b907910eb63768a1715862a7c20c895f0de60e0c57988b1115e22b41f5811d014e35c41ee8af10bce11846718853115a22bc4588af30c4e) (ReplayFast.packedGroup 6 0x31cc1f7878118360a7c03e8a8f009606cc3298aed002612540918619104101f65748a190d920dc43c3892315921e0414f857d1476245448e849f12ae1a6c5228af307161bec03e817f0a6a2a1454580b9160a06ec11e8097185210b45d88359136229fa082c57d03ae02ec4ab817515d21b2461c8a190d362bd40218191151e255c5748a190d920dc43c3869b148a2adc55e81ed15de321c0f58abd03da2ba450c87870d361b245228957002604120f5c36d02461bfc2a3861d0632272457287d70cc60a9c0f54191882216c40c88a3b03da07ec4ab8ae914321b243c3869b148a004c08241fb8dfe1e544cd8adf02d104be0978d7083db255c5748a190d921e1c34d8a45020a070c0728a8f06e208ac0c98a2b0f9a0c142ad8c7311f6183c18c89c90e3a0a9c3a188db057e2e3c097c0a5025d0416547869b0f0e2bb43768aa503fa25dc08241d78afa2bcc306817482ff2bcc5748a190d3612d4358417595d202ec5788a190f0e1a6c3648a4518722bd40ba8957147a161438a804303222064639817f15e2029c125417f95e62a3c0d98aed0386075c2168bb1020a04cc307871d0a8a090c0bf8b29129210ea0ebcae90d9228f438a8c3903220dea0d9ca8f12ae2ba450c87870d361b245228c0d03fa1824478810482ff25240bf41af95e60e2c183833512a105fe307861d0e3a098c33140bb97aa02ea0bec2ab15e102ee2bc8aed0dda2bd40be8201062600245748473017610540d78aef0086186c6bd8c7715de1e5c077817f186e24b4200897b048d06be57a8217008607b205dc17d04020024574898b08e606cc26f831315ea2bb4547809b0816011c0eb8aa505fa02ec0d78aef0ff205fc4028bcb142e269c44f86930d6e2c5c41385c70a7a265430482da835f07ec2d58443035d0806576817d0a622bc20becaed15ea2bcc0be831303ae1e5c02181ed0419075e189820082fb2bcc57686ed15ea2bc45528043129208940f288570c3625dc32581d702fa310a112caf50086089457a8af315e20e2c02182ab03dd08965778af10fce252451e85a6842f07ec18985ab08820c82106c3eb071631041f0864b078908265768aa5066e0b420fec16f06ad07de2bd8474833706740cd8133050e2cda0f6c94303cb19241e141e386b62bda0ebc3e90716119c1f8850e838f38d44168837167506961c5827281ef2a4420d87a10fe602c458980f710e20df42fc8d7f10f2364c17341a19522106c3d087f30162388c57889d31a3a35fc6c9833d18fa17e443c860b112613ec7758edd17b6308c7408e6f1a5a0c2c5f98c2d19ca1c5a051c7970145002e0058376832f30dc4e24091957202420c3c93914f905fe6758aee821f2bbc50f8b4905e1033637086e901990216564893a804311342228832803f2b9c5748aef006a1314042830107de1eda00cc021003e0064573809b021d05d64ab87a482e71b2450e8ab70821056e1838152829f2bdc297814f0b35037e7108af11b3a037a0a9c035098a0af4666407795d22bbc1fd80768053074c014415199821f720a7caf70a5e11fa042cae915ce0fbc01a84c5196e263404241418df2111a011c023004202d209dc1410286076a09cc16f02e2076a00dc019003602d206fcd2d0f5a06da066cc010371010e0e48042812324cc10b4077806a060416380de80cb07940e3882680972b243c48a1506b9010e0258077151e255c0328ae700862594576406595d21e1c34d8a190d9229140668b8715ea11843f386f5085a151c082861d10ce219444e881114bd010e5738065009601dc0218af112ca2bd455287970dde1bb45778301006a255c1f7861b0122174c0b487e5014e0ffa048c337151e2bbc6a18b170f96132c635404392ae2b9c0258aef00ca0fbc03b8a8f009217545c38a3d02722bb409d8af508c21f9c1b786f50d2610b45d880ad120a155c079809115ea1f9c21d8971008502462898b79012214fc141835909361874280413b80ee039457a41398a6201da079c3ef0aae14e206aca37141e0e72032c06503c6071c06a8ae915ce03cc03281e3038e035457481d715ea04e433440f381e62bb2032c04b00ca2ba40e780cc80cb2bd403b889515ce04ec3248ac909de2a9412b8064827703cc57641399a922b9a066cae90d92033461c407780ee175409c8af300962bbc2518af0827301dc0e381e301aa2b9c09c80f315d104e603b85d5009601dc57a8ae715e62bc45768aef0256082206aca1901a903c66ab8af080ef2bcc078838b00ee2ba4573813915e603c41c58ae700962bbc05383928273255c50c80a71ae22924578830d147a2cea093c88101ed03c6025807715d21e1c34d8ae91432073c36486d3019b062c14c847880ef2b9c4b28af50c36242c576807715ce2bcc078804b019a2bba078c0f115e2029c6b840f392f6235203bc077024e2b9a05fcaef006a0fec16388dd16ce32a203bcaf515e6012c5778aed154a1bbc3768ac912ae2b9c01a861b091e250c4bb890b06b200143ef8077145e12e426280bf01e504ae1c5829081e7101c5f082f3138d0336579838b15ce0fec16c806f05762b9c4c682e4817f068457e407795d219245648ae707f613bc132817f11ce01ac3d480cd01e619a2025caf5017e285c57381930096078c0e380d515d2174c09c8c7312ca35ea025cae700961c44578812b017e)))) (q (q (ReplayFast.packedGroup 6 0x1b243c383790b92178c20a8c77192e03ca03dca3d164d002e01d8965004e2dac18a801315ee041c21b855700e60024186829706222634068803b11fa302c03086c9143e1b0c7118d2715ea03940978e530602383c77987871cca037478f87bb1d123b2468880bb001601cc3c386c9061a009c18080bb1a2200ec0098af706220c5447e8af501ca041c21b855716f2153c2a58b6b16560fcc50f86c31c46349c004896f140e302c0978e531c1e3bcc73280dd1dae3c7c3dd8e891d92051c0b78751191e02c4243807b0b262b7c6bb875513363b9c0e08c9f0342220407b400b821e10b42c983590016001405889d30372121c3aa848b0fe6127463e8492821f287c0c986c90f0e0de461b85c90bc6043a03dcaf50c3a01cc30788fb0076004c57b802706220c5447e80e5020e10dc2ab8b790a9e152c5b58b2b07e62044004830d131a287c364896f140e139c60580610d860c040c98787082a0de43ad85c900920a8436a89eb00f6107443286550e3218fa083c03b12ca009c0398af500760c4418a88fd143e064c3c38415020e155c1b783790b920a8406d815f11dd041e039802715ea03940098af700760c4418a88fd10b503ce0c986c906f230dc087897b13ad02ee50f89dc811734b477381e680f70d4c021c08b06ea04a40d8827f0331009e0398af5007610540098af715e225243f3810b15de0fbc0218437086a02b44c680f30a7200340168b73113a15dc05d8b81004d010e57a801315ee01cc01d810b15de0fbc57887e712921054091889d072e15dc095807b006a010c48280bb129901ee0398af10076004c57b8af5024622744a487e70aee04ac0858aef07de037420a8161096205d4577801315ee12c41ca83ef15e228f457a818f0d921e1c4fe89e507fa0124219855706de041c0b480db00f629540d5417582a60dbc2ab8b73017610ca0b0c07315e2004c57b8af5082a063c364816106de19fc0b48a2f00f60b2418f416180e62bc401d801315ee2bd4091889d12921f9c2bb812b072a0e5c0858aef07de10544c68557005a2dcc05d8b81004d054e20a818f0c762bc451e89490d921e1c0d681690d7a01ec15b87bf14460b241ac8ccd065e1a54149803710fe2a5c36d86df042904ae57a801315ee01cc01d810b15de10540c7863b15e228f4364830d061202b4503836f145e05a403d82c9063d048e01d801315ee01cc57a80e50246042c5778415031e18ec57887e7147a252406e8b79102210ec149861d02560c3464b412b909a14ec1ac412383aa00ea085caf11292063c36480e509a6287c1bc85d5038614bc361842d0a8e28942a98516820b259457440ef8676042c4a6896b006e046a06ec07315ea039401d801315462bda05dcaf1147a01241a0884310f61af444183668173287c3c38ab7030d02960ea828117020582050caed154a1bb46bd8797082a2bc40c78949147a1f9c35e863b0a7a05a442687bf1a8500ee57a8073014e15f4576853115e21bb431387970be22a946bd81ad082a00ec5768aa51af6189c3cb83ef060227dc1ff83db113a1f9461b84a880772bbc0c9837918ee047461b89c51a860bb43ef87c7113a0c944eb893f00761b0455b8789143629f2048caef100a0d642b689ee810b0724288407380262bdc57a8af3071614b403980a115de0e24029808515d21b240488aed03aa15f45888c1f054902463648af30a5a0e2c1f58627014a15f465580a715e2119c0d783f10dd619143208a4f154a0dbc1a6856b115a0242042caf715de0b1c29688dd098a0212010c2c500410286050838d15e50296053857d1ae1028e06e83a8814301cc579801315ee2bd45788805147a0284051896515d1028e51e86c9194a0c6c2d140a195e225242c48aed0dda2a9405140918fc21732039c01315ee2bcc296838b00e602442c2860d15e50246048807301722b0c2c28af30716004c57b8af501762a943768af1147a028405284570c3625dc4a48982817701cc4b28af115ea20142c28af307d60e2c1ee85e714461bb43b6820881732594576409195de23742628053058e02160f18b6480e716140098af715e6029c6b8807315d2287c5618b9b0b0a004c57b8af307160fac57a8af1100a1b0c0d281cb014e0f742f38a230eda0822039c23b15dd010e577885f02a60d2a009c01312ca010a027c3bb1a49010e57a8aed0dde013c20a8043061a228463b86bd15de2bc405380b880872bb43768af50c4e1e5c2f887330e7202ec0d684150dde03bc0488085186e04742be8043014e0f1403983ef06020f6c564855f09d101ce048895715de285c3e68a03156e01ca05cc3ef0dde15f43cb8af500860ffc12387e5186d01ce57787390e661d0c11b404f95da1bbc0098af3009e02e4407891d1852099457786f1006a029c03940b995e6013c186838b1621013e579857d014e2bd405d804315da1bb431387970be202141c583eb002635c41f8864903ca36f4027409192ae283c51b8b3a810b06b44ab8af1147a252459d8a150665013e04d838b07d62bb437786ed12ae35c4603812b159211ec577885109ce28ec04283d501221b3c5eb811d17c2013c49e8586812f0a1c19f407d8bf221f2025c6270cc5004e57a80bb15d21e1c34d8a190d9230e41b8803702ea255c0828ac90d6602140df8afd177229bc48e8923104624543e08aef1476) (q (ReplayFast.packedGroup 6 0x1bec072830100262bdc018848f07de1054214813109c6154417080e91a46025c1e3839501020dbc23e82df01de11da00eced700ba2fdc0108e530bf221e400e8823104a30a41b7842d0aae0f8c0308811181606d407a82bd0e420fe419c86811079007644a8cfd1cca1e4c71181ad1aee2a4434b8e11128619245648ef30f7613a40b986b31252323c50985070162274c32983450a0617f42f6865f0916327c63e83031a5a2b5400e405d8032002c57a889500a61a5c5778ac915d233f432489170f2600343c386c90afa007c14086fb035a0c040098af70062123c20a805d10462094614863b06de10b456f8a6f0aae04cc40880f507f21a0450e81550ca60d3c2fe821d199d017600c800b15ea22545648649122e1e4c14086fb035a123c34b801315ee05cc359868114260554329834f0bfa04a41e5821d043100ee34b8ac910361f9c51e835f007624d2029cae90d92006457a841500162b24578881b15e20d7c1144047891e0a04107401f8032002c57a869715de1924564801315ee2bb424784ef15d209940ad801f014100861f7852d071601ac1cf83b0803b39645318e6b09c2007200cc01315ee0064217802100262bdc00c8437086a014c5748af307d60e2c4c6805c8043002c57a801315ee2bcc00c805315d2011c1c5802100a60534574402180422bcc29688870e62302a023c649159225bc5748af1031e031c51e835f131e108c0788331145e20d403b402180422ba200ec89309e62c7a00cc05315d22594052801900a62ba40098af708e500660058aed0f2e2bd432480a50c4e142455286ed0e5625dc6bd805315d22bcc0098af7017e150c1c580a30126014c5748af300262bdc2a1838b014600640058ac90c922bb42778af515e6004c57b854300a6007457480a5017e203c473834f010622ac02340938922024c4bd83eb00b9024e57a87df00a62ba4005864915920994277801d101e189c4a18aa500262bdc473834f012603ec08a84e7006a00dc0c181df05ea1d3c45589c681072b2457b8181145e1044367863b15922ba457b8181145e282c13a84e70172020c3b9404780a62ba40098af7030212fc08a8af3071609dc04d888707d614b40238af5154a1bb4005836b17be189405d809501262d7c40483a7069613940758453024a040a051caf315ee0b1405140c7861a200c46e40a580a62ba44b28af5031e002c5788aed0dda189c55289d110c5017602e8af2803b002c3248ae900262bdc13284ef0039017603584551011014e005801315ee0174029842f0c6a12bc21a843715de048c578405380a6029402e800b02ca2bcc0098af7037e192437c8ac70f0e1b24247890d0afa0e2c37d8aed161a1ad4076851f050a101453840a595ea0174005801315e23294095405395ea017454d86f900162b1c454896914d206b4364814114de1b2c1cd8a7500262bdc579863515de0b1c2478aed0c921bec2578af1121a250c0df838b00a615f4063851f161a2d5c25e84090cda02941718540825722a45798af70a5a2bbc16383fb128212bc21784b108e2132418487c3177e01ac1d283bf0399048e0068af30722105a040c0e30369013e1918a93009d01760098af715e6002c02e831b091e2bb202ec00b0c922bcc1c583eb00262bdc29686350d922b2457786fb058e017419a808102462bc4095857d18c104ae0068aee82472bbc51e881b0bd236c45df4081861a0f4c21f8b650822020460f410f81ba3bac26784f901a103ce76680f2820f13ac45a40f797b622d2079cbdb1dbd037e20d879c81bb3c7c3b540d19e3e17aa05dc071079d02e63de834c815318ec12240938c8e066a013c02715e9017602e8af281170acc5794053872e014a039c349068e223439f867d0d6d010e2358af68023010c054400d801a0042024c3df01bd010e058837c801715f4005403b92d60122013c9490875002e01d800b12ca2ba2005c02700162bbc021803b072a0e5c0098af7036a10dc3388af68093105435e894915de046c1e48037059e21aa021c02700162bbc1808c96801700ec4b2800b143e2bd40398193004e1b243c3803b082a004c0218397072a01241b78557131a01145c084f48093287c57a81930f0e105457b837906d2172460588fd06960a8406d815f11dd010e6888a910836002c03980b9143e2bd40c9802700123bcc36487871cca03740728f1f035a00ec20a87bb1d12004c7648af70f56102c64f8323084e1e7405d8d111522106c013800b0f56102c64f8323084e1e742f38a1f15ea01cc00486c90f0e399406e8ed701ca3c7c01d87bb1d12004c7648af7033e1874647837d0f62010c1b7868f12da164c56f86d309a2107c64b8e0f093a012421a86c308ba388c7298c7d0bf2024c77989b11342071c0454093812606ec69a40498a5e1472021c02700161eac0398af50c3a23ec1b984090bce287c0c980090d921e1c072803b082a004c57b83790eb631dc1b485c900921b5464b89eb01a225bc21b8435140e23f420984e716f220441f9854b10ca010c6dd40d195ee14bc28e40bb817604dc1b7868f12da10b42c98adf07f21b4c16a81db0a06349c1ac80371a8a00143ef87c701a220c441d87ff140d0346707807b0fe6388c43880d1086a263422e8e530bf221e40ea8c1b0c16302c03081b9091a122c63e40d195ee14bc28e40bb943e) (ReplayFast.packedGroup 6 0xdac51f832502962bbc3f28a170202062c0d185ff13ae3082080caed154a165407c40e795da2bd457580b515ee02bc578831315ce001c0e48261014e15f43288c31001205242d580bf15d212dc2568aef110e1a5c63683630a4a309428d8557011a043434240b5815e2bc42be8ae7016a2baa069caed0e0a125a05cc52f10b62ac456e81bb15da1c144bb40b5885e0c4c0f98650815f2bac5738bd50a622bb203cc06503fe1992020c22301422bb200acae7000e098405a801515e6022c29983eb00de021c1d580b701ce14a200ac041002a2bdc05a80af0afa2bac3288c4d15d2286436480b915de167c2088041016a02bc2be80b915de167c575828914c2057c6268ae90ca2005457b8ac90e222bc44eb8cc9044e074c1b5806300f22bd45768931015502e62be80b505222bc451e857d016a0a445788aeb015e005457b8041189a2ba432886c90dd61c5204cc92d13ad01061d18aea802b00541d18aea802b001c00a8a5d0081005600a83a315d5005600a8040809f2bbc003826115d234fc48d850502b2013c1a5404181320104003852f0afa072405a8c1f15da0984057859f15d631341448ae914c20edc31a8a1f00f61ae406c8af10ec60dac6bc8d7115ea036c57985f30da61724054404195de2bac05a857d05222bc451e83ef015e1c1c175852f0392307c1308041051223ac53083b7173224d443786c516f235642f3842500bd02663288aea802b14bc05a81c904c202bc2be87fb04a2070408080b50afa094429782eb05222bc4069809903de02e42368015125a2b1c110410195de04041d18aea8203307c2cf8aeb01b305340b18ae91ab221bc35c40d3816a15f41488af1038209443fd852f039202bc60f8aeb02be01040b38b65126a157205ccaef07de001c297813f016a07042be87fb06120c9c0b686bb09620ad205ac395072e02e45c08aea81132bcc6a080b511f6096c43485350c05010e57b8089022e010a05cc0af0afa29841448aea811f0fbc13080d314aa0362046c08f02020424581405d810a02e402e402f805e06a404940859ac2364c042805c81130224046408b95e60fac045410b899e161424c4107954a0412003c00715d5041632482e8817b063405e410395de0e0429b8b1b065a0b2451789de8033100c26085670031008e2ef8022818b327c6888d4503a2008e64f8d1b024e031200dc0230036337200fcc231a12007a052ce8918460b3408380dd099e03440058d0901e6029476b40fb942e020203ec1b700433b1c03e860b004103d622884630a2900865318c2315ee3b1c34f802081e32bb40ea828118b9007e166801e81d71eec47484e91c22206c0db8e2314c62b4c2708d1901d503be1fb853c8043224c01040ed98fa34b453184e11126037426780d10016324c61184f31d1239ac5648d191b3e347a075ce6b112613cc010401f918a007a039c13b027201ca074caeb09661082005ceeb0015037677980dc81cb0e3c43c40c7908a2b9a054cbfb0151024e0498ae8818b0f04575404f82b62bba008c04f1a4e177c25d8aeb1a9e2a4c00840bf832a257c53b8ac31649007655e801c809f013c575401d928e007205ec29515dd01ce7198e35111201cc33e8269160902ce059835881732b4457440b385ea0b0431840b192c609d2052caa31d8d028e36788131405027e04f8ca281431d14562403f95d606a401f819c810b2dc4042407b943e01ea04dc023027206f2041c57d010502662bc842f0a39025e57b84bf08d211bc0628483069d025615c834e8127097c0a68184810b05ac0664083921a319203bcd8b1b1a1d0456c874b081d00ce0a6825f15ee0464262803300ed020663b841080ef097c57b81190a5e07246058d0d00b61e6c57b81170fa6010a035c1c916f501766c984d90911015e0bd8e5880a715f4042404795de287c0ae403b88a2112439e40219926007e779810e8033149c1d94013847e0d62005cef309f1001e328801315ee001c00c800b15e200242398ae88017001c2bc800b15ea0064010801315ee001c00c803b003e041201dc26b01422bd2010c69715dd007e00385790016006400f8aef0d2e2bd200fc00b15ea02cc0098af7000e12c4217881b0032007c00484151286192444a810b06122b240be818f147a18ec27485d5085624a44978cfd004207dc0058ac9000e0064004864915ea225448b82310dea054a010c793068a0174566401f891e2bb200ec7991311001e003801f12c9001e00f801900162bd434b8aef07de10543248ac900262bdc574848f00a600c418080e50df6007437a8c2902e61acc3408a1302aa001c00c800b15ea2ba420a801d0dea192444a894300ea1b2456486fb003e0e040948021008e0f2c01d85fc800f0d3c02b84150c9222544a186f500ea24a40d68ae90d921e1c34b8aef0376008434a805d000e1b7c36d890d006e13544a682670179015e140800d1a6a015c096855680bb2a1c1d08b04807730a42a388c1169218ec05c4021882a192444a89430dea01d461486c903762b2c07a8b4918e618ec31988c10171007600c800b15ea1a5c577809900a61f440098af707de2ba436483010076388c4388ac90c921bec072848f0f0e344400f84150f7622547648917014e15f40068d271cca33f400e80530032002c57a869715de2b24574800d0afa192448b801f0502))) (q (ReplayFast.packedGroup 6 0x57c0b18557002e000c1b58135027a188c3208b811ab2343c2da81bb004e15f457380a7001e29840af81630aae072457b800306d6343c0dd8009016a35645618af5027a04d42da80170c822644297803d04c200645778c1f01b20cac18688cb19ee3072013caed12ee1e5c06589491ab633da001c0170afa2b9c00380a7001e29840af81630aae002405a802f0d922bdc2978af5007a072413080271022307c00c8aef032601ec57880030a5e307c364807b15e22bd4408806300be35e43f483cb040a036c0f08ac30bc228d40618c7719ee1ecc1a840039702356460580d903a60ae44098c7719ee08442da859700062b32013c0170afa2b9c053800f14c2057c0b18557029a00bc57b8af5016a00f400481c9002a2bb43cb8aa5004e2bb401e802915ee2b9c00382610392018c3f4857d15ea2bb455280150c4e02d43cb8017014e003c530815f02c6155c0a68d110a5e00b41f7830113ee0f8c32481050952034c3a287090686013c393402d95ce001c57b852f04c235e406d81c90afa2bd405a80a7001e29840af81630aae0534004802f007a2bbc50f86c90326040460f85c90086028a014c53115e1009e6ac80d3020a009c5b28c96804f2bb43cb8af501a623fc31386c915de287c0138af512921f6c1e88090804f2bc40e98cf7010209b4045401995ce001c57b852f0afa072400480a7001e29840af81630aae307c09f8a5d016a00bc3648af5007a09841f78019015a0ef41f18697126a2bc403f8409080a076403181550fd212f462540178afa2b9c00380a7001e29840af81630aae053400480b5005e1b2457b852f15ea00f40e48261032a225446b889b112e35645bc896f00c6017c6bc87e90796081406d802702022bc409b89f707de0134577400f801202d401786c915ce001c57b852f15ea00f40e48261014e15f41408aed001e005c1cc889511ae226c44b896f0a620404578813706d227dc60583ef1af22bbc06d804c802f15f4573800703922bd457b828115da2a9400a8627168e0a1c29780b504c2029c00b836b0e061904395897701762f8c08287e903e2179c4a4823502222bc40e98cf717e231b41ca855707e60d8c014804509ae027a00bcaf505022bb43138287001202d40178033002e1c940168a1f18ee13fa016c0b5002a2bd41408aed0c4e0a1c00b87250eea1d741698033005e1b2457b8ae7000e072413080a70afa2bbc1f7803f0b9a032c1e183810e8a0a6c61e8b390fd22bc4088817700d2018c01883010059013650f8c77146a1724021c7630da500b665c859c802f00cc0078d11002a2bd41408287001202d401786c915ce001c57b852f03920984053857d00b2013c21481c5002e2b9c1438281001e3444019804f15ea002405a802f014e15f401f8aef143e31dc02d401781022bbc1f78043002e02e44bb828d04fa0e5c2ab875d0db22d940168a2f0099005e573800703922bdc29784290086005457a8aed0c4e1fc405a802f0d9200f413080a70afa032c2a387750006005c06d8b7e81032bd457686270b9a1b2450f8c770102032c3bf8c370562280a040c977051a09f43ae815680b726ac4da8b3a809f2b9c0038d611aea005464f832313e612cc04e85b315ea2bb43138009016a00bc3648ec9007a1eec73280df014e15f476b8531035a1a9c5788e231a4e04146a28d71010a394c20f833d055e016c3538af50c4e1b2405387770eea032c01f8aef143e013a02dc72b00b6020c01f8aef1c1e287c63b8193009e05cc0408ac300e605ac39f850701d9020e57a862718aa164452c405b95ea23d449f849480b3003c00a8af505022bb43138287016a00bc3648ae7000e2bdc297803d03920984053857d06e601a402d87e901b608cc615875d0eea051435383590196291450f8aef007f0fbc057403395ea0a0457680b515ce1c246bd401795ee10a457a897715da189c29783ef015e09ec0458003145e01640a7400f85022bb4573803d001e221c2988af0801f00fc573800704c22bdc0e48c8b023214bc2828af505022bb43138b47005e02d401e857d06de003c00b8437122600cc09988d715de064c0a282d301f22b5c3ad85d3008100fe57380070392098457b8ab300e214bc08c805b1916141457a828115da189c5a38287001202d401786c9007a15f40198c0b0aae0d2c57788d711e635640008a1f03ba2b0c47f80d30e0a04cc395822f0e92020409b8279049a1c7c3c8830d15e200fc04a408195de287c3ad834d18ee174c0c580b2809f1aa4040402f95ce001c57b852f15ea02d401e81c904c2029c2be8ae9009e141408c8ab304ee322c34b805b00e202dc5788aeb01060534017888715da2984605862711ae23cc04b81dd011a0dbc071801718ee2b3c0998005032602ac1698041023a065a046c1d30f4e31b404640b795d62ba401e80830a622bb205acae70ca22baa057c9491a662fc2045caf5055a292a03fc53707de07645b982c30696302c16e403d95ce001c0e48261014e2bcc1c5853307d601bc043808b075601fc05b803d069d01564b28ae880132b9c00381c904c2029c0048af3071614cc1f58ce900de021c294808b00ce1632023caf70546011c30086b080132b9c0048bd515d500260738aed016a2bdc0578af106262b9c0e48261014e15f457a8aeb0ca230c40048ae900aa221c21886bb19ee) (q (ReplayFast.packedGroup 6 0x189c3cb800d15de334c55487710eee1c0c07d401995ce001c2be80a704c22bac0078397072a12ac1c580b5007a2bd40018627000a003457787cd039209c45a888f7003a050c4ab8aa50d4e00640fc401d807a000c0068aef0f9a0014007838b04e20e5c05a80150f2e285c57a869715d62b9c053857d1716151c402880d03fe01940168af10cca179c4a5877f0ec21dec61b881d06de13b416a401981420b4a007c009016a00f457a8003017e0054002800d15ce001c6b08c9f0966027469380e90b66037c70787f315d6072413080a70afa009405a803d15ea000c05f8627000a003457787cd142e2b9c00381c904c215f420680190a5e216c007844b0c821c0c05d40198006255c0028af50c4e02d400e87030c8202ec0ee803d000602fc0068aef0f9a285c5738007039209842be81f90032036c0f0883918b606ec103863d13422b5a00cc57d15ce001c0e4803d016a2bd4001800d15de0b2c00280150c4e00743818641017607743cb87cd142e098433781f10a6a2e2c5c9830d19ee0062012cae91a2625945688d451aea346c1c28489093a00944ab8af5017e2bbc34b8e890f9a285c70787bb1cca14c45788e231ae231f472980290a6a0d0c76b80211a5a009c024402994a209c44ef830d0a8e33dc0164027803630b2012cae910b600ec0158030803b00340018aef142e00f43e6840d016a2bd405f800515ce072415182cb001e14d4299803917161a4463b400f93da00a2002caf5004a189c01e8af51776225c44d81950732000c0068aef0f9a002450b80b5002a1a5c5758ae703920984053857d0f2e00142f3894b11c624fc4708cf70d5e278418689f9108e00745738009000600f40068399014e15f400286af15ea33dc18689f9006e001c13081c9032a003c01889bd016a2bbc34b85e713c20fc41f983e70f2e2eec44b889b0f9a285c57580c1004e2bbc3e68a17108e0bdc017853509ee07c44b78cec805f2bbc3e68a17108e0bdc0b78171070e201c58780470902258c16b8484804f009c29a8525070e011c574814d14c20a2c0d3895702a1009e60781f5040e010427f85f0803b00741c3853509ee0d0c014896f061e19142e4818b09fe1ebc574866505522594395402595ea00f444d8195073202d40048015001a2bbc34b8e8915ce001c6b08c9f0966027469380e90b66037c70787f300061f3450b8aeb0f7639940e48261014e15f45768d770c6e25944b389f315d2058c6c98031093a0094151840d0a7a1a4464786b10072031445f8343185a394c76b807c804b226c3e68a17013222dc57886c701dd00760388112800b02d400a879700122bd401e8897113604740ca83990006003457787cd142e1a5c5758ae704c2029c2be8025000a014404c88b7169e0f64578830d003a1b8c43a8c9b1b5a1c7c669805314721dfc40386670ce619ec0bc4005804a02d400a8797007a2bd45dd8897113606541cc8003001a2bbc3e68a1715d62b9c00381c904c200b4017853d0dfa00a429a852f0d62334c2998387000a2bd401e889b00061bf429e8bbb112e003457787cd142e2bac57383870d62011c12c8026800b036c348807106b22ba404981f9000a00cc03388e680672bd413080a7005207a406b402f826e02f2016c1ff00ca012a014c007181e040405480db0415009605a80150f2e00f457a889711360e64001800d15de1f34004869715ce001c0e48261014e15f401b8017061a204c63b83d90dfa2fec1fa80c9150607e44ff802501422b8a013c0550b5d009657a8aa51611005e3cb8aef142e27e44f5809913fe2bc408d86e319a602c46d68a470efe212c120400d802a2bd40128627016a1e5c2be8ae7014e00fc1f78aeb000600f400482610a622a941928af10fca005c006836f076a057c61b80831552009c1e186a70ee2068c285802e801b15f400a8ae7014e2bd401f80250c4e00f41f7853115e2005c24a8aeb001a0c040018957016a02fc00381c904c215742ab86490d2e041c0188cd305962ba401a802d005201a403a88c3020500be4ab8cc3082228bc40f4025804a394c2be801515ce029c57a803f000e358464f84b3013a349c07485b315d6000c01e87bb1cca02d400480df039209845768d770c6e25944b383b513e62ba4688816302ce0ef46c98a191a8a155c3248ac90d2e225420f8e11093a0abc0178af10fa21a7c4ab8d4b19fa10442d88afd12221e3c0198aeb007a03c44d789b319f100ce76b80311d8e03ac6168d1b1a7203342f687f70312087c0dd8213092900c62978d5901ea35e2017cae715d625945748003039e02d2012caeb007a2b9c13080a70afa00941808af10a622bb41da80ac804b2b9c003866f01b601bc0e4826119d20fbc0018af5016a00f405380150afa119c44a8d99005e005457380a70afa119c01e8af5112a33f400480031a96001c0e48d9912ae02d4564838b161a19bc06d8261010e01bc6748533007e2bac4b2828112ce0ed4036821b15d2059c2b78a1909ce023c57e80e10f1e16fc07a8203023e0b2c0128121114603fc33c80fc805f2bb43cb81070e5a00b43b8875d0d562952016c261014e033a014c6270c821c0c05d80ce804f2bd43138a5917f609ea00cca1105f209241ac400380062baa00bc399112a27da007c949139633da001caf715ea02d457381c9014e00542be800f14c2) (ReplayFast.packedGroup 5 0x480b50006003457780170afa2b9c053800704c22bac0058aed002a0724004803d016a2bd47328003001a00146bb8d61193e349c07489f312ca2ba44b3816302ce12cc04e85b30c6e364c6888d45076a155c70780df0fe6127400784ab00022bbc34b8e890f9a285c3dd8d7113ae394c206895700f6388c63e822d0062004476b80211a5a026c00940178e222bc2007c63715de1a5c74487cd142e383c3dd8d6106d6018c02f80610e222bc47118d7113ae31f4729840d054602240728d2d03f2298c102898104e21fdc3458d1b185a2b4c68c8e6b0bee029456186750f1d002e01e8af5016a002400a800d15de1a5c0018ae704c2029c2be8627001e0144005836b00c60e5c06380990d5e0f64578830d0772005a005c03d001e014457a8627016a1e5c004800d15de1a5c575800315ce0984053857d0016255c2988aa515e200744fb8395095500465758ae703920984053857d12ce0ed42558163087a348a005c009016a00f457a8003017e15f45738007003e01ac729800d15de003c6478939126e014400a86270f2e001434b8e891ac2327c259809d1a4e03a42d980df1c1e1fcc50b8aeb0f76399413080a70d3e06b42988aa5028a2bc47118cb313ee00442ef8395004a12ac24e8c7d1aea0abc011801314c6308c166801b001615f457380a715d600f4007805115ea02d400a800d15de1a5c2988af113ee0e545c08a61154a007c002800304c207142ab81d316162fc4498808280173b1c07b80dd0216034400580f30bee39ac00c8056803f00f40068aef001e323c49c893700a2002405a8af5000602fc00a86270f2e001434b8e8915ce001c6b08c9f0966027469380e90b66037c70787f3142e2bac3dd8e6504c2029c2be8ed70d3e06b42988aa5028a2bc47118cb31ae227dc00885df1ca60e5401284ab093a31f46ba82af0046004c531801f0bee39ac00c8c2d15a6346400dce3500e620ac27f872a8033006c5e08ad900ee346406a8ad30dce0d52009c1b7004e34b2007c019007a000c2be8ae7014e0984575800f072e0e54255838b001202d400a8005001a004c5528af4803300644b78ae70afa029c1308aeb001e0e5c1ca84ab001202d457a80030c4e1e5c0068aef154a00765548703142e334c4598aa88033002405a803d15ea000c57381c90afa006429a88f3002a029c1308aeb001e0e5c1ca84ab07160014006801d002500966b0805c8047327c011401395ea189c3cb8aef0f9a285c0c981450026204c080864100f21a72009caef142e13fc57787cd142e2bd44de88470a8e2be40098868803b2b9c2be80a704c22bac1cb83950956002405a8af50006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000000000000040009000000000080000084000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000000000000040009000000000080000084000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000000000000040009000000000080000084000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 91, 115, 156, 159, 174, 231, 235] 0x88000000000000040009000000000080000084000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
