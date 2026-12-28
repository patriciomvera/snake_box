import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ce19c23827) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb956b236)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023fc778bf)) (.fork (leaf 0x15a2744688b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf3de0258)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da3ac5686d)) (.fork (leaf 0xf21d432855) (leaf 0x142854))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd8daa248)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xba15426845)) (.fork (leaf 0x1c629451883) (leaf 0x15787e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10ce12266)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23a4738c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x120890)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x130830)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021f43d875) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe5dc4250)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be35c678c7)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11762726c)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 11 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1d61b43584b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x6704e)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfb5ef3dc)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x114a27)) (.fork (leaf 0x1021e43a869) (leaf 0x146685286))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdf5b736c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc4087f)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11161b434)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc2782f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x15a29416825)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x106605262)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x18628c41803) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa213425845) (leaf 0x12a8a4)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb155b2b4)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11ee36270)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea394628a5)) (.fork (leaf 0x1d21c434865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x11d80a)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x85)) (.fork (leaf 0x15a2744680d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf7de825a)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ea1d432835) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xca12422843) (leaf 0xdc5b1360)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x134838)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63bc7586b)) (.fork (leaf 0xfa1b43282d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xcd593242)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xde13c1780f)) (.fork (leaf 0x1b22644a889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1035ff3fc)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2022043f861) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x129822)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1be36c6b8d3)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11ae2e26e)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11f88e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x640a813024043084)) (.fork (leaf 0x16625c49883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfe5f525e)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe25bd24e)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da3ac568ab)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x114621440)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1bc2782f) (leaf 0x141852))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd55a3246)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822844e899) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x109e0c416)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f63cc758db)) (.fork (leaf 0x15623445883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x12b8a6)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb5563234)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x122e3e272)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xd219c32829) (leaf 0x128649276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xbc5712e0)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023e470881)) (.fork (leaf 0x15a2744888d) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf5de4258)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da3946686d)) (.fork (leaf 0xfa1d432835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdb5af24a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xa213c2684b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10de14266)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1da1b43584d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1025fd3f8)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe6dc638a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de3ac678cb)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x118e2a26c)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 12 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xc3d802fe)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x79072)) (.fork (leaf 0x16228448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfcdf225c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148689288))) (.fork (.fork (leaf 0x102145) (leaf 0xe05b9370)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3544e895)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11361f26a)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x123816)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1548f8))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15226444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xee5d5254)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb355f2bc)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x1398c2)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1d21a432849) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc05792f0)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x5602c)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12e82c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x104177) (leaf 0x145683286))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12681c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xda1ac32863)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x63e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x110619430)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d638c6586b)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xcf597242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762744d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1318b2)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14622c41803) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea5cd252)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x138840)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc758730c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12620c09803)) (.fork (leaf 0x16a2744a893) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xff5f73ec)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe3dc037e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x115623444)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021c437851) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x124818)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1822844e821) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x10ae0e41a)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x15626c45883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11b806)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x124e42274)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf21a433865) (leaf 0x13b846))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xba56d236)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023fc60881)) (.fork (leaf 0x19a2b44688b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf4de2258)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xf21d42a835) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd9dac248)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1942a845)) (.fork (leaf 0x16629c51883) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x10d613266)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1b43582d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xca58d240)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x19222424809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb215429845) (leaf 0x101dfc260)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021f43685d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe65c5388)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1a233c668cb)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x117e2826c)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1d61bc35863) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x6b056)) (.fork (leaf 0x16224446889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1021e434859) (leaf 0x144858))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdfdb836e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3344e88d)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x111e1c436)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd259d338)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x107607262)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15224444809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xed5d3254)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb255d2b8)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11fe38270)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea39452865)) (.fork (leaf 0xf21a432829) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xbf57723a)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x87)) (.fork (leaf 0x19a2b44680d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf8dea25a)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfe1dc33837) (leaf 0x143856))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdcdb2362)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x20238440861)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10fe18268)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1da1b43284d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xce595242)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x13a2540e815)) (.fork (leaf 0x1762744d893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x103e003fe)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x20220438861) (leaf 0x1478de))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe95cb252)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63cc6d8d3)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11be3026e)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xc6d8623e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1a62cc49883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfedf63ea)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe2dbe37a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1722dc5a8b3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x114e22442)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x108a0f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e891) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f63cc7587b)) (.fork (leaf 0x13623c45883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf0dda256)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb6565234)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x13a844)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1d21c434867) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbd5732e4)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x20238460881)) (.fork (leaf 0x19a2b44888d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12d8aa)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xea1942a835) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdbdb035e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xbe16c2784b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b5))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10e615266)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f63b47586b)) (.fork (leaf 0xe21b42682d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x121812)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b22644b889) (leaf 0x151872))) (.fork (.fork (leaf 0xb215422815) (leaf 0x102dfe3fa)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe7dc8250)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b235c6a8d3)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1378be)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1d61ec35863) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xc4d82302)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x610a212422843084)) (.fork (leaf 0x1a22c448889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12f82e)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfa1ec3583b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe0dba372)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da394568a5)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x113e2043e)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xde19c2782f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd45a1246)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x10960b414)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1922a444809) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xeedd63aa)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb4561234)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x121e3c272)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x5b036)) (.fork (leaf 0x12223c46889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1021e43b859) (leaf 0x145e84286))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdedb624c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e440879)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x110e1a432)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x10716d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x122894)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7a0d416825)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x105e04262)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14624c41803) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xeb5cf252)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f63cc758e3)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11de34270)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xe21b43584d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc8589310)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x18620c21803)) (.fork (leaf 0x16a2744c895) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xffdf83ee)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x102a03) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb214424809) (leaf 0x128820)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba354668c5)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1368bc)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021c428831) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xd7da8248)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x14e29451883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1338b6)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12c828)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb8569236)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x125643484)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 11 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21a433865) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb9d6c236)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2744688b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21d432835) (leaf 0x1428d4))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd95ab248)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xda19426845)) (.fork (leaf 0x15629c51883) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x10ce12422)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23a473869)) (.fork (leaf 0xda1ac3282d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc9d8c240)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x15222414809)) (.fork (leaf 0x1aa2744a815) (leaf 0x150870))) (.fork (.fork (leaf 0x101153) (leaf 0x1308b0)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021f43d85d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe65c5250)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11762744c)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1d61b43582b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x6a054)) (.fork (leaf 0x14224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021e43a859) (leaf 0x146685508))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xdfdb824c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17a2b44e88d)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x111e1c268)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xd1d9c244)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xea1941a825)) (.fork (leaf 0x17a2844e88d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x106e06262)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13224444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba14426845) (leaf 0xecdd2254)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb1d5c2b6)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11f637270)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 31 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea39462865)) (.fork (leaf 0xf21a432849) (leaf 0x13c848))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x11d88a)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x7)) (.fork (leaf 0x19a2744680d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf85e925a)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21dc33837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdcdb224a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xba16c2a853)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1348b8)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3ac658ab)) (.fork (leaf 0xda1942682d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xcdd94242)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b22844c889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x103e00260)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x2022043f841) (leaf 0x14785e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1298a2)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda19431825) (leaf 0x11b62f26e)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1d61ec3584b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc658523e)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16626c49883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfedf625e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1ec3583b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe2dbe24e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63ac5d8ab)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x114e2226a)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd5da4246)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1422744c821) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f63cc758bb)) (.fork (leaf 0x19623445883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf05d9256)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb5d64234)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12363f272)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3a472865)) (.fork (leaf 0x1d21a433865) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbcd722e2)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023c470881)) (.fork (leaf 0x19a2744888d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12d82a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1da3945686d)) (.fork (leaf 0xfa1d42a835) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xdbdb024a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xba16c2684b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x10de14426)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1da3ac7186b)) (.fork (leaf 0xe21b43284d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xcbd9031e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xda1341680d)) (.fork (leaf 0x1422644b889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x102dfe260)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe75c738c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63ac6d8cb)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13783e)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1d61bc3582b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc4581300)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2102202402803004)) (.fork (leaf 0x1a228448889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xfcdf23e2)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe0dba24c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee35c5b897)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0x10815d) (leaf 0x113e2026a)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x123896)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x10960b264)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x19226444809) (leaf 0x149862))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xee5d53a8)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11a804)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12163b272)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1d21a432829) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x5702e)) (.fork (leaf 0x11318f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021e43b869) (leaf 0x145683504))) (.fork (.fork (leaf 0xca13424845) (leaf 0x12689c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c440871)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x110e1a268)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d638c5586b)) (.fork (leaf 0x10316d) (leaf 0x140850))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x122814)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1422741081d)) (.fork (leaf 0x1b62744d88b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x105603262)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x18622c41803) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xeadce252)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3cc738e3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1388c0)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d239c72869)) (.fork (leaf 0xe21b435865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc7d8830e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb615429843) (leaf 0xffdf825e)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe45c124e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63cc5d8b3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x13683c)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021c436869) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x124898)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844e821) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x133836)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x10ea1b)) (.fork (leaf 0x19626c45883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf25dd256)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb7d68236)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x125643274)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xd219c32849) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbbd702de)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023f470881)) (.fork (leaf 0x19a2344580d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xf55e3258)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1d432855) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12581a)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xde19c27847)) (.fork (leaf 0x1662ac51883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10d613424)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239c54869)) (.fork (leaf 0xda1ac2682d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcad8e240)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1025fd260)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14685c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe6dc6250)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1da3ac668cb)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11862926c)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de39c63867)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x72064)) (.fork (leaf 0x1a224446889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfc5f13e0)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021e42c839) (leaf 0x1448d8))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xe05b924c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3345688d)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1358ba)) (leaf 0x1f63746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xde1ac2782f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd2d9e33a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xde19c17827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x154878))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1328b4)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19224444809) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xeddd4254)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb2d5e2ba)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x139842)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca31452865)) (.fork (leaf 0x1d21e434865) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbfd782ee)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x4e01c)) (.fork (leaf 0x19e2444788b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf95eb25a)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de3ac738cf)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x144e82286))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdd5b324a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd219c32863)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bf))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x110619268)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1da1b42682d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xea1541a815)) (.fork (leaf 0x1b62744d893) (leaf 0x152874))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x131832)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x12622c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe9dcc252)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc728e3)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xea19431845) (leaf 0x11c63126e)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc758723e)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11620c05803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xff5f725e)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1458da))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe35bf24e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11562326a)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021c437869) (leaf 0x13de74282))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd65a5348)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x720dc1a833)) (.fork (leaf 0x14227448821) (leaf 0x185703604))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x10ae0e264)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15623c45883) (leaf 0x14a864))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf15db256)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb6d66234)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x13a8c4)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 10 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1d21e434867) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xbdd742e6)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf75e725a)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x10e1ed)) (.fork (leaf 0x1ea1d432855) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdc5b124a)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10e615428)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1b43284d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x121892)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1422644a889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1035ff260)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe7dc838e)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11a62d26e)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x11f80e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2402803004003004)) (.fork (leaf 0x16625449883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12f8ae)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12789e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c5b8a7)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11462126a)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd4da2246)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x11e23445883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12b826)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xb4d62234)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12263d272)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1d61b435863) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x11e80c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x6604c)) (.fork (leaf 0x16224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfb5ef25c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021e43b839) (leaf 0x145e84506))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdf5b724c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f44087d)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11161b268)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f63ac5586b)) (.fork (leaf 0xe21bc3582f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xda19416825)) (.fork (leaf 0x1b62ec4d893) (leaf 0x153876))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x105e04406)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x18624c41803) (leaf 0x148860))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12a824)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xb0d5a2b2)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11e635270)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1b435865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x120810)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x12222408809)) (.fork (leaf 0x1aa2744c895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1005f93f0)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x104a07) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1288a0)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea3946a8c5)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x116e2626c)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd85a9248)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x20230440841)) (.fork (leaf 0x16629451883) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10c611266)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a2444688b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12c8a8)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb8d6a236)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x125e44274)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c25045b5924a0cfc3bd85b391b224a22b5c56b122d16c63ea87db126916be3c585ae8b2b16543b785af8f1e12822b7c56f122d16b604a81f68b57038c072849e8b53236449245a78e7e1d0c24e4599923a08044b481fc8b2f025448e88dd12491656491876b08761dba2c6c33d0676126a2c3c2cd0a39161618c831f093d160e6c48d9889f313e45f9458189f22fc22bfc4f917dd15f627c8bec8aeb13e45f544cd899a2c222b8c4cd160d158e2668b048abf13345814553899a2c0226ec4dd15f5154626e8af88a9f137457b454d89ba2bd22a5c4dd15e5138e2718adc8a87138c56d453589c62b62299c4e315ad14c62718ad48a5f002c56644e589ca2a0a296c4e5150114ae2728a7e8a53139453e42b38566298a26fc4df14a5149e26f8a5089c3138452244d589c2290a268ca3509a21354513452589a2288a28cc9150a310a8e151869f124d148e46c85218d5e20a228fc741124914761c8837e8a17301460384fb8d62249227ccbe700022fa227bc197123513d6023831300c60362279c91b00a513c64008803093913be478886089db05ec2ed44eb923e0bd402f82fc89d324642ec89a30bad139e52d8a5d011b150c046892289c72b442538ad289bb2bbc5788135923604d42d3891c89b72b7c4b08ae089af2c2c58684d382d2246a266cafd09662bfa265cabf157a2a644ad8a9a8017002c5578aba8017139c27484e5150a136453b84e314ce137c52c84dd099a134c26b84db0996002c6cb8d9513d1002e00589f68997132c50244db89b6283a26bc4d71439134e2698a2c899b133451e44dd89ba292a274ca87152d139e27284d905662aac5568a9915362a1c5498a8314ea298c52d895514b913462688a110946284a268c4d11429139653c84ad14f5136615984e314c90ace27284e709b213542688a37147228c45128a27144228541598a1289cf138452344e589be2952271c4e309c2137452444e389be295a270ca3f0006290226fca4d094a293a26ec4cd09b228ea266c4d3099a28aa269c4d709a6286a26bc4db09ae283226dc4db09ba36546c989e689bb002c4fa44db8996280a26cc4cd09aa28a2266c4d3099a2862269c4d709a6282a26bc4d709b2364c6c889e489b3002c4f944d78996280226ac4cd09a2285a266c4d3099a2822269c4d309aa36446c789e289ab002c4f844d3899627fa268c4cd140e13442698d8d1b16277a269c00b13d9134626589fa899b13342688d8f1b1a2782268c00b13dd13364fe84cb922627e2005c90f13d5002600489a100151326004899f00151316004899d0015130e004899b0015130600489950015001e004897f001500160028945000d12ce0028943000d12b60028941000d000e002893f000d0006000893d0005129e000893b0005129600089390005128e00089370005128648a89111261127e489890f125d127648889151259126e48789131255121e005890d00111206005890b001111f60058909001111ee0058907001111e6480800a88ef23f4005446991d2002a232c7e10015117e35f800688a31af4003444d8d76001a21fc6b9000d10ee35b800688671ad4003442f8d66001a215c687000510a63418002884f19fc00544218cfa002a1f8c5bd000d0fa62dd800687cf16d400343d78b66001a1e8c5b1000d0f3e2c380028787161400143c18b02000a1dfc57f00050ef62a98006874b1544003436f8a9e001a1a6c54d000d0cde2a58006866b14d400143098a66000a183c53100050c162978002860714b400343018a52001a170c525000d0b4629180068583147c00342bf8a3a001a15ec4fb00050aee27c8002857313dc00142b789ea000a15ac4f300050ace27780028563001c2768004851b001c27580048517001c27480048513001c2738004850f001c2728004850b001c27180048507000c27080008503000c26f800084fb000c26e800084eb000c26d800084d7000c26c800084b3000c26b800084af0024269800a849b132c0044225898a0022111c4c30011080e253800883c3129400441db894200220ecc49f0011075624e8008839f126c00441cb88fa00220c5c47b0011052623b8008828f0f040044145877e00220a1c3bd001105061608004827f0afc002413d857a001209dc2bb000904e615c8004826f0adc0024125856a0012089c2b30009043e158800482130a34000410785160002082c2890001040e143800082030a1400040ff8506000207ec281000103ee0a4800481f3051c00240e7828a0012067c143000903360a08004819704fc00240c9827a0012061c13b000902fe09c8004815704dc00240a982120002053c1070001029608280008147040c00040a18202000204fc0ab0009027605480048137029c0024099814a0012047c0a3000901fe050800480f3027c0024075813a0012039c09b000901c604c800480df01d4000406d80e60002034c0710001019e036800080cb01a4002406380ce0012030c0650009017e031800480bb0184002405b80be001202cc05d0009015e02d800480970164002402780ae0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x262e0e3819a930f07a44b181ec8ee71a643b948999a72226469d498598b60c8462e419b894a0cf40cd4629972218a45c9497f994a1e44653497b8b1a0e541c24979979a09dc5e54967973e2e845c88b93170a25f45be496198b61cbc62e461b8c36247217cc2f9123d252648f82fd12920be24adc29f1245255643b8908833f067c48d495384ee246c236805309ed251e1c1898b06f923d616283b311e92516493829f091a0f724a1c78d0f1224d24a0c9270536101c1f040c5922e03144a480c0927f22b43a089228ccf119c0a984388a5f1b5428286fa89fb170c2e4849c89c7095411f44dd823e215a26dc3610f22248a26cc5cb0b9a1272090c4a309f9047e08f81211231041e49384050ccd02a605481070935133648e85a30c4a187a159cc5b06623172005c4db127e133426e84df15da138c0058a8705662a3c29784cb1545002e29784cb09b22a9c55c800b159d24fe26b8b1689b72cac594893f1632136c58d493f89be2ba42a885710a87135c58a44df8a8624fc2958ab909be1364554493f959614ac5578ab68a57137c5528a8709c3134454544df89a20acc54844d18a5624fc4a084df09c224f4268494189ce298249fc92114dd24f65178055146124ee5ec800717b524e66098005182924de61082db18450ede66983b719a924c649b8931124e34c44448d2e926f247c49b8931124e34bc4458d30926f246469784571a6124c669784551a611ac63588d59118a355a358c9270d6224a2296cd79099235ea272cd810012360a26cc2b3152a139449084d914e50ace296893109ce0aca498c92114e1139e52d84e7122e022c52e41f783ee2472497c129034a067a496c91b035201142df421f9722087c5c9492b925219fc32a88a6924329a404b8a6a922b2af455f89138aee15cc250419b810201da0cbc929115e22c43ac867e817f246c0cb80bf03352446250890d895a127a485c91f0f82247c28786cd0df521ee475887b10c5242643489c910c5241e42288328823345c2088d18920b21dc433440d9a2e103468c4903860612823b4c9230ed2273c3b847698ed2248a480c929114e273c45742018402247247ec07100ea079a47dc8c5124d23d62c2849f008e191a477c92911b21fd445348e98fda1fbc24e45d58baa2462462c8c5125123861d9838091bf07040e1849a919f247c17e84eb124e0f941ee813f119d235e46087e71161233e067849e9197044c24f456d8ada245a464c95703d5228e103811703d9227e242820b03d122760e180769127081c0e0810d03d9223e36d86e10939015602a891a911b249c22183cb07b9220e49383c707be1cee2038409093d1cd639a873b09412206491876f137e1dc243fc58505ed1dae3b5892290332064493485f840e07fa42ec1f703fa030c42dc209093d20ee43e88771102249c14f82f48f43345c41d8d188f3f1e7c3d084a090b321d4367886290af079c4a981ea88ab115443f891e90ab037c428c4a1000a16aa427c5790af624d22f2c5e90bca24d2426c5e70bda24d2424c91b0dc6119c35b830b032e044c421c0bf093d19563ad865490831b3424e46b19aae356435888c9124520fe3ce8799094120f6367880110c51a3e346868f124e208e2468350903f25940ce4687912e1a1a40dc83d108224d23f1c67b114d1dfe3bf89248fc31fe43fb849c8b6f16dc37e47db968e2d723eacb91041a2e4a3e3c77312450ef618283bf09390e9648b83a5077a15923cac41712651dde48d81a112ce16fa3afc27101bd1d762e0872b8b261622391c8d90b7220b2390cd430986351238fc97b047d1c7668b8d19108a211c25046bb924a1abc46c86ba8e37198c13686388e33256406c4713915626ec458470b8702264c1be470598fe3242260ccdf09823382365cd630d95009648d83b300b6009437ac27101b11bce2d7877e8dc7119c18746d98e9e1d5c1be44c5898a35b2365c4c51ad51ae635c892288a3247c21f84510df11a7612089790479113648c86630d390a96152844c8d83236c2d188288d3b171c1f3444d8d3a249a1f3c9190baa0f9c2e943a5874a113235fc5c711e621a2226c44d09411a8646c86a08d7b119c18846bb8cf61dea226c91f0cba113437c46b986aa26141ab465d874a197235bc91b08ce16fa35ac86713ba2192359cd1708163462358cd57091e3562350c6af0ef51a7e48f86fb138a1be2262cd67098a35a2343c87d0d8e19f2342c60b0c121272341c5b9114d19ee3aa867a8d03247c39588830df919fe3038605093919f647a87f510d5148e3fa85228cf71d4c24e41a18342246a339c7d30f820e0231cc6710c4d10ee31c891c877b247c1de85b7094210ec37c466787c226141f1465d8876128232dc9250f06274c3be46598d32230440c45958b2a248a32ac7590939191e1898987061d167625d89290fea21a22a4c603125112a626284a8824304842ce8926812f025c48e85491249190613882468c73180c31c463d9232198c2e3863c8c7f1a2c37d463d9232143c43e85d28c770b24161849a885f1dec21787808c73247446e861a8c6f129c2fe85910b1118be48e8127040118b62ef85e50b5d18ae25385910b861622313c1bf048d17de49286ad0ef5175e49288d90e821dea2dfc19b123516f649488af13aa22aa2ddc9170112094406045b98ffa1ffc24e45b78e5a) (ReplayFast.packedGroup 6 0x24ee6428c969273318463b49378a16312a498cc351895244661a8c50914324ec49b475d972e2eaa399cb971761146e28d8b808e632dac5c0472196d62e1a26bc4d716b90ce619c8b388b072c7c59c4575963e2cca2a6c52712f2318a293c50b12723132285c50b0a4e15342ba8bfc8a17142c61b45278aa6149c4f88bc28aa7152c4f78bac8a9714c44f68b988a63146c4f58b828a37146c4f48b6c8a37135c49e8b5e89af12fc2a98b48897f0ce42a58b34867314c426b8b208053003c00684a3009e18ec014433386721cc43998333122112f625387f30c121d7223ac8a10a35117623a845c893312fc24c42a9897a0aa2268c4d113f1139e2688ab309ce24c4562453189a214c42c18ab48d631c8435849f58e4227d2490c92113e9289668a8d229447344c6914a219a2a348250fcd131a41287667a8d06943733d46824a19998615fa50bcca3196928566508cb49427328c6594a11994232ca507cc7f1925283662b8c6c941731646364a0998b231ba503c563188113e65db84f8940b2ee427c4a03971e2e8a500cb8d174527fe5c78ba493fb2d945bb400b80162d524fdc00b16a527e6559853089a327e42688a8c93f32a2455044e59ae213922b8cd6f09c915466b88d748a8735bc6ba44df89be2cf2292c4df1675002e26f800b167d13862928b2289bf27e42a185710aa2138426f8aea93f3149459349f78a4a2c92272cd7309c913166b284c48d63355435849f59aa61ac24cdcd51133527ce6a7899a8e4334b439049219a561c82465cd291241160669388ca8aff33442c044c1999e15fa1dbcccd09820edc66c44c1898233924bccc491273142c61945639806158a2afcc010abd153e5ff854e926f2fec2a6450b8aea24dc49c8bf90a16302249cc939182d24de49b8c2489f32f2427c4533978e14ca294cbc50a5124ee5e085268aeb27c42ba893b177e25e45e7493b92762f724f8cba913df2e544f6cb7f13d72da44f4cb5b127b2d142a9cb310a97135c58e45319586139a26bc93109ae154c2a58ae3158214c226bc4d7161d24c6558858395122a7226aca2109a914b650f84d489cb160c272852d1afd13962728d868b07160c498852d1af924c62728d848e431c846a089311a6d1c863908d4a9243248469f89311a6924863908d489197232c69e89311a65232e3908d468b0316041db8cdc8b031304674457f8afe0edc66d457f8982339a2bec57d076e335a2bec4c119c5158e2b1857d0a1630422bec939183d158e49b8c2c8abf157c2b1850b181d158e49c8c1c8abf24dc615454f8a9e157c2858c0c8abf24e460d454f926e30a22a6c54d0a9e142c605454f927230622a6c937184d13e627c854d12f22f5a2a6c93b17c914ce2c0853312f22f52299c93b17c514a62bf852912f22f4a294c93b17c1149e2be852712f22f42293c93b17bd1496292856309c22b9c2a7452589ae2c4a273c4e70abe15342998ae489cf135c58844d58a522484273852709aa149449e45118a2200e448b42fd99920e6c663428f8002247c17e84eb11960a3a42ac0970a8a21520b8c171123e05cc073887e927f1244246893e8daf1b4436b83b306f9217642e891c913b129404a889c8217129c0b1812d0215241e127811d03d52326352890680ef129404a80769147081c08b88c911451cae253872a91af235c494485f923a049c42f49e780020a541e3828e8fbf1f643ef838493cb129c0b0812f021518e633186388b3b12dc2ce471990e22244433467784ee19da313c2510c4d15a648b8569135215ba0c1c23f12de090a0c0c919030225740c146898e320372217c42f124902b625680ac8c47188c48e461f8c3e2472310c6211239187630e891c8bb7176c48c435186a2248a264c0010d11131e26484c68183030448b45678ace245a2b2c565122d278e2b489168ee31dc449147838f0624923bec77d12491e163c289248edb1db449148ff80020a3a3b7c76f12451c0e381891e8e031c0448f43dd87ba249a458c4a702150d3e1a7892286a70d4c491435586aa248a1acc35912450d5e1ab8922915f129403b40bd817a245a17ac2f5123d130e2518028833b067448d42f385e6247a1f2c3e5124d0f6e1ed892687c30f8449343df87be249a1f1c3e3124d052e259814a88ff130c23f41998332246a0c3c187123122b60c0891880d7000c035417d82fa24622c4c183123106160c2891884ff129c2c441fb83f624720fec1fd123907e60fc891c800f001c13f41ff83fe2472455c2fd123d0bee17d891e85ef0bdc48f481d903a249a2e8c5d1123117662ec89188df31be448f45d38ba6246237dc6fb123d22a626488fe8dff1bfc48f47818f0224923bdc77b1249229e45589288a6f22bc4944535914e24a2295c8b1125114564568928899f22a4494403b894a14da004c009099d00e601d8039123e145448c44e18a6a14ac56384cb15922abc5598a9f150e1382295caaf0a5527860df826f0491277e652883f194d05fe0bf891893ab24a446d86031201273e2f585ae9393249435785d6938b246c0b189bf825a13da0d8c91b024e06c40cc49bb9236049c0d281a0934f09e402680d48cb3196449349a1879a126a4cfc063093d267643489c710c124f649e8a328a5714ac55b46b18d6235724cdc6b11ab5139e2738a5e924324845364995912221a237ec6fd123d))) (q (ReplayFast.packedGroup 6 0xe9c50345258a5a149258ec52d09c10ce626a852d0671137e29684de8a4f14b41d384d50a4d24de26a852d074e24da28dc52d09aa146a298c52d09aa14c22a6c4d50a5a0e9c2a68c768aa714b426a8552962f1354296854b175512fe29684d5097d132e29684d5099527f600589fc9243226449046b191321ac24fac89913e9232e44c88ca943b298c50e4a1b94c6286a260c2fd098115fe17e8cc50afd2c565318cf09627298c67947d18aaa156424e42a58fa222a2151c2a3054a248a458c5550ab213c2098c13111612c461378626961f108c22a86b4961b249c24f873b053a0f7a585c17f00ba0612584c16102ca126a583c927093e1cec14d83de82df05b40b7849a94fb1f545cf46ab8d5629f24dec76d137a1dba582c7490e961272554c8c1155126b609d849e8bb724642ed89ad0ba925c60cc8971034128a648c803704be28a2199cc5b06663172581c91f005a2072580cb91043a2e4a57fc91f063e00cc17d4afd897623cc0c14afb85960b3c24d4af992460224246834e95ef24a430188dd0a692bd62a2877e95e709440c144e382ae138a35cc923072a1ae2578c4b70b0d09160b3826d04892bbe3d08d1c95db19ac2e94aeb84de090a26bc4d50a5a2cbc26b4ae98fd623c42954ae784be02f2572c31b063a24ca571c6df15c31f643db4adf8b0a0ab418a4add810608240f64a49891a292256dcc4718d231ac56cc985189e2b5e6178c3895ab2d0454985e712312b4e53182fd19f2249c6238c3b189e31ac63e8c8d193a32bc65f84c119e634045678cfd19e20edc65d8cab1932322463d8ad198ca319c4c28c2f12612b3e44c8d11154a28944fa88cb136b131430ec9f30d962b1230dc61d136a186a566c4d910c11b2636186c909392b2e43e8a58959312ec4804ac38d3a12ec4804a9d8d8e219a539c467123527ee43a886a801714b44fd8a73165a29bc561800a94e714940054a6f95262c62531cceb0ff633b2296cadf023e2b8226aca6309aa14442964a639232298c26a8a9d122e144c2964a63923e14b401e84d4874f29bc4918a6314e6247a17eccc9198e2b1c17e83a7123d2b1e1d18916958b35dc2724ac389c2137a3b8c771124529d61388a74805724640158443158304740bf4043808600942614abb82ce05a44314a2d834a28b2237c8db0fea22ca231c46f08c621aa315c49d0fc216943154ab98056130a55bc92911ba28f24d4c9a90f8d0106012804109852ad62318438951b21d45464225924e0f7c1ee822514a12ace35788349563059c556c2710d3922264448aab88aa249a47fc9190a1e21f427e83e68f9f0a5c3e744338dfa10cc37d47d39236014448d846d0266059427b47cf855e23fa1d1c7cf0fa60e8c48f47cf8f9e248a554c7e7114d2a9e193849e94bf09b452f4aa59a3a347c3598d091a1529260448a4895472d040dd8b4289cf2e443188b9289a32cbc2ba44cb89a2132c2734aa18072143c05e4a9f859e0b2c53c4a9d8a5a00e426a4a9b98ca2a5e61c8c4e952b2d042f18b42952324640a78a908183030402d80bc95272d040d68b429523246424f89f9006228ea547c4a30935243e67e8d0a854f248c151890f054d2a36493887d08aa2a0448c4a8b970a2a265b38b6e949304740f2472d8e5a2922542c27104812a0e4008a7c8c6b2e4431a8b928f3f32943cf8ca6950304741f143d18c420f4430d4a7f90fa218a53ec68b099129ee16c82d5093529e60e281c7093529de04980ac94eb09540a7824094e72fd41528bf68d471a8c4924a71852e126a1d3ccc7074e3322537cbf505462fda536c27314a31014528434d8f0a0d343bd48218d3220822c5c58b04fd28f628a89dd114d189648e8625147929ae13f849c84e709cc235800888ff06e423f4a6984e20352533cc9d195d29966578cbe94c72fd41508bf694c309c452fc167047928be0288a2e8d471a8c52ec5af0f0126ae0a489328d4724944d585450d45296e1ca837e85c3174c17085d894b313f44314a579a02343c68e4a5587660df2529c4db093d29462018932949f09cc4994a4d870626341bf4a4b96de2e12524c91f0a1a2912523c87d0df9291643e8a438dfa26f437f46a3924a16bc25086a30f0914e629c803a94830e541c1496d847a25b412143038a1a1bf418185d48ee316bc25086930ee1199e2218666947f247c28788870df5259648b85410cd6159a47dc2950935124624888fa85430a8c150892283fb07ec4b281fc947b168c3114a3b923222b44af81869473140c090415982b2126a347c68f1245171613682488b8317142e0849c946f0f241e3849a903b0bdc4c182fa887f207421f88188cbf197c2e38656946b20dc41c84a0811b023448b4181923206a401a8180903f246c40f85be891f123c2674a338b8e21dc43649a187962682518c927023a114c14f8945132e0f6a517c02b02a2130a516c119030928ae09688b094532464229811d144f05f44b5817e93f306940d4849e93e302241a849ef923e0a7c22982f4918b21f4484448f918a123c4934589923200d40d4858892ab171c4aa49ed925223043f584ce93d700b40b584c2874f0e9c3e589228fe30b7416f849a8f871fc43f9849c8f7f1fc435484c88d371a6c3df83a312451a6e3e1891e85470a8c34d891e93d333ec686457d99de332c2be4979995232e249ecc851935) (q (ReplayFast.packedGroup 6 0x345c4228d189473156451c47c38f8629aa4f0c24f02ba2782605c3010941302624888c106a9301e14e83da879f0c241e7849c980b022412f81e512ee078a247c48f091a300e3f5892696a71eec34d8b5302760d42600c05307660c2a0d5c1ab034e24ca01dc53b00752736492877b139a1df25ffc3bb06f902b624f885b010e01fe03f89a300e202b25fec86b136221825fdc4b702ce092238fc91f07220a7c275404b809601840cc42418e3e09024dec76f137a0e6e1cd891e97f30ecc53d870a870f0b141c345c5837e17122fbc9250ea617da5fbc251047d2f260f5808f01ce16125a8c4f309ed1d5e3ab89248d2f1a5c2964b4f872e24ca58ac251047d0e1e1c883869627046c1ed4a5986de2f224abc1eb12ae07b250ecb9104322e4a1abc92306ae255c1ac4a1b8dca1b9c33f4a03918222624ffc87714b125f650189ff17222e4c5c48b7d12fa2dea4f2c7bb0e8e1eda4dcc6e710c50dbe4f1836f0acd226649484cf137214aa39cc11513c906561c082e9062a0654189456398b631744c28739123d0bf617e85628aff15fc2b1454f8afe286a294c5290a9d14962928b4e89bf137c5a84563962628722afcb131a050ede1db8ca919790e9e2af83a70ac6310a338c55f187d13b62af8c3c876f0edc58a44c199821302239c51109d9099e239891a84c7098c48c82670ce2245a348c2810d211db61418801111e1db444c84c897eb24a40e48b2297e7094453c824295d312dc12881670b891f3e16a833b0f9d27c6491848d13e128b6516891895cf2ba449445078a06245c282850715ce2462355c6c30d552a0e1e387ce93d71b3c54147bf8882114c22a89190b8e2422347c68b0d1d18ae3a987be85a70b4c4f5452f8a5e247a2ddc917072a16ea207c2830c55103668b8d19081a103a422c41b108926f64de892292e325c448d4a439486247a40ec81d123d2fc60e484d30c9608f256acad51685160e4508582947b28f44944bef8126036a5dccbb91239186e30d891c97db09bc48e4beb8bfe17f45f4c6e70dca12725f3c8d90a5510ce43e843297cb0eec3ec8382889f113c225893297c7231c28a4be191ba14525efc5fb099d2f764608928955324a43a088d915512f6e65f84c097b305945ebc05109852f56129824b12652f4e49489cb0dce13c429a4bcd979a24a25e8c91f10fa143c37d4bcf8fd623042954bcd8e82231c2fa8ab6979724943a088dd0f012f2621984a0978f1d044944bc595922f0e3fa892897832b944554bbf947a24a25dcc26f0b312ede12881e889ff13fc090475f809a1d7a5d8c3b3071118ae13e826b0be218aa4a6c699147d037606d894d01b90cbe17e8a1a86570cac197893286cf0d9c492897f12452eb606d894f01bd01c6038807503d1031648b808301892eae3f2889714652ea66558ba5962a32ec1db41fd8042006448e885b012607f25d0cb41037a2d0a577c0530de92b160fe891c9347026404f81e88137040c24d407f80fe026c0f4485d8042006448e826f10b915b648b856b134615b24e7cb4116862a544e74a778042007c00c885b14ed0d9e6528367194d299655f80ed157927a64938cf719fa34445128921098a2b1436589f315de232a4c8c07f1741233646688a892f3327453284c0865f316c1978c5c8d2323a434884c88657317462d832a9083316c4c88c5c8afb25e42be461d99fe34445678a2519ee24844f484c51a3e232c30e46d38da621025d1c7a11a1633e467e4ba18136079a3fcc5cb0ff221825ccc7bd0f6d2e5e363888910d52e5648c8187129606125c7cb0915592e361c8892281d703ac2b989168be717cc2a385388a43225c2904b8782ae056c24d4b839232143c33885d2970304f424f408f83ca023c0f54b7f923a2dec3148b8517352bb648c850f15d9295e4658b1314ad24be497891a831306a40c44b7791ba24725b6c4f10dca132253bc5ab14ed216e103885a96d71d343a8849c96d300b417a49679742259c5bd8b8496bf236446b4b3b89ce18d4250440f881e24ca59ac9170f82143c4f147959a2e346420887949303247c17c898105ed12a659d84a890ff247c220887e908b106424f884516692d765898d0096b714fc2504b55812e1dea5a9c69b0f760d525a4c7d90ef52d1e30188dd11650a8e29d869109390a8615082a3123d02362fd860301192d1602986e29093246c424891b0092119c18780650d6d04360238688811b043448e408b8116023259ec919088e2cf259fc5fb118e22ca59ec03702fd2cee3c8892490ff247c163887e821b04341038856967304540f24b3580061282599c91f124e0a7c46749598d5a13220fdc91d03fe25640fd4b31923606744a6819e82230444596c25f03c92126029884896430e845904b2b90fa21b2594c27909ed2c9e043835480e7036403980d4964b0e5419f8a4c9647236c29a4b21923e0a7c22082f4915b05fc06588ac819b079406681e8963f247c14c88aa94c724642cd88770ba5286614d83da93ef026c03f81e28d0724a446d86829353163452d48998542247a3b6c2a30d921322296c92313521db2270c52d165e246c48c8b1b1526138459b8b4a85fb0bf450c457d94c60bf42be4581913216021dbc2fd076d228629689f68a170e9c45044d58a5a0e9c26a850b18a1153e1d3854e8a9714b426a854b1761157e1d3855e940f) (ReplayFast.packedGroup 6 0x64e48c814f049e099c25d89290fea236c6288ac911ae064c3028607124e04745ca8185123e115c4e5886a9273328449c42f198ca31ec644417f9232114c178817e864f316c1938c5c95a32b4463d4ac3848e07245614b959232093c0a78b949a43339c0028b3a99ab2dc45bd8b7f170a3352459c8c111652ebe5d785289a2b247c01a831f05f126d668e88cb136903de07b89329297252c48f4d138fca27ea4fac91f058a27d254dca9b18f5252e455894b05f5154e2a9850a9a1b106420d849e85a701341694d078fea23cc2e38b2a88df231c2374d05805a130a49bc9370a4e24e4681c985185d2cfe3fa88f311b22cfa680c931127133fe345895885eb247c1cc82f497ff2ffc4934bdf9252231c5ef4cfb882e20ca4dec3810e1626f25f6c1c90bea2fb411e4cf59236119a679c093093d33c60df8bf5123933be137823c916f22dc5df4b2b8d8e2caa66fc20b040a337c48f4ce584da247266fcb4f19c92cce48c850f10fa0f9a4b1c963124d2bd61c88b32946b082466f4601924a1e3c57a403b8c0200ea519c4ad146920c642388308ad71f9451942d185a215aa676c1c90c06093c11f4ceb875e0e341c04a9b988e247c6188985153500ee2a3803a99b3157466c43a387461ef41c04ce98f921a6437d4ad1988e30ec6278ad08a9b15342b7891e99cf2e4410c8b9299bf024c10044ff8a2e136427f849c98e3238c2904c6d895a12825ffc11d159d15362b4803d0ade15342b54bbb8e8224925bcc5f511b62efa01fc7410d5a27aa012c025007d2d9666f849c96af1f645ff4ad3957a2994636849e93e727cc3654acf892223041ee461d98e218724f4cc7113d12a1e6388ace8e8b31c43a28ad289af2d5c54384d692731d1449c44d596ae2a1c5dd84d48a972a1c5ab854a941f1d1450747058e8a1c1219cca87067124de5438b57126d146e5438b570a3514c65438b570a61154e5438b570aa52c5e5438b57162d12fe54384be89972a1c26547db96ae1f6a4fecb5713f9002e5ab800b16ca2de2262cc7109891b2e63886ca98f71d1463d4b6396ae2d8a5b0cb5716c131f63a28c7c99cb22ac275813f10b5338e12d81a70309338626c886c99bf1f842d2882899bb1f4432b4cdb8d5e20ca01fc03f098533661d9837c97830ecc1be49f5969e2f02017c49b005300bc01449ab8126035a2a6c3a305e90f860178c4283b70f844d583dd03b60f82293cb570e8a2a1c293893918e615324dacc7113ea26d266bc7d516f533565ce8b670e6130ae6688c2a99a721dc2e3886299a323040448922842b085449947338e6614a2667c7f513a93336229817e999704546164cc990ee14b2663c8750fd6218a662c09d00c62e02661c585103933063f589fa85e7247c22982f2997f04746164c739082311a638c9251abe23946b0474598e232fc63889250e8a31ca65fc923067e31ca65ec92911e61fd429b4cbb90fa1afa2b7c56b134a15ba10ec3b30e15086610e8219093d2d660aa891a96af2d5c0e48b5894fb24745be8b8914f932e61cc837e92c70f944b183e0996b216c4c34cb3873227424c0c035063e2602654c4bb0a55295e6578a5699472d746874b6987422da20acc15f02b1325e4518c96994324c443fc75d0a15144648f849f006621fa01ec511007a246264dc29f1155325e42d849f010e07b252fc4b714bd324e137896c931f0e144c78382992312dc52f4c8787660e024e8c3b307091df6492877f13a21df2642c49d16d6132263fc467058e0c2a63cc77f012e03525c6c7570e9e1d045c68384821704540854c7790b60802440ca87110131d62768c5294af2f6c52b4a81924e110c5404c6f872a0e0a19ac335060e1dfa4e5c6cf0daa1272109c58504262b924e1c11b03cd220655784ca8f8f248c1c0837d0f961d5c3e3452d90d2272c43342a3924614b41518880906320bc4e18830871f0eb41c7838098db016c03182f89283249c14d894112c60f925a7c38d169d318e2948b9b175d3186073849e989b313429a4c5f84de31660df824681330d4404c83588a532eec294450b9776142a299cbbb0a6528165dd8a0489f32eec27c45279776149a49bcbbb126d15365dd854c98af249c246811d07b6265c1ee4c5197ea091a626c9b70a55312e248852a88af222422b891e98930e844914c458fea225c4354c43809a130a0f9c1f303e2261a620c24f0b8930fe48b87c90a1e159a61ec929118e1d044534c3780a629a261ac11d049e29e404081e4986724a447b874f0a692a26493811b08120f8a4b3cb9f12ce18a45444c2d891a0792615c49111860792614c7471245273649288e30a8e2732613cb410bd62d0a224c4491112247a535cd171a32211c5354c2598b631741598aa68ee30a2414687708b2b16544914c23800a128205ac0b5016e0bd2610c20703d5307e0f581e704c6022c2b34b5b819e0f922cacb5b0b2929de0418a768d2f248c3c5869690bb024c42e46bd8b0a1af260ec20b040a24ca5d6c0931759306e1de85669833093c48c412b923a081c09581fa929f0c544a78310982f17f42ff849c982b316c39a8c5c982711b4029830a9823156c27840c5922e094448b80e30189303e2d2827e88df17d4237441d84ce10744344c0d90b613725dec9290eae14d222bc45508ae249c43b891897772ef41318bba89bf137c5978b3694d7)))) (q (q (ReplayFast.packedGroup 6 0x1d0405b87fb11e62bda05bc929124a1d0446e8735123e0ecc30182a10cce21f44e380b7122e198c28787c90d3e1c041f386f9168a13ec30042a99306119c0b38438854f24a44608bbe816f119c1d9805319c224a4492874114aa321c07f8349054e0aa41a1834100fa01b403780dd0b5602dc06649c789222efa39ac9290c06249c4608bbe8e5f21c443646018c021cd20b5c16b19bd086e09a84f6842f086c10b849e83b317844a141cf839e07640a547018766247c029846706161cbc34f89c70e0113462688a6f169525c60d989709acf04a40d14d658a1215a418085da8bcb17942ea4bab91f22eaa6b1c1b30252066252ac2d714a904e60878139062101fe041807e97571b745d54d618276216a268c58309a22d326afc5b912b13526493811b10ae03ec1f14ce1821e04e418b4bad81c62eb25cdc10f02720c322d0c2071735162e2d0858a93eb043c09c894e82c705ac0b189f50935337e0b1849a9737046c42b472f80a60ecc600872f062d2d1e3f58b4693b71d0449249af8d8e21d43f28ce08ffb23cc49446ab8ffa1aaa417c51513b6133a07acb9b0a6503ce55f8abd01e629946a480f48f8720cc4d7882e8b3f13b466f458f8b3e163c3e148318b4620c26aec0f3093d356e4d1849e97f729e45fd4d599252180c46d8cbc94e731a4507499b8d8e266a2a5c87f0c52152a0a4ca730291146e2a5851b0c5221fa6abc27117e12cf648c825f167935561cc837e9aa730942568c149aa3247c3e485030d3d2f1646d8bc49a5f311c4c28d2e991b16346464bff91822ffa560c25f15812fde53c8bf69a9f313c17844e59676000c67344c5898a13924e0c78113821dfa07ac0f5157d352e65584c098b309b462c44e789ce245269ec67118a534d665684c09a2b34d460a47758a7e1e3c3ba4d078e6a1be266dcc47187625846278c2f130a31922b8c8d919b5150e2a1857092731f6c39889388ed714ec3b54b7f96fe2eba67dc9c10c01338e265857499bf314c66acc6916c1323e64a893a991b0e441bf4c7d90fe2442638cc2f12c1319e5b38b6f0e423352354c6a90a3130d664f8cae92c32444632887912c2311c49846cb9a361b2a2a5cb670a6221fc66b83e0842715f41db854a8423084c1088ae4976b0a2c14285948077155401d47918f220d6a10acb911726087c10a44ff8ab2096427f4b6d802a003461a4a0584ea0a045b647398792071439c43a7940a0e9a27cc4f9074d281e5028a068aa313e450344c5898a15422a1c4c50a85283e63e8a0e96c731f46474b6198fa3232292c52516c5137e26f8b628a672ed42994b4d969a2d823e3c70b0f8d15362a689169883319c49448bd917a24a25f6c5fb17d92f7e44b8d0696f32de449449819302247a10ec55d04392da65b4891e95d3338c48c4ab58fb20eec029830e93c312dc4f0469184ea1a423b6c2810ed902360e4808c93d70f140a9844315691f3e0df8ae88adf15bc48b441d88ae1072239c11f08e51eee1e387ce8a331d244f543cf80aa14620c9c2bb079d00a60ad80288293249413381930f76052252bcc9d14ad244e3f08d3c8f7724a43fa8912821b1eec57040e581ca0432562c095093501de03e8076922724a4479803f158a23ba3b8c9170aca1dc4489419b83362fe2023c04701e6036258bccaf192a3272562c60b09b226720a4c1490fea24a24fac09501a9052648c891f124a24a446c819311e6235c493845317be0474295849107b6052448d8af7123a240430581c904ce11c4620811d123e114c48e82db1a2a337c0f5825b04c227d40e78413082a2c5c5624c4190c20b1466f8cfb04c207aa58bc8fd093d05461678150913b020444e48cd8b4a31c23e6c7cd1199142e0a78c4087c32c5c285415182a20f826a4c4150826127a67dc919023a247c2298b5909b2338c3568cfb13e9333e6678d16935703b44d54d278fb6349a6a3cb9b0e65066e04a819a9a8b325464c454b8abe1872294c54b0a5119e603985848be324742d285f10c3d11d623a86788327246448d814f032609b462cc24f18b1064e48e891b1232053c0c98aac9a8704dc1894d418b0a127c15583129a7f0e542c68a4c992706fc6494d3d939633fc24e4d3b8fb61c8263dc2c511c122f647588bd0a55319e60b8c3c89c313845b0487998ce31ea336c39107090a9647588790cda0a9269ccabf01e62af24fdc6d111e2266e3f589fa8d971ac42c084c51336154436584e492bf249c1f2895f07bd1c9e138824881ef1a4c393870081eb2af407a80f697bf24a44798bde9a6f12ec26788c71251135659784d49a6b12cc612475d8eba142a486cd171a321c7420d8419121924de48a8936906f2e1c11f46a5906e1a944194a2584f203524dacd0f150e289467e8cf90f4226d2699c55f1a1d1d7639b875c9a6330c448f8c47130a3402168c2d10acd211642388449a5f313c6324d2d94f20922202c927090610141ef4cd599aa1f545cd4ccd923200dc6664bb3976614ca474c4d911d221a25c0c06517012d2e5a58b609807115c2298c0310d134ae18c8b1e940724a43f58a0298cb319463d4d299252236c33f89009a4f1c846314d23991232624bbc867136621aa0fcc97703f1333e6868d1892bb079c4ae81e899431f6c5b84907837e241a39bc7db0e61158e62d8c5d0ac61cdc49a4c51999e24a2564c99b0d95) (q (ReplayFast.packedGroup 6 0x86e10d8d7592d606626b9c55d070935c61ca89d09adf04d427b4d699ad224a26b6c87710ea246401b891e965b11b40298b2d1825334e3f58cd298ef31dc48e4d6b925223dc3a78d69816e275c57b4d5d8fe624726a8c9250fb22364357874f06991c3e27d870f0615326e48f84411935341e043895c94ff171c53f4ce1993e285c1978a1f124213144f988cb1a3a343c5ae8bdb19bf35146584aab91e2225c36e8bfc9457124429b48a3837e093c451488b91162aaa3cdc1bf02c2045451547978f2e1e6c49a4cdb8d1a2562273c51b09ce21fa66bc7e7124d33264bf8c8283f7247442d849f10ae02ac0fd4c798fb21a8206fcb5501bd319e14b83dc908701944214bd79236127c4fc80c316610c8e1918c1c979f246c4fc849f02522cc2467c099119d083e612820f0655096e12d81ea911b249c08e888c905f246c2338053105d2e2e13384f306162cb64c4830c964727644314b21893618ec53ecb0917ad1346450891b165e2cdc268496796de29f45c5896695d7134c6644acf85b61b4438547cb853e0d6a1cdc7cb0735013e24d804f00e51156036837c830b115443e8184958f0b6c1628ac1998e247a553c2a11aa12a8e5a08601031a01ca52ec87710c5293e1d98c368eeb1f243ba43e196fa0f82512c0951449276e03e85548987268426140b5922e14fc05a439f873e2b1a300cb411686246c551860083e3246408e826102f907be0f881ef01a9266604b80d48fe724a43018b228fb7180c29a4761925223c43a788ee8e67014c13883b301b11bce49488d918651a7e0e38af28d270724579469191de24920ddc1bb0ba91a2e56089188057246412f802a8ccf2c8448f45d78352012440f452988a614a448f454d895e12d449945298d8e11542218c44899309440df8aea881322044508b37169615d43ed8c6716ce14c42948cd70e650f4600c801b003a23d21e5c9cb0d22127217ac92507a2297201fc2d7007d0ab619882ad061900fe494803f0fe6276c33340b5922e1f242878564815f046c20483de807f171c1d987f312520f2c1388053149e119c4928741015e00fc05789170cc624a449283b30fe60f2c1388053149e119c61f850f0f9214fc2b488d90e6a02d43458700807f247c46c873505ea247401f854d0ff6240429580d5012e02542eb877f13421c443b084a309911536527891f08ce1104380403f8fe6249448b866308ce1cd449488d9149e11043a083b304e2014c01f8b45179e0c7c380868b0a9a01cc06c80d5093e15dc04b84b30de51a2e49489250e821fec295876518f10bd649487410c0623ba05ac4490882110c1f385d506021284349869e815f24941d987f3125209c40298a4f007e036403988d9015e1fcc1d98053124a119c52789290e821fd43458998815f247c220894905ea02d42c280af02362a9c48e8207130e078c0e4893e954f24a43a089d5016e1fec567499993aa247237dc6c5021910ae2d0807e879724a452787f3007e119c21587fb079626644ea891d00a60ecc13c892500e603540b187410552236439a8097012a14d4295877b0efe2684304860b09221d842518043093a25643888bcf093e192608d8cdb07b5175e2eb89248aab0474596442b88ce1c04029842b08ce249439a89290e820ecc13c80d5012e23643bf8689149e1fcc22484410886247c2aa84670fe624a4029842b124a1d041d98a4f08821a2c48f4555922e198c2aa85590782143c3e485b90a5619243b2876707ce1dc2345c92911b209e447787f517be07242958aa7092216822f2c50f0ba910ae49487f3123a1fd44ea43c1923e1f2428783c10d1610aa1e0c5550cc617043e883c10ba510ae21586fa8b7324a42dc85e4954f03645e785aa9227045442b433186622a9a2d3c5a712252d6e5ad83dc979f2f3c5a24cdb81f203240d14be38b72303a5f0c30f179f044c18545d78e6a175a5afc8d91249086e13b821a842724ec1094971824e25c2527ca4f124d295649488d90a55293e49287f30551271e2cb81f6938b124c0ff48858e0a28423e6c8850f9925361ff8d08887b10f418e894884230c6418f8210862f0ab418c8316864f216c1948c1c84d32a5461384a0842f09a45274211842e0842181c303123d0ace6328cdb064e0acc673887e905f09e44e247f391e624a21a4c78d06911e2648f87c9129a247a39ac4fb0d5e300234fc69f0bee1b8a01fc2d7007d15ae5f4856a8ccf24a42fd88c7105d01fe42d807f093d19664d58d5c8bef247c1f38d068bcb2364480410b8382042a261c49b11be042a172c927110e164c3f98658807f171c01f40b79252180c5f0403f925224943a080b7007e179433387350ff62364480827900a6249446c87fb052a0a841d9816301aa025c04a89a10946130c34282e512b217dc3888b448e6b00fc333898308ce1c060b384b70871199e2f289250552249a300c1b3093d179647989288b5b09e42d6450d840e1432288c049061d143610485108993132434243498f1216bc28685e4868724a42fd8be2855324a43a08b5e807f247c15489170f922494150891f12521d04479887d0a5e23bc01f868486832f3c49442a98f9e02da153c0cf03c502de05b8929124a247446e86030fea30ca05bc0b7124a2f3448e40b7923a12dc492892911ba180c3a080b7054e249c15487fb11e62bda05bc9251252) (ReplayFast.packedGroup 6 0x1104434405d80ba0bea59ec491099d27be48f83a1006e27ba07cc0cb0156067a064c0f90192067a377cd4d0ddd2cae48d81a91b011f863f08c0e8873110467a8438963f143c2e941d98c5a07620c4c03503112b8e49487f517cd04c608a8130944f1b44663490385320bea446c927052a223237cc4011a11114648c824f144d0fa61f486f908a2240a550c39515412b7e53c8b148f271a9c3c98784959b1d0459289228fef1fdc39f4a7d8da227023c3c5450f1e1e1a4a8c02d14f9067e48d819f12a206824e0c5c711f22c8a296c9c109fa14b43738b2293831fdc372886a8a5b13f43f0852c936f2a546368600935f23c43ac875b0caa13f44dc498f89a6171c48d826d048d20fe44b888f10cd194e3f586528d4b225c35247a793822492392c9df0006294a02bc0570252127a378c91902a62cf236fcb6b0fd1194e46184ce8c47093c69643af875e0e2c4c745d7923a1694607860f0c4512e6248853688932d6413385d6856f0a7426d834e83f3194c32584ce82432b7c24f40df912e15c2062c74f0fb21b7c06280df11e21eda06fc8f10fea031406f891f0dbe07e419082cd0d361abc3ec88d90e9e225c4368449096e048402a891b056e2ec2190c7f5112e21820fcc7f511b21d3c2e48919123611bc25c41f783f207da090c91f0e4a04841908b1e8ab709d412c85078fea225c56644b996b209d412c84d909fa3064320446f839214d215dc3fd09ed0ade1b98a69012e1dea062c0df0dbe128c2ad8561056e0aec283869b0f4e0312216c8d917ce26dc29a40c5922e247c35787d90e9e1fd444b886110da1c94163832108920bdc4a480331ada249c14f829b052a248c53c8c0b123a11bc062849f0de212e421684911a911bc6530891a8a0f15842ad891705760adc06f891f0dbe1abc3ec874f0946141c16683990f6a12dc3fa889710da1c945d883210892252407f8a7914c2246a25cc4b917cd1bbe6448ce08b6b2e9428bcc8f1959043648d81350b46339427b40df91e2037c3a787d9021a141c36f87b70ab60aec48b88970fea12dc595891914ea246a283c6df0fea23c444b87b7057613ba086c6df0d5e1f643d4810d0f82245c06f891b096e1a4c3b0410d988a1fd444b86ef09de0ae439240df8dbe23dc2b0810d0b9a1bc449186af0fb2246c06f83730b6a025c53440df8dbe23dc3a7856115c61f0448b810d0b9a26bc4938923091a0224378869b0d5e1f6446c86b916a6022428381210a2e246c13880df0b5612cc41f8784935f23dc13a8259135d31e60e485fb14911bc636f856100aa23dc3a78ae30d5e1f6409086f1112e1c92605c4c912e62c42603c9250a8a1e3c46e874119f62f2a459c8dd0e821fac459495f924e127c39d895e8b8324642e085d28ad315a41b78c0a934b23cc2788a7e828304ec0a083da8e07247c4d28702807b00f448f4a4984be2922601c04109352f8e494867b11dd2b760df825115b92a262468d7892eb249c5448983015d239647289248c6b1f5431a891c927f24fc49448e7812e31e449245259146363224bc5251682137c58e8b1b163225d45a143a9923a239c24b439b92460e6c1d44459923e222422c4349869224625dacc07124d15ae47c856a9717359448c435786ae247a53ec01114f92cfe1358be286070c0c48c43c187822462576c2811abd13fe13a84fe958f0a0c5764a3984b228e22ebc5d7123528be16b8ac68fd31fa466d4999912e2e2a057c0af124d10f6163843c92e325c448d46fb8e7a1bea45fc28d17691f362238c028e7f1cfc67f47498e822cfa267c9290a6e274c26747138e2624a2387c2db0e1d0f3613b899882170f34085474385b228ba355c66f0f99070e3a486aa80ef070c03b42a5917e0a9201dc743007528163ac8a0494a7294c6524be797ce24a23f1c275050624a446c87e29b6b007400c86009b67008c00f8600817b115c5914039807202f2088c4911186334408849af912e26ba086c73d02192516493811d08a62512513ca27123136c66d8892898e331c448f4db18cfe1a0a260c4c1195632b44bf8c831275360e6c189229b5f1f9c5f347db8fb624a26d6c11b03d536ae25989de9b53099c43440a5814a126a6d3c9d70a69357646f8d5c9b4b21a4133830e98c316146d14057833e015c6304da38626254418a45a98b521e126d0c92301120d441aa80cd027601fa6cfc2630cc6090a6cec927091a249c14b888c809f0ecc0274d9b85ae35c26ccc099093d365e04081c303c919de491808913e20d4423ac9270fd628aa226c91910fa143c22643cf8cee11d41e74d959a4a1d3c3ab8d7a9b2706b40cf4aed923213f443e8aec9b2317ac2ea495f853a257a603cd0d180e127a6c7c41907b5294e653836714a5363612789810159362e0a989189b1312dc52d4d878bf6230c29b4b1f807a0bda1abc92305322c7c09e83569b0b248c14f89f09b070a4c1a84d7d85ae35f26c0c0490b7d35fe48d8271125935f62338c0095db16445764d7b896e35ea2c7c3b300a601ca263c7550ea6163c33d44ab8956131a6bdc2d71781319e2468c669af3021c0f349a5934a1bfa593c1a7036e13a21b1c923090a0d8c59341bb835206ea51cc6d509b228e25fdc25117f535de14b83de9a9f30e46a78ce095571fd45554057833e015c27b468b9232097c08e868b12d605f2591cb2310c9))) (q (q (ReplayFast.packedGroup 6 0x132c2c144ab829e12aa02bc0571235256e171895a9b8337744944a3b9476246215bc2b712452e2e5c589169b5f1b446f648b7916e24a235bc6b71235057625b815c9b0f36bc4944d2b803e3702379c6f312513396672891c8c7f18fc48f4cf59b0e24a2626c8c119e904c60e08130959b34ac48f47938f2624924a8c74f15990b261648950967f181459f42b385662a6a27fc26b09fd2bb66fd892884eb09d45764ac7989a24a2237c7fb08dd1fde36787f6947309d451c474d84fa2b1a21ec43d123d1b36366874d0fd12b863628ae08d431a8449245f38eaa17ca701c5450f01371e4be8dc709f1310e43e85ef91e21b4443144d189a2137c44088a089a3002c62185ef1c06281c7048b7511021342621cb7312fa281c7078966859f00b40b282cf1885383e44084d09c17132c4504e01924616346c145ef9c0215445d3892911e62d9c2f78e0b1249383658485c492ab23cc3f589549c172d9c32989270fea2d9c46e8bcd177a360a700ce0111021342704c91d16fa1f545c44e0782c21712314c91d16f618a45c44e0585362522701cb7d123a002c3ea8a009c03002c5ba897c9bff360c4934dfd8cf62bda6fdc8f30fea1fca6fcc077093537de2d580c69beb125c5b3800b16e625f26f9c4910e25362e01f8d8a80b3016424f4d13829a04b40d04531912e344a1f0c53107c1227619e889c981f0ecc6f745f1923a17c43078c0e9be31cec68680de8917248c4fc829d1ba2122c1b6835892d713cc133891b033225ac5a8421b923609dc09a821a96b7214c4ac495b8b0a0b9c5ad4873853a05041a943b9924e247c3ab874112b6233a13dc27b077221ca2a5ca7f123d0f862a583e09bdf014c5124ded85b635c2438c871132935de07d8856839b35dc4934091807e248a03dc07b01220cf40e688ae9bd712540044d7580420064128885b010606fc4c34d2f923611b40998b2904f2014c6ba4aed850619ec5764517990624f428b436f922e143c1b748419a5e21046324a47923e272c5234de9839206fc55b891c864b02246164315864a0c5202cc05900c61a22498c75712511476009800d0b1a147243ccc6510f231cc4984d859b6a309c6904d8392460e846c24c499892360a6f3c29507b92ca648d805308da2ca2319c91d182a158c2a286330c3d2d565aa8a4e9bcb24a43aa8d68920b1f944824de396aa22ba411c9230102208a255c2710c45122e1af835d03550e4e2458261072612aa35bc0530d6d378625b8b149bbf022444f4ddd91ba2dde33f85348b832ddc4804505923209d412c88870a0a1702437c89110de21b2318c2db0f5e0e12106c631041a247221dc43b1bb7025c5274dd9923e1f242194dd79aea13da681cc471412283468184ec8227099c44b84f3103e0c2c48d830f022627e20bec41d16a505c60b8817c9bab0c941914dd3829e2ab25fdc27117f537466008113061d271e47288dd138d1dbe1cc82c5190d1da649187690ede0a845ff48d3829e190245bc8d3116d372e0c78b2f1b95373e25b8ab09b030ecc6c04dcd8fea33c26e5cb4108ed35f66be82d70766014c08986e29b9319ac3318b67174e371e4b38bb29b8b1b3c3f44837849e20da6e1c39f149930664608c19124d370600c802101592b26564891a8ad31ef42b444ef89b213ba6dfc49111862304491885b015a02ac0f54c858d5a32126d5cdab14a5314e48c85010bb51e5e3cb8ca4969324943578b489897114c2e3891894170e541bf4a099412282c6398c5296cb1b1c35787f716c92e6601d85a68aeb22042ba40f781ee247a594c91b02662ca239ec73d173111de59b8b4a88cb11dc2328469126907a60448c4b03d136f63ab874f1af51bce3f386f299db12342d04b9f94f635c20aec15d19da278448e49d9837e0944121482b905a27644154433923e143c2194a59923e1b4448c891f10fa29625c4cb89173d179643e85e49b7734e469042ed98620bb46174a59922e247c3e0850f16660c0c52c4bcf9afe2f3a10cc21903d536de4798db69b7313644e58cc6936f309c4db4cd391e6334a6dbc4d91999346e479864b0c16182466641238246068267ac49119a20d4215dc3f305752b6e13384670d7d2b2609381a5033d10b621689288b03311c3388c5314122b6c3828b61193a285c1978a1f195e2f6c5ae8d0f1a3a232c35885431592160468d8d0b19fa2e946558cf51931363620e830e90bb217448e4d81855e304a560cac112352c7e58f89189af323cc4944b4791e62d1a41cc5a310721f944164ac188da13da454c2db05960b7456046df91e6331a292c3911a5614922f1c503115106b60d685e312311b4e24e86d30dbd33a634a84a0972b1a143794b6591c600ec5b24b278046007c48c811713f22e52481c491011d22a6674891e90e711c400441bd964e06ac49981bd09d11f1618c89028ccb23dc43986650f8a22ec4544d65988e30945064d5f925218243794d499252182c3b04cff90c233ee13384f699eb30e467a42998532252a329c65312512d461338b5099eb34bc6444ce5840e18ba3cbc797194d336e18c831f015933364478320995b04745854c2182363082630c2c518c1323e08f8c2c98db099c5fe4c1992320474666463f8f9218fa5b5c303094129f643e8a7c9477246c0d48a3b004e1dda5a9c4f3061d02f648f829f1156326c05e42fb88ae) (ReplayFast.packedGroup 6 0x353448d8c2518ca32240da81b90b0a0cc409e8baf093e32dc024804319c2067424d812f1a1106e648d8c05093e01241878311033a0dd437c8cb7043106d649286ad1702301424f8049036a06e418783bb075a16a41b2854c85fb2d046d9860117023012172cd3b18c62dcc111c7d518a9043625d8b2f1236022c2e381770fea17242e189250cf633c44508b370fee320c35688d9192a002c5b3849712fa35345d384d30d0e311c6928377058a0dec1b68099185e32dc411855114f6072c39c8b4d1a122dbc4b38bb31a0631d43828213184a335464e8a17065e08646448c65189e30e40868ccf14d636d431a8d26821b287c49084c513e6232c68e8d0f16ba2f6c657872514a62a540248d3b021a318c41583f11725086664e8a17065e337c64c8ce117b6345c68c8179108e2e943928caa8427246c0298271017d07861ca89f0839715d458c824f11a506f604585c30b9212ec3fa8925036719ec5f341ab969629bc26541798abe26d44f441778116170c2e487f509762494056c67b0859022e1d9887d09762cbc00580ad16ce125c4be82e512461fd443182db1886249446c86d5107a022c48e867f177a0e141c88c2f0716088c25c8b7b123620944508b37122e143c64a8c83196e265443486871042311c69284b51a9a133c4778be30eaa129c2c58b3f0b4a047c2c9892719f209c40bb8b190aea2d344b38b6f140e2e140bc81ab16f6228459b8575169a2dbc5c2800b092e25f44b38a0719f2245c46c8895188e198c33786690b9e37245d387970c662d0c6818c7519aa1cdc3828a1316e60cbc109821503962d4a0d5c5d5037606cc0db85eb0e4a354c3ca8d21141a03d43828c75142233541978c9d195e2f6c5ae8a87144233f44908ba5098a32ac4f98c991196322468e8c651a1e313c6848c3918c62e9c11c822b047610ec047895307fa2c320bcc08b015a21f425d87f5107a218c16d86d5124a1a1c48e867f17c623bc3aa8b3f0b4a047c25d891b04e223643fa84b910422bbc52784f31ba2025c18785bf0c3e018c1138235043105de493811f1246246c0a78b6d05fa249c491817902ee06ac5ec849b052e0f6c20981e1037a27e217ec4f30b7d06f60438352815b12ec43e87f510c61b5441e808b123a19fc492840f17c5022e25d87f510fa246c621883d10c60b6c36a82e51246249446c8825122e143c410808b182e19ac1368be30e9a18dc2c885dc811712ec3fa887d1236310c41e886305b61b541728923124a236441289170a1e1a1c41080ad09722ef41c2839f037a09b417e8917037e053c1138b1f023e07944ab808b040e159457784f31ba2196217ec87d09761fd443182db123609b443486871042083e48d858f09e637445a8830f1086207a0dec2e5124612ec43e87f510c60b6c621892511b202b45de8385072230bc1c5822309722cbc0058b67092e25f43ea891b107a1b5441288a1166e245c64a8c8310d2225465b89950d0e20846238d2504c6198c33786690e362e9c6e38797046a12d42a88b191a56353426788ef17c615d43aa8b4d16de37246818c750e0a28440de8b7d167e047c2e785931b2e255c5a1892719f22c241058205041e34ec541879519aa318c6848d4e837b1f546238b8518c630e42b18c4f05fa2d844bc40ad90fa12ec597800b16ce125c4be87d50fea246c621883d10c60b6c36a82e51246249446c882511422cdc48b850f192a320c4348895196e26543438821188e34940e4867f0d0a2df47048ba71b8e2ecc25a84af04da2c641d38d031a9a15d43828b4d16de2e146318d3d015a1b5448b850f11b20b6c43e87f50eae0cec19e852b16121c6c58f85d5077a0efc4e583090ace15bc21384650e6a0cd2056c385073e0e441c58c2f1872313c5b08c9d142e1d14131866f0cd218e43cb8caf17b615fc2b18be70cf60efc2be8b411b6a36cc0de818d090a2f84056457d8e6e21fc1598c89193232ac5d2855f0c3a27a42be848d184224ec6958c251a011d1648b86d5163e0ef41df85670612272a2b1c7d516ce124469582130e6e2d04300818d17c1084e6238c39189e2d8464e8caf17b621fc1598745191222d464c8563195634041094825872a0e143ab833b067a2ef46e081c90d0a2474128826d1612091a2eec1350bba053c6c942e5897621f43fa88630daa20f417286851202236449242e5897621f441e87f510c61b54694891d10d220940df891b04da225416d86871042371c46b82e5124a1d0465488bd0922293c2c783b309e61cd404b8aef1ba20c3c3bf8063093e12cc61082630691235e46c8924904b1fd425d8c171a6e240458288250c6d0b9649382e5160a235a6e3c14f18b131ae13382c50fea12ec4918391124a23643a9852b09220d641b884f3061d3016092894e9043099c2338868865b12346024327910e2082191c323065a216a191c323064d31a649285af0ef91d464928751169131565bd8736975f247c28787c10df9260e1f1898307bd2e7648e8b7d0faa2e1407a44cb89962d345978ce296eb27f46e343399c160ce25b0cc6b16c12d8e6358b62941f31ac5074a0998d22d8a338c67118a913b62768a088a672e742994b73973a2eba24bc49716e5002e24b800a89bf137c5b94b7189be2dd2390c4df0015135e26b87208e63135c398488189ae2dc22c1c8810b05228644088a08997)) (q (ReplayFast.packedGroup 6 0x99c4b58be1061e049c02c42a5876608ec25b84af096a2674133848b0b7d083e322820f123a249446e88f300aa0a942ac88b107660f346fe85f1099d0a96107891d124a19d415f875d04ee01541d98aef029e0f340398bcd12462b3c2d388f30cc2247446e82a50fea23bc65e886f133a254445c884f04ce15bc3088516841f249402a8277057e1d2449187f511e61d7447787e30eaa13641d9814f00e62b3c6f785a719fe2674096826714f6083a15fc75d124a09dc02a89190e9a0afc47987f5079e15646fe42bf8eba0afc49243cf90fa171c47985f30766272c03988631576169a15fc6611232143c2e3887d0baa108415f88f30fea1d2449183cf076611e4567886c8c2f185c13f476b923e0b1438f472f8b8e1cba3aec91f124a24a447982c511de0ecc5c645e18bc2277a29cc3cd0a71103e69e861c858330e42074217912e085a15fc2c1057e17523a2cca11a7517862f087968e030df4374c2d703791b0e0aa8153064119660dc8928881f19c42074123834a048a2cfc9850b3d18e644b87f88c6f24a43f38cf48c6721cc49145638d86158a2c8c74f0b21107e3fd8b59086221820acc7fb083e115c4844027804e016c344402b9232126c0ac802a8c5711044458c4b10c502e605c80bb130d18a648e8b7b0bea2a2a02cc07300b1188648e8b7d0faa1d7230eccd515b22d822eec7d518c5173e5b382e48b770a7c17f45ad8b5a24722dbc5cb10c501ae0d4804900d516a63148b6712cd169e16b88488a7b24646ec8b6a81d7245c075853d0ac907860f089228b4b247c1b785b68b47168c42388348b231f04570458b98762442153c7c5123d03ee07d82a68b0711b4109457d848e25cc121431788da014c1d983168ac71a34315454b923a33cc63b45178c42086c30f41819232054c22381808a27305448f898488cb24a43a98af6887729cc1f88a0e884f247c24f858500670e640194415840e270a209c2091a0d103e66a8b6107e331cc62743bf8622263418640e5876603921dec2c909350dde48c824f19590d9648f83191c090d4e491874b0ed50cc616b84670e010ca61f08d0085fb1b9c3f08be885db24644438b1e8503005c00a8a7b1b0108664938443023a258c1ed87fb09222f9a10bc88f17f906f616d82c50a9506e64798c50807b144c01e41b58b062d345978574833b09c411e41939bae246a0bcc5c71452246a019c033103905de0448aa0828f1d5c5f38924827b12dc021412f8766246c2c78848808712ec3fa808b0b92051c43e84bb165e002c0bb8b67092e25f404585c71a9a2e9c2e185c909a6246c3438c470fea3494097808b0b861724021867b1249010e04584bb0fea1724021810d0d0e247448d84d304da13f4252826712360ecc5a8812d14f6083a097c86b0d9e1b444e58cb7094a04bc33d8924825f33c408688a1123a2df47048b3704da1f544c78bb30c4e098c1d38d03122e072c2878b4d16de2e146318d3d124a32545f18193060a30fc2b38c830dd61ba43828c2f18ba30e466a8c4f193a319450b8c8919be32645ed857f025e2e946558517194a329c1b38d0109b604f2097c91b04da157c0bc89e91a121eec39c812e828f248c0a385c70fea170c2e48b0519e2134c48d826d131e189c131819d122e170c2e482810a7630fc0c98be3124906762d38924828f247469486cf0e7e249209ec87f0c021cda097c7d30935043646d8b768087022c2e385c30b9212ec597891b0fea249433d8cf103961a1c25d891b011605dc0de8491124a1fdc3fa88530b92170c33d8959054204bc13387e9124e33e40868cf1095e12d42698043033a06d461789270b0a08440a382ed063a046c09e8956836b3014109849f00920ecc187419d8fea022c42985c90b86249433d89590d0e246c0de84910fee0a840978043185e099c2698c6b0426161209ec3db082a2f52097c087025e01e4527412f86a6264c1a7404384ce06f424887f50116214c2e485c3124a19ec4ac82a10fd2249c67c810d0d5a236425784d312361a1c021808b0fea17242e189250cf61a1c13381bd0922214c4ac82a10fd2249c67c810d0502134c1ca836b073e0e4448b850f148e099c109833109e60c3a021c0431a2e34642088ccf14d6105c024834d07760c3c03283290279010e04585c7174e05dc5b384bb165e125c48d87f50b92170c492867b11422cdc5a6896717661a1c6238c750fee320c5ba8d030e0a2dbc13381bd0922214c4ac82a10fd2249c67c810d192a35342698d25033a0de41b88cb7025e0cf404585c7174e05dc5b3887d09762cbc24b891b0fea17242e189250cf6228459b8b4d12ce2ecc3438c4718ea1fdc6418b751a061c145b78267037a1244429895905421fa44938cf9021a32546a684d31a4a0bf41728c39189e2d841098c25036a010c63285bb191233140dc412f994a2844197812f04263092097cc4719aa32746578bdb16ba2a1c5108cfd12422e942628cab13e632644658c891a3a31946878c4f1a1230e439c82e50b1a04bc300419d8116171c5d3817716ce21f425d8b2f092e1fd42e485c3124a19ec4508b37169a259c5d98687188e31d43fb8c8316ea340c3828b6f04ce06f4248885312b20a843f4892719f204342698d2506b227c4411891705fa0b9461c8c4f16c2084c021413d842e16fa097c05117c1010e64a89250002) (ReplayFast.packedGroup 6 0x163a4cac8e30046257a4c9c1a90ceb09c433a498d90fa24a44318ac70b8617f24c4c4b713d50ec61d884b51bd525f65848aac90df13f448448198fd6297238bc4b709762ff238ac5c3135d0ad649487f5056917fe49288dd0e2e1c545aa42b5924a246415a892911b22b1c3a08923072a1d5c2cd8a4d027a247c1628cb2856b12ec15a85fe8c1b288c42187a91a2e34642a1841b10de0e7a2ffc085155917f63aa87530853272c56542b592521fd404282b5124a24a43a088d9118e32a44b78bcd13b2247215ac92502d2059c48c8929056a23c421489270fd6194c5f58a5c8b3724a43a788f10fea10b2214c97d02ca0584700891e856b248c492892902ce05940b08169123234fc25d82b512fa247c0b081651c010ad6493859b11861fac43b8653103229742ff85fd0852127415a860d14c524864848b3d124125f648c887d02d225f43688167125223c459148358f5220d24c1c39f098925f648c8929027a25f4492808512de2f344ec891c92fb2464494816502c2248c2c68395027a29324bccb4116862e8430081b706b91b2e6518d1d1196284c5d4832f19fa157c68586ca917322e40da49739a4a232a4a9c16702d22c8a396c91f0d8e1cb2395cd6f0e550d7e5f489fe86bb0d741af8932924321dc43e888b119d02164928085125217ec3b0486f8e4a21ba20fc2790352011444b841f0341238e4fc8d67093d235e3fd8af68fd332543f448598f52216241ac835098922e653784768673132c53783389087288c42147fd99fa157c3fe8aa510831ea4420486599121fa238ec9df0e3a299c432488194ae0e7a43cc39f0a8521ce511881f0d663422437cba9119633f4552486999fa1ff23f4c7ed19320cbc3f48865943e2f6c3d48ca310b3131468e883488c732dc64a87ed065e287c3d484c5073e232c68e8ca317b6299c3f48ca5194e0d9c64c8361191218042314853865e2f6c50f8ca310871ea468e88418a8620d6465839e876f32ac1db455f8abe2882412c55f1a21207e5ae8a208ffb2d7468847f9993e32c23f6cc9d14291fa664e8cb08fc727f450047218e4225f2005c00b12f91ea66a68920873f35344f94383873e12ec3d483828fc323dc4944633990a1272210c9b30841179631989268b0737f4494410d821a24a20d9c1b3125102b60568928828f051c49444d79a26246a191cdd5064511162c1891a862f0b1418b41f783ee24721e4c983124d06f60de84d6872711141c94131879204c2164c00d0591178613e8b3e89ff1b8427f41bd836a220203dc923013201ec5384085810a24a447985fb124a09e43a488d90fea23bc3f18923177a1d541ca84d9181e0ecc6cd89d1173e18c40de812d10c225ac48c42a58bca24620bbc25102ed05660ac83da810b249448e8bcd12460e5449488dd11e617ec2f089270fea23bc3f1848d177a1d5426c83b300a619b44a88d9b010a18c448f813d0642246413882a4879b225c54e40dd923a238c1e640859246038c04280dd00f21ae23e2c29d0c010ce619c8b4a8f2f0a7442d42bf912e09e41d98053057d18de3828a128b77114c2dd45e18c6e24922efc9df0bbe17823cac045034119b6162866c8533247c1c882988f070b5416c85168ebb245c2ae85c714b1130e6ce84c28c4b2a5461386248ea31fb442c43f194120fc45b14577957e15dc55e4123829a048a36fc04d034119d6022877680d71614035849e8c9f28e44d2451394f6300a158c14f13f20ac45e744638e6e21fc61d8c4f10810ac60c28462841b2e4c1068b90850f008c0108c24850b0a141438512851b0a3415885128c8b006400d8c248c6f24a42fd864e8c4b308c30044cd985e31c44888b62879b18941e684cc85e7247c01b83a1053e27bc4c482f28c23238c2a387508baf24a446c8c3c846708cc492874912510ae63e08dc284670ae449285d70ffa24a42fd8233096e122a119c9250bae0ae402a84b70465122e49488ef0d8e1d5432242338ffa24a446c8637124e17ec02188ef0fea24643ab87550ea612e426c899d046608ec25784b50b1e099c2df83b3091517e643c8c888baf175c2fc825904fa184449241ab966e06aa312c91d11c61892327c8f30ca5175e2eb85fb1251191649488f30fea1f8c28345d7924a022c3308645123a238c4948aed1ab223cc3fa875309b2175c66e4645924a022c330892911e61fd446c87e3177a136432b87d119b2303c2538a7a85730ae449189290e922492321c6af112e20cc1eb85208067247c162831f0065184649488f317c5172e49487f5119a2f8a15cc91f057224a42fd892911e60e4416283b31ae6249419f88ee8573022c33089290bf623cc32b82b908422492032c64b0c9e218202ec06500b9022e321808a8a2f303c24d44c3913a130a210c5cb17c5022e322808b12510cc61d9851714f5022e492808b124e23cc329421b8d8e1b7a045c4210c220154492808b11b20cc41e287fb084a086c29043318c22108422183308c231d7404586c711e60c822f8cc8319a915be00b801515f6323228bc06901a911e619b8782879f15741e744218eba022c48c8bdf12510f3e47b8590841f171c43e88f310c9022e0458928825f0b5c097408b924a022c15c85cb0cf623cc477408b841e24943ae88f304ee0154045858f11b21fd43a484b90ca62ef415289268117246425b808a857f))))) (q (q (q (ReplayFast.packedGroup 6 0x12441388dcd192a14d44c28c4711422d9c26f8aaf09962e9c5ba8a0d12ce2ecc48c813d186231d45398aef1b9e349465b84f509f620a409a86190c2a067c3148b9300c2318c6678a9b0dde282443244f5930a311c4508b6709be2abc2658b75141a259c5d98c3118ea29cc25784b51a4a246c4d283b3058a09c45b78d0919f2249c6d184f518c208446678db30236079c2c0897f0dde2a6c1728b2f0ae916064c28c4711422d9c26f8aaf09962dd45068967176630c463a8a731a4a0ecc5b78d0919f2248c641866d068e32945978a5688d30ecc16282710d3a31ec1be84550eae2c242958103021212444ad8da2886b0ecc234837b12360a2c138805300e611a421a892719f2342458c8195123216041138235124a1fd4152876114362ff4133830f0b0a046c26681ea8b03246c145827100a601cc2348435124e33e46848b19032a246449287f50ec2286c63689b4899b2f240618198886b0b1c21a884888d30a2c1628919123609c434e84d31562014c0398c3715de249c67c8d0916320a2c0ca89250fea21c404b88db00a6245c3b0874f15c6072450d86070c0a367c5fe887b04ce225418787350b0a1df43bd84b308d21eb43d1884f0ada278c28485010cba18ca15cc267136906564508b6709be2abc2658967174e2ecc5ba827116de12ec4788cb718f60b141d98dcf134a293c556839106fa349422a816502c22c244918c81192a28040818925031e13d40ca897f16822cbc6678c3110361602145c91911b6245c48f828b0c06198c3fa88f30eba2ef409e83b30e010a2e1458924854b12442468c2911310a2e6238c2f11422d9c26f8aaf1632132c4b38ba7176631d451e8a0709da246c138891f16de246443e828b054a0a2c48c891f123621f43fa82710da22aec09e869c854b04f46e7869d10a6134c591428b9232247c48b891b10fa1fd46238c2f153222845b384df155e2c642658967174e2ecc63a8a3d140e13b41388b6f00a6342425d88f111da23ac558869d196e34940b2816109a60ecc52789a515de214c433826714020cc453d87831b3e01b45bd82a51666325415c8b8508660c0c48a8b3b0942177c3988c630ae621fc61c8569016a25842668a11190632245338c99051528061d98bc108aa026c60048539236269452783b304e21a740b081651562349465b80531a12311c67c892716ce0b6c36b8acf08aa32544918c81165e126c4bf87050206284427a830b199e063c4298b411402299a4cfcab517c2267a4dac0bf0b0a0c3a420c41b136910265578a99122e351c420840894df1d045f34a63924e248c14f8391128a1e5c4d046ef996e26145048a13065e287c3774a57955e247c4c28b6719c60b9454d8a091426322461a854f143e1ea4262839f119634746518d4b192a326247ac3d1124e1cec58988f4948f2bd448f4a3d89be1c822bcc91f08820b1c14d831911550bce55f8abd122a15e417945bb863e16ea376c5030dda1cfc342427597c6182c34289cb04e9211e6418cf9124e1fa468c884708361c94509832f19f2249c61a893d14632f6c5d48ca319fa20d65118aa51069220624687bb16da2e1a42ccc3914ce313c5ed8c651a462162377c7a9098a3254440461d96f624742ba8c83188e2abc5b382e504aa34f430e8ad10ddd0a1e557828690cb342467c8927194a329c1b3897f0f3a29ac64188648d0709f4302868294430e443cb4a1785ae03b2145ccf917b6328c197892710a618341458a6a81db0ecc385404781da011c24f4a1587661c2a49bc3ad07010a1e12a828681db03b45f7428796ce2a6448b8d01050e0a342598a1d126d28065d3840f13e60b945c2896916f527f630488ee908b34e448a80050a95149e2938d148ae31fd42918571026a106c42280190a9527e61298ae48a4f0a2c48a428796ce34041438645184a339c29349f399aa1874143864519ce318a4f4cde9092227a24f7c0f1126520de246870b16da1eec16c8a79106d16ee01a85ba90b3284c5d4832f10b125a62ba8c931631149e532852690bb247413781bf003e008442e89690a9514960df891f091a14924f5c6211a6127a649381c714f228dc6f349df924e123451849399a2a24e2194c6011a2a0ca22b4ca730876261456b425596ce2a642ba873704aa245a299c569122d088e07a82230a6526d6103814a90b333f442c49b391e23732420c5771b751ff633f8ab689cf33e44938925192a25fc5088a6719320cbc5ed8ba90ff90a261048a8884ab139c144825489e313c46e047f38fce1fca412ccfd104a26cc4da8840938734e42bb8daa936b1e8468e4859904a157e2af885893671e8440f486b922a1cc2411cdf11249206e2ba82e48f2f248c19e88228af723cc47742f38af6206a15accb710a509565b3887f1b760f8208cc927123204744ce8b9716b2315c5858796814724a43a788dd1479021649488dd187901a60428069056a053c62c4069925224742fa8925136a269448e8929124a2f3449188db0fea26cc2fa8bbd072a01a414e867680d3021415a814f04aa24a448e8925179a248c179859b11b61fd44d98ac712a204f425b85f5177a2a444fc8119030a01a413888d31b5e028c5a8886a80d3095452788d300d22e7a4dac9271186194c5bc84bb12a126ce15a89250b361d0c48e8bcd124624a412a84bb15fa071469f49a584e2) (q (ReplayFast.packedGroup 6 0x247413c805300e60d2c493891b00a601643fa805b11e60ecc05f89190b8e0874052891d04f201cc0df874f00b6246c02980650fea23cc02c82c507660e4405f89190b8e0654493829f11b2029448e8279093e339404b81db028a22aa1a5c9271236014c02c87f500b623cc1d980bf1232171c10e82c50722065424680a5123a127c61082b9845603b210ec2c5063e363438f41db8b8e1074315870f0f561dea0cacbe1083a2b3205fc0a5123a01641c8892711b20ecc162806500b6246c02981950b7602fa0cac2c511e61fd448b89190c7a29f433185c70a1e21f453f813d070e20f437586d5043a306c5de41378b0a127c09b8da2828b1fd446c874f1be624740df88f30b0a049c610822919fe1b9c3728b9480b701943fa8d2500b2261448d80a5123a09e43ea88a116ce137c7048b7d00a62abc6848c4719f2249c51e8ba717660e9c68182c51b8e0ecc52789191632025c04984cb032a249464a8b6f11b22e345c28c631a7a15a415c88a116ce137c0528e09147a2e9c5d983a71a06311c48e87d516fa2abc48d8dc71632132c5b78b8518c634f42b48059058a0ecc5278925171a236464a892719f23424032819500a61a240498097123206fc3fa8d2504f212341c888ef17ce016c00d8db3082a333c0a28a9b03b6320c4bf876706961e045d886ef0efa13ec3d589990e2d016e16283b3124a2e343fa839117ce2abc2658b6f170a318c46c8a4f012e34944c280531a12311c54c89170b0a318418784fb04ce1dec3bf8bfd106620a43b3845f0f560f5c641891518f6335425f813d08c6207402d8cce8573248c6408cd505720b141d98b8d11b2051447742b99536322464c82b9003636cc66781da857324944bf8c9514ce352c1628d251a121614630830f09f6099c3bd877f17fa1e3c3d58a6b196e1b2a0edca9911422d9c26f8e09147a2ecc1d38d03188e24743ea8b7d155e132c5b78b8518c634f42b48c3118722a6c1f887ed122e322464c87f90a9e287c3d484c5073e232c68e8ca31a9634d44e1893b097e27aa0a2c7f5027a11a45f88c42817f093c4938453023a06fc14f848d1146325c1ed8cdb1a850196052891d13c2246c052891d124e042c233805908820b1c13c805312320ecc6e78d7d0dc600fc18f8923053e12341c8889d009e127c08d80bf00c9013e491804f06760262032c649124d016648d8059029e246c0a2805911e62a640528c2f123e247413c80530fea278459789bb02c62c6c623891d0faa2df45b38aaf114206ac5b78b85152615d439b8d471872313c26f8e09147a281c5ce84ed18ea15a41d98d2504f2342467c89270b1e142c4928c95184a12bc25a8c6507e21fb40ed86d106f61d84089806483b732dc432832f14ce2f6c6518a23106a1ea467e84c517520e7c64c88cb191634746808d17082203cc2a941419246050449341638fea23cc43e86bf0dd20afa02cc145123e029448e891b122e2464331805909a61fd4479863d10fa1d7408f83b3027a1ba405f8a7f107a1b54342837d0eae1a4205fc3b304f2014c49384310846362c0b18c67124501660a28919123e246c052891d04f2014c3fa88f310fa171c41083b30dd20c3c5f080bf00b10516052891d1236371c052891d037e247c48d8053122e246415c84d302ce05840b287f510fa310c1d98a4f027a1e0c28b818303360df43448a0111c2094c1258b83021203fc2388461028a0e6c08f83ab03b6117422c42b99232247c48d82a5827a2ab2064c4bb155902961d980c9014a23cc49281b91246180c3fa88db177a1d84336428b876619b2052c91b0516053c48d8271123e246c14580c911e60ecc1528d59092206e430188db0fea2ef4576805300e60ae449289230fea249c08e87530eaa13644ce826712d602fc595849f17362f842f283dd05aa0b6404080a48573246c029807305160324479891f054a1fd4301888905721734210892485732c8c20e82db017e2cac5f0849e854b2bb46de89248283050414e8358850f23f44c880d684ab0b6c5f040c98516236c48d8271049e053c12a87f5050e249c48d828b04aa1fd408e8453029e093c0c4802904e2014c47888d3054a0ecc0e381c514f201cc31d82951a8203241ed42878766374c1238ac30976072421a425592360a2c0a7824f04e22e9c46d891f185e095448d828b049e234c0e487611249095665b8c591ba6373c123813d09761fd40e48b1b120224946418c4716f62d9c55784cb16de2e1445084df12ce2ecc63a89f3147a154427687051a4a246c1458a931a1233e4597857504aa0a1c30e82e51876258464588471a2d0a2e46d828b0572180c27a82b90c061d8449244f587661fd447981b9086b2ef433689228573249448d88db05161fd44938cf91a122c640ca8435134a293c23482b9046a089c25784b5123204f404b8dcf1a4a0ecc1628ba700a62abc5b38b8d0a6a32a4248858109f61dfc64a85df04ce0c3c27a85848bbf26146238a991142137c2658b75141a259c5d98c3118ea29cc65b88db1a1233e4493891710521b043e186190c2a117c5bd8629172624546318731153621fc50488651a621bbc6458d1714d61e3c4234581858a368c63084f5842236b215cc28b123626941d982c504e2014c15c8925124e246c1458435058a0ecc4d28a4f11b61fd467c8d09163206542348b8d1952) (ReplayFast.packedGroup 6 0x68c532873082630534098406b80d624a206cc91f0a1e2912035c91b00d6007423680d9029e35fa06cc06b0c8a006c00c8c2f153222845b38a3d09be246c5578d390672259c5038d65188e2dbc493801d0e7201241d98aef00c6191c3c18b7b170a2474001804b124a11b418684fb0e82293c04b8a7b0b2e1dfc3c58b3b01ea31d453985af094a0b5c692891f0a3209c419882db12fe32546da89170f921acc67c89191632113447f8bd1097e2e9c10582630ec60b9465b8afd190202ba035c9290096246c48f81bb029e24644b7816502ce05a400e8a4f00a60a041d980d9161229e403680431232245c48f87c90dae367c03580ee8377249448d89270376012c00e8223122e247c48c850f10fa0882111c24f023a23cc39c846d149e269402983b304e2238c5f0878314f60cc448e859700ce180c49f81e4844311b44d28053076609c42228223093e095452141bb9236249c00e873904e206ec1d9805300e611b402d88e306622f820ddc919123e246c5568dcf0085068e5b38a99036a2dbc5c28c2f123e245c0788c650e620a34293404f8806112c23f404b803a246c236804f0092012c18f80611246249c14f83910f2e2c2439c851280c30abc1618310809724a448d804f124e248c00e806100960074493891b009e068c48b406192321eec246873900c1068e48f89230f7611b439c81a3110208dc1148b090c7a020464741a38a1e198c43e85c7037601242468513038e2db4040863d023e079411085be80c322045b685128097320c0278645188e2a644508b67147a30bc5d38551141a1c14493801d12361ce448f804908da1acc67c84df155e0ecc6e78d3904e20ce45778d25192a2dbc4b3806300c22ecc18783bf18ea0b6c198878314f6335402d8b7b094a1fb448c8b19170a1cc443e80f1191232643fc81a312363494138804f003a11b449386b319f207ac37c804a8347082c65b895304e2068c37c87e8841709c46e7837b155a05a412d4187849e053c0c341eb897623c415a40af881e216202bc927052e220a027c923124e015c14f891b00a6123400e873904e20c5c14082c507220ecc3238797009e2c8417588f480af246c13880af1246246c00e892911e60ecc140891f00a6249c48b89a5044e082c31e811f00ae08dc11482611611015e49380530766089c39c848d08da0ab411c822b03d630b40408a7b17c2015a156c91901da1ba43fd8445161909860408c2c844f1ce4246846d11020ab2057c91b00a6249c491848d003a11b448b8271015e0a041d9858f04c20ba4113823516120204066849f053a2f841b6879685d3246c1388927003a1ce42c783b300a6248c246846d055a245c493891b003a248c494891f1b9e02bc130804312310ab65b688e3050f29ec5f042618e720ecc138891f00a611b40768bf9106e2ab45678331067a24640b48dc310fa143c6cf86fd0baa358c11140af922e246c00e89231252247c6e78271124e014c23683b304c2163c1bd80af17c21fec156816911020a1a156c445093d0a1e6218918815f014c1388073124e123423680af1232053c4ca40af923e249c039873b151a1f043688bd1175e0a84057822284c3373c1388281155a05a40b28b0914f2129412dc91f122e25b40c1891904c6310c6088a58844701cc156849e8417245c48c86630eb908060e489170f921bb460f41cf91221cba0decb67163206d45b78919037a12fc0e741f199f21fb41978d09124e21946448a67193228c20edcb2f07c1073e6318b0116ce0b9463186350c49065643e87151885058e55683b3159e2aea0a2cc2f123e311c6528ca706ce0d843ce8328826f247c367863e81e3311c5b98a97056503be48f891910fa2ccc29e40bf8e6e1022052cd171a321044667841701de27ba01acb67155e132c5b78b85153200d46318b73000a339c69c873080d715cc05a401d803a24a2032c33916dd01665b3805880b7093c46940599a76088a01ac4cb16de2a6448b8b8518c62dcc106886a803b24941d98059058a019402d88f30fea246c052891d04f2014c49388d9017e248c3a08df3043a051408e8453050e04dc001801b003a06a418f803518c20c3c03584fb04ce11c423080ef01e220cc414813507ae16bc3bf80970402082c60e8b4f03e2058c40e41458766246c052891d04f2014c0398059017e029448d80530766248c3a088d9058a1fd448e8279028a000c00d831f18c20c3c27d8267106620a41eb85af0efe025c06a4145817e32044508b6709be02947048a3d155e2c642658b6f173a0e9c6818705124625fc02c8985188e246c029806500b60ecc48c8195186231d466a8a1311e6349448e82791a1233e44938ccf192a299c2a78a1f039e246c16289170cc606542e387f5124e23643a08df311e624742ae87bd03b612cc08d820719ca307c04b850918d213ec0a28312839f32dc5ed8ca31a3a232c358839f098904de4938453023a0ecc162891d04f2014c09b81a5040e049c42f8c210296073c12d896b04c2343441984fb0e6a0c4c2388ae4826f249c24f8137143108760e488ee83b70b14493891718c2127c2c2813709f6001414d8be104ce1074419882907b60be41eb803d0a6611ca0cac2c50fea29f443e813d15b60c3c1748380817f016416280a5123a249c05f819508a614920cac0a5123a06fc1d9891b014a))) (q (ReplayFast.packedGroup 6 0x2482098cba716fa00d461c891d037e1f5448d8271155e00a400e8b671532245c199884518ca1cc463e4119803a246c48c8dcf1555017602e8674820f170c2f040ef924612ec06488f102ca05842b780b50935036649286111b6102de1388246816b248c14f8a2080ab00740148055016e02d436386390ab6311437b8275124902d648d8029016a249c1668989124a246c01480b502a203bc3fd8a6300aa02dc49389d5123a03644d084a502a6114c08e8589003a070c48b874111b204846f989010ab20804104885b053637c410c40ef923602d40a98029124e114c08e80d90b1200740a88a63016e015448b8897124a1fd4493874111b2190c06f85231be604d4540888d083237c4464841b1aba09c425684a10a9613fc5b240d9803a2f7c02a40b791e6015205ac055003a2f7c48c40af8c161d5429a408f872216341c2406b83ba077c1e44067949e0ecc22a4057924a0e442c6898b113a2f9404b8bcb1239015648d8271005200744938055023a114c127814f0312012c6e38dd3048e2c9c0bf8451123a12ec0e48dcd0fea0bbc46d8bc50eae12e40a08d9880ab246c00e89190097373c02186c7112e1fd402a4029925200a4492403b80ce02ba014c01d00d600ec014891f0d5223cc363850711e609f412c860b17c500a6035891f003a00ec02580291236248c05a808f123a227413c8927026204cc24688f3049e053c11c890700ae1b1c44b820e80af015c3fd8a370232013467d408f816a248c035891f003a246c025803b0052249c246811d0d8e1ce4138824f16da053c11c808f016e23cc36389270ff6265c46b846505621d5414e84d902b102de02b820f04ce24b4497895e80af249c246811d011e28ec4af80570252069436f849a816b02d4025891b0a16247205ac03b00d623cc48f801d0c06122a025c06b1232247c5ef801c807724a4492806b122e00740258029124e02d422183c50076278448e403b923e1aa43a088f300762bdc27880b710962a9c5ff40b5922e247c02587c900d6007448c850f0cc61b1c479844d0e5a03642e3887d0a7a16941d283c1016a0cdc43687090e0e196a025c929124a248c01480ef1236249c025833d0e72052a025c917124e246c014806b01de04744918d9d003a247c025806b003a2f7c48f404b82a6110c57483c5091a2a041c983cf0806041c1d7893309620ed4025414b8fe22622077c06b123e24645ef801c817f30744e28bd480d724a4492806b12361d0405f8dd300b612ec6e640bf817e0074035891f123609c448c8043123e246443e89170d8e0364396850f0e821f2434e814b09a6247435a81bf0e0e1c246cf80ef07ce0e9423c80b48297237448f86c712320364394887d0f92143c34087410d3a134c35a889b0e0e1c243c380ef0cde19a46cf8935039222da05fcdcf123501ae494806b124e248c246802912361ce448f801d097602fc6e7891a817f1a1c44b87f512322e5c08e814f049e2db462b8377145a0a7414b849f0936021c4fb81e300ea1d7a035c9291236247c00e806b1b9e246a035c8970d8e1fd402ac0551ba62462014c929123e007448d8029112e1b1c3fa806b017e052c49288f3123e1b1c2ad81c30d0a122a0a5c029003a247c363889712361fd403580bf041e23cc48c86390d862e5c2ad8923124a249c246811d04f21fd446c852101be19ec09a821d051203dc5da81a90f2903de08e81a5108102fe6e38055123101ae014801d123e1b1c44b891b122e247403580bf11e6156c31c8b99124901ae48e8029003a247c03588f30c06122c49240bf8fea015448c805b1ba607245e2406b923600a43fa801d123e1b1c44b892700aa246408e8dd3049e053c25d867d030a06a40d28925003a00a444b891f0fea2e5c48d89271246123406f8bb5134901565fe887d019205a435a4029924a245c48d8dcf123e0074035874111b202fc0a58919124e00a4294827903861f2402a891b1b9e00a413e82590c162f8a02ac1af0c121a1436484a30a0603dc0d187f50a42190c27f8a39026a12842d78055032614fc2128768835f1d0447741a38986249a0a5c91b123e00745ef8dce82431a142dc40bf9236373c014806b123a180c46d87f5120101ae03589e1124a12dc48d8dcf003a01ac0148153123a180c4918d9d04e2188c25185ca80d7246c6e7891f003a2f7c48c40678aea2d9c0da8b6f170a02fa025c15304e2188c16f870a8053246c4798dce803b24a448d801d00d6019c0258927023a053c229824f031209c401489250e8227a4111824680cf2494493801d1236012c0dd81a3132e1fec0358741058a11b452789a500a60f441d98c13012e048432384fb07f20fd408d831d0636019c25a84af042229540a58491035e153425488d90efd019e03582c5003a0f441d9891b08da249c02581bb03460f1c4d281210966304c1fa84fb00a6191c527809704e21fec48b89190e820e8c13d806711ae237444c846908de1dfc3bd8c690f5a367c3b282d083470ecc1054067863e0c6448e826d037e04cc42d8c7703fe124c0d189870492019c584420b92360074035804b0376082a110c58d0cd9082e2368741058a26941e8812112ea124457141bb80d6007448d88f109760b1402983b3182631ec32382e705c60fec1f789628347092c4fc414d988e30bc01a8c39189e2abc5b38a990566) (q (ReplayFast.packedGroup 6 0x249c0128453023a002402a801d1236010449286af11b201cc3a08df300f22474479827908de037c290813501ee01ec057804502aa13642c4876d1b1e152a03dc927123a03dc13c81810a960a6c20c821880f3249448d801d005201540048025004e06e4039c8d902a21fec4938453023a248c531848d053e0f6c47980df0a4201cc20d8419026a247413c876b12460e4414f848d1046152c04c8757043901ce46d88cd08ca02bc6db4041804e002402a8029003a246c020892511e601ca020c92711e60102022c9fd1999009e00e802500522514491891b001223cc0224025923600740048919004a009c49280738e8223bc68d803e80d718b44a140458fea249446c8045124e0b140b384b70871011668d8900804f009448d82710012249c02a89190052007405a802700820f1c51b8b09009a0aea013c92300520e4449380b5053e123401280091232015400e891b004e1ce457d80450052249c00e8009004a1fd43df4045948e233c043858d069e027403c875e8083010449288d90e9e2d2404b8a4e8083010449288d90ff61efc4918391053e123427580af008a12dc50b40459a36085c5de88cd01320d5c1bf891d093e08e41158c2080830b6c1668c4513620c8201ac04d00e5009e01382db059a171c1904027924e249446c892307220a7c0138391124e0a7c24682710882326c4b187f5148e0ee444b813f15ee33c42568570804f346c2e387f5177a2482012c8f3001300a400e891b124e09c4004824f029e374c0a88dc7048e29e448e81c9038a0a545e28151124e0474229814f049e0624491848d128a16341c883db0ff602646f889248013249c035891b006a0104004801d123200a444b87f50e2e0b6c37086db1a5224943a088d911de2b8c2488025060e27243884025911e13f41e182fb1566102c013891d026606fc138892707ee0f1c2d681ff025628dc5848c5f004a075c50c854a804f0ecc48e8133037e249c39c827112ea258c4a082950a9601140138a25164101ae48d8dcf006a0104004801d1232225c3fa8717124a1d0429188ef0786085c18389c90e2101760e481bf0b81015e2c68391071100d649380410012245c48d801d1232373c556816500522aac3fa889717fa0b6c138851f1b9a367c0c1824b04a6015c6758131124a134c17d8a6f006a12445848a37052a0f9202bc92511b20074014891915561fd444b8bfd05b6148c32183b3124a1abc48b894707462ef41e182170a760cd418482d10b5d002601482c5123612ec478892700ba03240b28009146e019a01ac91b00cd002601482c500f6007444b805d008223c448d80c9005224943a084d3097609c44938ceb0012124424184891bd22bf4125813112c62c3c22786e10db60ed43fe8273092a2472004c02911e212ec675807b00ba246c1388927001223c425d88e11236007401489190082032402e807b00d625d447884bb19d6249446c86af112e2a644508b67147a01546188ba70aa2137c58c81b512ce2ecc276892700ae320438286b302ce349465b84d313ba09c45578917072e0da404081bf16f600d461c82c109ce3224077811f03a2041c5c880f3124a1abc44b8457161e20fc4e6871081e7258c20385a315462b4c199810c81df09c45d38aaf124e2d9c1ee83df01de112c173840704ae085462d8aa301e60432040c92511b21d044ee88eb11da12ec48c892715fa367c12580ef023e041c040888b12c60fb45364081924a2464170883f09d2151c3d381d90b5d01ae4788165124a2364357874109a6059c4ee84bb04e2249c5ab806b1392025c49286af07de0ffc20083c912c607dc08f8457139a0202035c9e7161229e40358afc801324740df813315fa092c00481d703fe124c24a83ed02310026493840507ba0f7c22783eb07da0022098c3eb07da00245284119889e258a004c3b50011043626a8c6481df08941ef846b07da0022040c107107d01ee01482c5123623c40648165124e00a414a8a7915fa2c2449288d9003a1abc02084bb00ba1d04035806d149d01ae67582530496249c4a38b57076a378c528806a80af24940b08165091a0a7c2b7858d07222c2402b80810f21017602088f1123603240b0802902ca24944bf8c9502ce349465b891913ba23ac47684bb153222845b38a3d00aa30c45d3855109be2c640da8967176613b4557801d19f2249c48b8d0901be225c46c864305e606f461c867108762844197805d0b1a0e44526405d99020b045338bdb194607ac3068d171932232420d841919120ccc4db8c6503b62442020c029003a249c05a891b00aa24646e7827100ba010451b83fd07e6059402684f68083249c39c889701de1fd45fe82db124a1abc4918391016a0a7c24689750082225c3fa8bfd0db61b8416d810d0cfe1d5c0a04041923a01040b284d31612163403d82fb051d017608c8029003a225c48d80551232373c49380ef0fea2ff416d86db0dc2249446c8cb7192a34944508b67147a30c45d3855109be2c640da8967176613b4641870504e2148c321813500ba19fc2e5405d923a2df40df8035058207c40988ce5012e0ecc3888b8d0d41010648e8133037e249c491848d12ea1ce449288d907220a7c1388c5f00ba07740eb834f06a22ee43ab858d012e1dfc02084db0a9501760df8927091a25d414f828900ba2c1a0a0c75509fa) (ReplayFast.packedGroup 6 0x24a43a788dd0976369c0514059925223c43f58534807700a4494800900b200ec01481c5038e29ec25d80ec80b3248c3a08041918237a201dc029125206fc48e88dd039200243f585350eaa1d4c4598923177a247c43a8cb71236071c0e28a7b007609c40b183b300a608d425784b5070a0e2c02084fd0bfa20843954041923609c44508b67147a30bc5d3855109be2cbc45c8967176613b401481c9037e247449480091166320c38288dd0fd614d46ca892316f62dbc5c2891916362a4c2ba87370b9e0b0403d804101de247a020c0f11912010448d805316ce2b043bb8c13034e325437c840d0129010668487a1192a025201dcdcf123500a6492891f008200a401d89170116246c4948029123e245c01d80410bf623cc48e83b300a6016411987f5147202fc4ce80ad094e037a045c91b125217ec33088f30766014c07589291236016446e85fb11e6133c057846509b209c4534899d012e099c0c9813503ea187c30d860f011628e430986171bf903ae4588803100217cc24e84d91472022c32b40598bf623cc48c874d0b8e21f441e87d100b2197c3aa853880b317ec47989190e9a197c4e5808b0c9d00ee4948041005223cc48f80090fd621d405a803b0da203dc4928d490da500ee4928929008203ac3018c2f11422d9c51e84df12362cbc45c8967140e2dbc65b891f005200243f588f310ea02d46928917116611946f28d690b06133c64188e909b2131c2db82670436311c1d9805304e21c3c0898a93032604d425e827f16362054404857519ee34643918059026604a42768b7b192a1c946a987050075044e48c85930c7903ae4928929008200a447980090fd603ac2678491122e04ac48e891b123e21d405a83b3027e053c20988ef026210843aa88e9145e044a09fc05310ea1fac47989190c7a255466986e915b6047c56782b9061e255c25a84af064503ae0208009005224a4479891f0fd621d405a86850c961d42039c7f3125100a60208029125201cc2fd8761124901ce0208029001201cc6b5892480e7002416b891b122e0104014892911ee247c48e807302a60ecc13c89250e9e04341e78d8712462124248841280e7247400482d71236245c02080290aba247c3e089190cc62cd41b783b300a6249448d82791232198c48f850f12521f041e789ab00e500a602080eb005204fc49489250e8223644798342827f0b5c1d98923026f12dc385412b923e24a449187c90e8204ac34c88c106a604da075c4b701d504de43a89ed068218243bc89cb0bc60f2a086c92911b21f9c46087410e2503ae492804112521fd450b892311821d0446c8712817f28e42104085904e1dea022c253017d01064928917010a002407589190082043448f87c1110e24a43a78045026e27ec47886d10fd6099c48d8abb1596084c1388053033a155c1d9837b0f6e163c4cf8732826f373c48d410d923e221c346890a8097275c28a4045922e03ac48c80850012247c4948041008a158c36288f10fd616442ab8aca808b373c48d4041808224740228a5f1235011649480eb123e2464021891b122e24a4042800901d624940228041123a33bc0b0819a808b1fac48f8919110e143c49180450f921d0446086990eea164c2e1832707d213a2020c929123e03ac48c80410096246a020c925010a03ac0048919122e010425b8a17027d0106494891f01d624640218040812b311c617891f193202045ed857f012a2ea40438ca5194e0d9c26d87990f3a25e4272893880cb2c2459440419236245c042800901d62464492813f01da0b6448f8c95174e30bc54c88a116ce28f42a884df163206d44b38bb309da04dc64187051a4a311c63a8cb704e206746cf816109a60bb40cd858d16662abc5bd8041165e01940a68695102e01ec644891519ee0cbc086412b924623043b9410d993233dc086812b028a2ea209bc91f110e143c49487c90e82230434c81370a5e1ff209fc929124601143a088c10c0a2ada095c081025503ae02d891a812b34cc42184bb0abd0216042859b1249021604287f51251021604284b71252247c04a805b123502560218918810b0214492891b1252247c07589171232143c3358a4f19de0ecc04a816902c22bbc5fc8a7b1666248c5dd86730a821dc2075c91b1b8e021648e813f123e246443e89170a1e19ac49485f5124a021449188dd123629840ce83b3159e26340b4816502c22ccc2c6838308660c0c57780eb094104fe48d814f033904c63a98dc482572f6c41241199252247449388c30bea133c492410d99ee249c645808119322f6c4128ba91992021a083c271161208f207bc7ef0b6d03ce0a7899281df1b1c29840df8f060afa05ac5cd0daa218a043c93d0b6902066a287f880f732543f6407992ba0d546b0835080cb2d9c54c891719aa27cc1468b85122a0192039c91b123e24644438b450b4e134c2ed83e70bee0c0467440558b26041a022c91f12461e2434c87c911820d4c4e54041923e1b5c6e18a3e80130024494402790fa0f32012c283042d00764798d1b11dd0026014801d1236249c0048025023a114c01387fb0082277c4cb83c7124623cc0a88a37094a01140208027004a00a400489df124623cc3fd8603120223744924045923a09e409988df012a24942cc89c70e8224046f9860907b6223c14d841f10b5010601387fb0052)))) (q (q (ReplayFast.packedGroup 6 0x253a0a9c041001200bc05f8925011e24a4478887712361b444a982a48233202c0d340eb80822474004802f017e249448d808f1b8d02fe4948919124a247448d8279005e011402080090fca00a4478874f11b2087405f805301d62f9c6a48d5f09222fa46978413076604640938ac912d6055443041198b0a0b14630830f09f6099c419880512ed03ae48d89191b8e247205fc91d008200bc492891b00121b740578dc6811f21dc49488f10fca27046a48d5f0dca0d7a043ca67010225fc0b140658232020464c84c0805f011448d8041123a00243f28029072200bc43b892904f20b1402983b3004a019435f8adb17c20c3c18f808711e60ecc3f281bf057208ec1c28b511b7e051a043c04500520e4463d4065808200240228029072200bc49482c5004a311c1d98985192a249448e889d196e246c3ea88a116ce137c7048b7d147a2e9c6e381bf01da0e145d984f9163212ec09e84af096a0cec68181b5055230c459780651496320c63a81cb1a12318c66a8123152e0bc40408c9917b615fc0998087175234c4652836712f21882012c3b3124a236443b87e5112e03b41c284bb0cfa16745de80250dc21c442e183070d7500be014891b123a010400487e51232371c0178875058a24a447980b5076624940988685171a00ea017c91d037e0ecc48d805300520b14020891d1232371c49488f302a209e402280090fca0a2c0478147025a12444b58413005e03ac16281a30a9502be49488f30fca236405788970c7225dc2ad85070cf606cc4068958805f246c0298029058a24746e388f304f201141c881a913020c7c3e6894b16b20a4c26b802e808b010400489231252011447882a9124901164918917008a1f24494804100121a64460835302fe246405f80410012248c0228929122e1a64460817f12320ecc01482c50086054c48e891b04f221d455681bf178205a43ab8d9f0f8e24940c08b33069105fe48e891b124601040048dc7021a249205fc8f30b8e02fa022c92300820024022892911e20aa4492404f863e247413c85850a9607f409a88e51059011602089230012011425d82a912490116618892300820024022810d1249011648e891b008200244918929118232dc4508b6709be382451e8a0719021f545be8029122e2e9c6e38bb312322c6427681b51496249464a8c6312fe1d04160863714ce1a5c5ed857f058a0ecc02783a3165e22fc4b482690c42066c64c8ba9031205fc0228d0883572cbc0a54041924a166c4928041005224a43a488f30bf61fd446c8923177a0a2a0d1c5850531061e53381a280f70cbc0c34041924a166c4928041005224a43fa807b097610b419f828a80f70104014839118f500963f2802500f5068e1978bdb034905064938cf70f42207c43481a2827f2ea42bf81339a66288c09984c5073e04fc5d181408337162c2fc40418082166c4924041925224944918741118e1fd446c8ca900520b1448b819b0cd6246c2a08067076626f457783a30f1a175c0c088bd0392355c0838001188214040208565057a1c64427419b924624945e6891b1232371c48e4189924e33dc3d0819a82ff05fc6998cf914461e840c441a7924e33dc3d081a59946207c0d1c133027e260a0ceca6717b63204491819d19460bc44398c9902662ea42a1890f02820e7a0cec645050a06720bfc86910e604cc2a1817f073d06763cf890d030f299c50f8bdb0266328c0c3419b903e21a40c4c133030f04fc43c418192521fd447688d50a5505fe09f81410d663424487416399060bc20acc16914ba24620a9c8eb0d5504a664a8128814b11ec24380a4803b0074494414d925209ac341414b914222e448d41459236382c0d541419a3e25ca09fcd1d12e504ce69287a8825729cc3f64129941e1fb2091c7050fd904865398a108233319464540398072245a002c0051235044e090892881ef15e428640c991e60322079c187123102be057892881e329bc49440ef802215ba075c1231235037e25d84b88083010448b40dd925222d4468852a817f1d440898db8815b24642848d90800b24740df826d02660012017c89d005d00160028c7716be025c21740a58b621ee43db409580322172027c2c5071a24da022c91d04de00a448d846d062e014c09983b1037e090c022831d0362013c2a54061923a09bc48d8b290fa611b4029813302c201842d6849a80cb019448d407b90ee21ba020c50112c900ee2bd8928805300a40df891d008200ec5e68924808302540148239005206fc04a89290082247c07583b3012a12d42578c831532228448d8b2f11722dc43908c2f174e15442d48bb309da1c1401d891d16f6014c0148929097608d411780411a4a248c0e4891f122e2a4c05f8cb7015a24943298cf901ba123409e8b1b0aea32845bf8c39058201ec1978aaf134a2bbc05280df1a121fa464489610a362afc2bb8573192a1c72075c0431231037e48d8053088a03cc15d895e817f00ec2cd8924815b24a401d89270fd60462051ca7b01d902564918029124a025407682d905aa29e204ac59b0075010625b804105ae03b44914041924a166c01dc925001200ec02080951ad6247204ac1bf005101060148009007608e4020404b9252012c29a4041876607140e38a7b125203b436c8041124500ee0148929037e247446e8009039200ec3a780588117) (q (ReplayFast.packedGroup 6 0x50c05580cb014e01540cf822f1a7e1d8449240ab838a072424880df0b7a34fa02ac1c50fd608d40a789191a7e015443b89af136502a648d808704a202240a1892701de046c2468325019603ec05381c9038e1fd4054891b00a2059413881a0815329e414b81cd07b602a422b8271033e08d40b489a90bde23c40a8891e80d301a448d40a7818602ac0f140698c06050c03488f701d6009405382670fea2ef448087db0a6e1d643ad84d909de36a44ce82fd123e203c6ff40a781d60094128805300d2051c07581430c0623dc05380250112032c0738b3112de0662073c0ab01cd054604480cd14f22ef44808c4881cf051c06180e703c5051e043804081d7119c0b38212814f123423a4069876601a4336875715d901a630188f3028e00941ca8143123e0544034875715d901a652682db004a01a412880890046007c00d80eb05b60094034808900a6046c24680cd03c6030c0538231066103ae49387eb1982334c51582671232045c0758bd703c5029e01280690236033406580a716620614133867c82a3051c012806901120e5447983b30c0635c41c08757091e094411c80cc828f0ecc16b813681cf123466b8a2a8197032c073414391ba249209fc8dd1249036622b887510ee35b406c4135923e30c44c284d1141904ce53c8b39093504a6579891a824706fc4c740f3806206a40794119810e248c0f08a49052e29e2083c923052e078207cc4b705be0b7421b8d2c81cf039c0f140ef838a332a076c8f313d903ae5ac8cc681b3247c48c82f70b0a045c456817103d9033e0678d7680130104004406183aa09340304041804a03644918041096e0092020c04102ce246a06cc0250052036416684b70a3a03bc0758b8f123503ae49485fb0052036401289250b0e0cfc01d40d98b36249205fc4b701d902b64428186812b1d04492408780d2246a042c91f073200dc1628cc280f734240ce406b910a01ea032c74f00c9019e49287d70f2501963ab8a5a80c3050c499404f8f822f42022c9290e9e031406c4041925224943fa8bed0bad00f66318d8500c1002e24b800a805f053c0ac4025804a00a41624025805e01040048029008a24a401288f1124a1d84303860512362c9c43b804e804b246c4928029007a0e4465b8929008a36cc017804100121f944508b6709be28f41388b2710ee009464a8985076603b4029828b188e2e3425d8043010a0cec19e814715da33c40d582a9165e01946188b0909222e9c0f381cb12ce320c503844517660d1c0308a0d1a123294043403d92520114259802f00820024014891712461964460892505522aa43a08697007a12ec47588ed039218141d98bc10746165448d850904e2374c6ab8d9f1716176c2f4806b00ce0a8c08382bd020626644824087881e2a5c09182f119321fe46a5813e810b03e406580ab02d236a40cc406581ce030c0cc819f02d236a2027c52d17d2254c1338212808b00bc02080090fca00a4022806510ee246c138892911b62aac4788055135e2b9c02c80531436181c5fe83b312a627fc1338999009e13dc27d8135140a201c41540818cf20c3a032c045005e010400480651ad62492032c919008a093c492891b04e2053c3b081c9048d01863a28060808b011449440618bba31545b9404580520184492802f00820024022805510ee236c3f280290e8223045a38ca91bd22aa430383b31782246c6ab883f00ce2694083810318c101864918391190624940208009008a21dc01788db196e1f944508b6709be32544c283b301da0a2c0128b8d0976010c19d833d028e2ef46238d6917ea06ac48d8c311612181c5d3805b12ce2dd41388641176628341318c7519aa04ac03084fd0d5a013c68488390e4a299c5ed857f034e202c4098b5b0f85018648d805304e20ecc02080090fca00a448b859d1b5226645a88735061e16fc09a84010b0a02b4519882c809f246c0298c1308022b02023c0ef0a3a25f2022c925007a248c48c802f008200243f28029049e011425d891b008e0cfc14540479ad22fd44694045805203bc48d8151095500f648c802f11b6010400487e50e8223045a38ca91ba6246a017c029007a00bc05f89291556010400489250ec2072446c874f123a246c13c87e50052339442f8097008a34244a68b29165a2bac1dd8084808b00bc05f89291556311c020891d0faa22845b384df1c122df40048b2f0296292c07a8925011e2e9c6318d3d0052261447882a9190633540a98c31152e0bc40408a3d074e340c094891b192a03ac58c85751b66188469880650afe24ec64c812700361f943a78be709221d840e4887704f2245c0d38133184220541db82631b56142417085d109a617ac0cf403d858a054c48d802f017e24a455589250ec2072401e802908da02542c2815500c100f66848c95005e02fc4948aab188e010448e87d511422d9c26f8e0916fa0024597814b149603d4492808f174e318c69e8029130a23c41548c8319aa28f41d38d03024630c454b808705e2326401e8267123600bc05f89291556014c02080090fca2494478874f17ce1d840e4802907661cd41878be1063e161452980951a96013c2bf8118807b249401787610082002405f8877125223c42968305122e155c48e87e515d62ff448d8279008a00a41c883b30f4a15b438d8567007a0a9c023415587fe) (ReplayFast.packedGroup 6 0x4fc00e85c30b92195429a81c9030101664948005004a00740a38251152624643f58097124602241ca80a10b92170c0918655123a04fc0cb806700b2124425a84af06f2072407583548143249400e8a931232001443b89290fd6218c3d786e5137205546e0810f1239025e494801d11821d1c5af8ae6803b0074492403980721bfa02ec929039206fc48080358286247200ec929000a009465b814716862d040db8ba1012e1fec050801d006a0b24053805d01620b141cc8251011212344c380ef044226a42c683ad0f96080c2a640b199021d040588147012e1fec4948005004a028401a82c9014e01745498919008621f43fd8929004a2bcc2e380df016a1a1447740b181620094623813518620b144c287fb1b6a36cc5298b2f028e2d9c24b8a931232020c03e86010c4a333c51b83650c6a342464a83d519f202b40a58cd512ce31d45d980f5174e292c57b8b7c8163051c3fd8929000a009416480a700ba09443a082c51b662b8c24881e507b20f4c4a489a50b09029e1288923026e380201ac0970ff624a4002802504a22a4c48c891f006a17242e181230cf624740218066806b247c0028a93123221f404b87fb12520094431883d0daa00d46e0891d04da23bc342813d13b100d64948005004a1d043ab8daf1245007605080970ff624a400280251526246400e87410eae1d543a98d8309fa231448f401d812e1fec4948005004a051c1288a9312322d0401a891d037e048c0cd89090c4a21f448f80a7004a0e6413681bf1252094446c86af003a0b141a68627022a0eec3ef8165144a042424d40a784da00940b0801d0c4d00d604b8929027e11bc01a40a19252028448e813f124e025c053846f134a0622050ca93123200144938877012e1fec4948025028e09445a081bf04da048c0cd8819121236a430082db014e028448f883d0daa02c4494802504a20634021824881632f8409c80b112520dc41b58c4d14a902c657982491c0e1a140b289a901da248a050c005028e009412880a7037e36d4164839912520aa45718923092230ac6d080a10b19025e0c3891d02e224a40028025152624646138b43168206b40db8ba1028e293c02983b3012e1bd407481910332248c2d780b111b21e9a058ca931232309c5a18b41035a2e840db8005004a05c40c3891d0332248c2d781470766014c37a80e9032226943008a4f012e303c49482511b66063c25a84af183a23641a0877f124e13ec3cd898718c229ec0588185123d063e13682491c1a063c15582d50615036e445887d01b6247a087c1471526246400280251252066c3008251024636d443b87eb145e24240538d87092233444608bb712460e546d0833d0676383425a84af06e225e4191834f021e368a053c9290e82029a0cdc2511b6636d40108d7515ba26dc03f8927023e124443b87eb087d06661d980530dea03a4607814704a2022444f854d1c0e028a0c8c92904a21d044a889231bbe15320c3c17112520014012814704a226940c487410eae029c0c3892683132a4c48c8601006a0ecc0298005004a06045a081891526246400282db058a247c43e8b2283132f840c78aed01f10616494813d11c104560c68191048d029e002802512460e5404489290fd62a4c48c8b43168206dc5d0833f0eaa1d4c4a889ff096a12bc31883ad0a9a12141b1897906a900d6494813f028e00140128251152624646138b43168206b46d98271030a058c4938923006a061c19e833b06e2029a01ac147124609441928115011212341388929027e00d463786b9096a12bc07541879246022424686b903c2268c3e240eb934625e201ac48d0eae163401a80ea8303171c0c04185804a21dc3f589551212060626980f8829b24a43fa88ef029a181c10b417f853a0d741ad4171925206fc48e813f038e07140e48005004a05c43fa892882e301745de8923173d058e3a080a98b5e1a8c3d383bb015105663a78928811707240df808b123905560df8dc11239054e3a78d8682a3249442a842e81f309443204005800a24a43ab89250e9e1d0449180f915e200a207cc929124a1d04491874f0eae09446c4827101f104de04480ee80cf24a409f80fa800b12dc00287cf00ce2472002c005026e12b46be8600826f249449488d900120d0449187f517ce22ec06e82d71526246413486a702a224945a08b43152624642f68ad5077616c409b41518ef6025c52740fb8a6a01a4349406792521fd46788aed15e500164948925152624646da8b43168200145768dce800b24743e7802900120b343f58be711b20d0406e88bb124603ec13480670d4a21343ee800481f7249446c86af1aa20d341dd813681d7249454989190c021894603854512461e9c0448395056d0056006801517ed0316062892881cf0d5406089a31359037e479883c81b70b141b240cb94f62f02061c927019e046c1e440a9812e151442880da814f2c2439340699252050c3ed4055925204446c3405180aa01a4043808904a20144066849101521fac48d81430186060c30284bb0a56029c0b0814f02d2246440c8877135e0b6c1d9897a814f01a4028891b04a2190202ac06904a2014448d81650c81014605487eb028607240618087123601540b2805104a2022406580a704e20682061c49101be16f45928bbe80ab021c0e281c901521fac48d82510112))) (q (q (ReplayFast.packedGroup 6 0x246405580ae83a306ec3b0854903aa24743e7891a8377009400480ab175624620cec83b1381062e4bf892481cf039c1a84067801e010403340a588fa120405240fb828603ea099c0410265052e1288a908293050c49540598346016449440a78082029a084c251004904162478928818f0944063402b8056002205bc2df016d02866bc80a080a30094028892881df010407741038296357a07fc1c7115d030e0208d7481530104451406b95da05346e7891a8007246c4988aed000612ec19d8923028624c41a0892506e203fc08181050212373c035801d029a016c48c406b895e12d46e7800909760a046d18c010292007457180430922030a001c9250676248c4bf8c81192a040c08289310376249c67c80091236051c5b3806b123606ec004893100062bb400e8af280d701ac4988aec80d72e9c6e78a75155a2bcc264891916322dec58e87e309be2e245d983a700d605a400481df0322247c0f0876e80d7311c1408c011a0634241338dcb110a2f0c0f08a4b196e1dbc631832f185e0b0454b806b033a20c468b40038212041448d81bb0012094413887d5143a087c5c881430676248c07f8103126235e404b81971b9e29d43b78c87071e07440e9839d07ba0f7c0c58459042a116c13d8471093230041d480091722083458081d10152000c44140a9815224920c8c6c710fa06420ddc33b124607d419d892317ba249449881bb123507d601281451b9e246a0ddc14303762efc0e48af28187249c020891f01860c64108842701062eda0f8c16f1bc107b659781471be9021e597814716ce125a020c087008107ae04380408017002c494405d80ba24a20f3c00b1251003e007892880f701ec49440df81be24a2009c0131251050e0a1892880cb01944944131826224a20cac19512510326064892883c326cc49441df8bfe24a20eeccd31251076e5af8928827b04f44944043808624a20ecc5071251075e63c892883ab255449441cd988624a20e5c4ef1251070e4548928837b289c49441bb968e24a20dccc4d125106de56d8928836b199449441b392a224a20d8c321125104460888928835f19dc49441ad955624a20d5c8e7125106a65178928834f2f7c49441a399a224a20d0c7f51251067e60489288337286c494419993ca24a2046c08d1251065e57e892883231ad4494418f907a24a20c6c67b1251062633f8928830f1d4c494418593ba24a20bec9d3125105ce3a5892882e3181449441638c0e24a20afc60b125105763a3892882ab1f9c49441518fd624a20a5c7ff12510256304892880bb196448e88f30fea051446c8741043a37cc2d0400b828a0944479800b0fea196448e815100ba29f465d8a7f1236099c27982db181e0ecc09e830b1782040c706405d828a196448e815111e61fd402e85c7010e094437480e5076602540a5892702a610ac2488ae31249054e48f8365063205f20a8c00b11e61fd468d890111b224920a5c10d1249002e005814b007624920a5c1450c0624743e7891a828b24940868008827f00240438927038e276a09dc9270522220a017c025005e03e209cc0cd1ab5035648c80310d1501c648d805301aa0c3c03885850236133442b413795e6246a09ac2df1415039e06680e6822b30744c3410f810e0102069c0d30c9a034c0e484b715e6246a079caf909b61e12076c6851251034e069892911b22492075c1c1122503a62c6810681a724a43d887b50fea14d205bc15f157102c649488f700ff054c494401f8032007c010807e81572494494815d0ec1028649487eb00d101ee0b38169029e206448c40398fd624240b48923072a0224128891f0d8e266c386803905420d4405580b680731c0c01c406381e6246202fc91f058e2bfa01ec05f00c6031a007c7411249002e3a08924800b246c0078c2f165e02840438b67001602c4002892911e62e9c2a884bb11e22bcc0df8b7b092e36d45498919184e24746908b89176613b409f81c90d3e32dc4ee8b1916862d040d682511b66249464a8a53007a001449488f1014212ec4798af3038a1a7c5fc403d924632043a08885114e23044938cf9155e0cbc1388a85028a338c0b18b09149600f4623828105822a5c03d40b192520014479800509762ac2007c00f1249004e25d88f31629003e0508005097624a447980b10026003c00b8adf1612246a058c005125223cc05084bb01d60014058892911e602841cc84bb01da2a7c4d4838101d21a740698d0481db001449488f3014212ec579891a81d703ac54f8af3123503ae49180eb016224a400288f301420e6425d8cb907020eec08a80e90e8202840028b41037e37a41168a79123a229408480ff021e24644e78e0301d90456579891a821f05cc5ff40ed9b662d046138a9504d2246c0c6815081d702c44948741000a23cc050839904a212ec11f869d0482072454f8de904ee0e0460c88a50776309c17a891b1bb503a60b2891a81630014478892881430014012891b02ce0324494409791e224a2033c05d120614aa002c00512350166604813b189900d601a8928805702240438919049e249c6ce848d01de2db40154035839206fc01a804a803b3734494400580ce01644938929003a00145498919134a180431287f51886247c0128d51058a036c18c805307663692033c9290fea24a4002802504a22a4c48c8123123a) (ReplayFast.packedGroup 6 0x248c0128031072a00e448d81470112001c48c887704a205dc0df826d0246079408f85d3008e030409e8d9e808f368419e833b027a383201ec923004a00c436886cf0daa0b6c0a880071232050c0c48bbd027a296a01cc923123612440188151000e246449284cf007200f4267889902c605c40c38428807b00941288151123a09b40918627039a05940b081a9076625ea01cc1dd012a057c4e54035863e1442018c91f123600941648923006a058401884bb012e34fa018c91b006a01ec16d80071232134c0a888771b52058448f8031004a0b241288923074202242c68039123a06fc02487b30036060c1ba803d008e2492024c91f123600941648923006a05842c6828a807b00f42884047804a051c6d0849100fd00e648d803500f6054401c891f1236248c01282c9006a05842c6828a8073050c372819b0f5e01bc5e940359236247c0128251006a12ec01c8047123e246c01282c90392015c53c404784e200c4491805112360544003891910ee091c0db80468073247c012891b059200e449182c5006a12ec003825102a2246443b891d04da048c6d4891b0766014c4df897a808f0b141d98053010100e6492891f006a0094128891b000e24640458039123e249448d8035011600946b580f880732474136808f048d00d648d80250592248c01a81b3124900d601282510b8a24740a880a101f6060c04b81c51a7d00c648d8151000e246443b892303aa00c448484bb012e004c01a8007123200c40a88026806b247c54f80468063246c0b480c9000e24642e485c3006200d40c689248063246c003891903020092017c02504a206fc1368013121205a41234013804a12ec5794007800e12ec0128d7914ea246a003c925004a012c0098079124601240098069004a248c0448395033e124402a825f008200bc0188059027200d40ac804b037229e407e8c9500ca08e411784af096a32dc0be81bf16f6339c08c8875006e294c24f809f06c602740f1817b02ea001c1958cf7190601045b387e3185e2e9c2a88b1b163a137c5c48bb309da22141978025123613845258c630582299c5ed8141175232641788a97188e00e449440798232249a034c05502a2133c0428025039201a412f824704e2246a034c14f123500be48d8925004a248c044839500aa01a449380410096097c00980a5004a248c017839512362494034892702a2004c03c89d0814b29e4052849100b203346fb40a594f200940a8825f099e234c042c15110ea02d4325875101d901e612f81c301fa06e426781f90392234a017c069124e00bc01a8159124900be034892700aa06f403c86d11236054401740798ca2006a037c27d04b20522034c04b004a004c08c404b923600943a14013804a248c498806904be012c0e48013123a028403786411235004e491806900960724009805502a221d403c80b501da192c0c7407992460094588806f82ae056c2c64013804a12ec6bc801309c6056c2c6404b924601a4492833b067a012c498891d004a06fc5c3801311dd012e498814300960cf419d8b870192246a034c927004a248c0208a4900de0cec5c380690192246a034c025124601044938a491262007202ac055004a097c491891f006e022448f83a1058a0a9c6fb4057923e0094491808907420a4c19d8c49035e04140be892480ab248c024c0a9003f014448e401b924a006c48b88f902b2043c3b08ae303921244024825f12361d0c02a8bc31a92040c5f480490156246c087801b122e1d840e488f902b201a448e8ae30922097c00f85a103ae0474042892310ae1cfc0cc81cb0776099c279827903de064a02ac9270552068c08889230b1a0e54073404991f22f0c0ac8069123a006c48b89190092006c48b8bc311f20564034891d00aa29f43e7891a80ab006c48b800b12460e5447c8bc30dd2171c0ac8069123a2b8c2488d4902062fa4087891f006602f46c1829f0c560c641bc837316d2216c07580568093249c04787cf1235006e5e180af11f2006c4938009124a056408787611a92040c2d9806903922fa46f9891d0b420124492815911f235240818be91786006c493810f0b6637cc3b081c90012002c39e8919077615540598aef1235012649181d7072a24642e386e90092246447c8bc302b201a448e87610392043c31e8a7d01ca137448d8d7d10b5012648f80b9017a067405d8cda8037069c47c892502b2043c3b08ae3039201544928d4902062fa43b081c91ad62474087815911f22b8c5e1801901e60e4403c801b003202bc6b5891d01e6161447c8bc30dd2023c48d804907661b8a03cc2c5123202ac01281a304be036407b4055814a02ac02a8395004901562488d6b123a0aa40ac80ab004a068c02a891b00f21d0c2c640a582b223e46a4810317d202946b5891d1786037457181b51232171c3318877011e15ac0e7891b112a09b449a81790bce059c35b41a79246043449241798bb2314c408863281ef218c224897681e7039401440b9923e0b1c49380090cce0e8407b80b8809f1b4402740af924a02bc0bc81a7123102be07988f9037607ac057892700661d842a4891d03920564128842b09222b8a079c6dd11f206ec48f80af124e05e448c87d902b21edc34d829b00161abc2d980f282f302bc49387610dba23e40dd80ab03ae248c37d891f02f206c2057c6dd03a2)) (q (ReplayFast.packedGroup 6 0xd404b8002806b254c48d40178022002a001c91d002e000c06540318022002c004869f12350096004876f0012006c00781e1026d0086004891d00060b2c65c40019236004400780210976000448c800b003a016a000c001123e004401880218022002c0048001123e00441288a8514ea05a448c88970321000600482710042004416780250012247400082cb0006355404b8038804b002c5f94021924a0024008891d0046003c25d8a03124e053451440118012004448e84b712362fec5588003003635ea008c0231236002402680b71b9e079c48c400d8012001c49184b70022094448e81c90a9200942be800d004100a60048251038a05b411f40238046006c0038dcf1235009600481c90a9207c2011c009000e248c0118d89067a2474001816f004a032448d4025800e12dc48d8009001e24740d080fa8047001c16b4015801212ec6bc8437002a1fc2010c007096e248c00880090112163424d8a4101a203fa007c021001e248a010c021001e001a010c009096e24c401081350022246c5fd80088043056449240118012004400b82dd1351006e004801b01a6002a00cc91b00422494004803d1816011449382c708ce27d4169802502b201cc1548d870de6248c2488293037e011c01d800904f2006453b854b068a04b46fc40218052008c004802905a6302c01b803f12460124027882f0012302c0148037007e00d4498802500e6248c132825d087a017c044827900a624946c381bf09220d3c010885b175a0024029802105a6051c24f81fb0c5e0184036809b18fd013e0048029006e00d402f8155181600fc49180891262014c0a38025124a16cc6c381bf03d2124442d8021069d0126493810b0b19011e0048279040e18bc0468ac4808b002414f8091145100f60048025000e002c58882c902c224941548023124e01dc47d40238012002c1bc84c880430b1c0118021024a1af201ac00902aa302c01f892308ce0b1c4988053028e009401e826304be24942d98d870d9a30cc0df849101da0ecc2828be1006a303201ec009181624c4012807301120b4c13c81470b1a04b40e08893146a00ee163858507662d1201bc009058e09e402989190de2111c01b811705fe0c642c285ab01260ecc06b402980120094014800b007600fc4928a290552249a01dc009000e27c46058927037202c44924029801201dc0a3802518162c4412881bf000e053c0b4816116122f0c0ae89190c76073457f892500122f0c1548ae3124e1244215836506320aac20e894e804b002425d87e10991002601284b7004a246c6e780290b8e0022014c919004a02ac01e4009804a246c6e789170cc600a4012891b1b9e05144918391059a00240aa89250b66245c1d9846700a600ec48e8279007a02ac61980b109220114000833b052603b404c80c518a600d44b88d40808b24940ac891b04f200946e781451246227441783b30a2e05ac4d381ab025d00f6012891b1b9e05144918029059a285201dc3b3004a246c6e78145124600a41668009124a35ac3854039808a2492018c687125100b648f8c310b3d00ae0168924802706fc25d82450025002e015891f1236001c012800b1452249c08689248057001c01587f7124900b64bf8b16803f249464a801e805700ac003817302be00ec492402b9236051c5b381ed010e001c01284d91af200c4591887510fa249c67c802b12321384514802d1a12259c6178a07178619640ec8861123a2df462387d5149603d46818c75007232dc012891b028e04741968c8104ce097c003827909e60ecc4b5812d024e00f40f980e101c6333c612818b19aa3254056403d810601f4143849e8073001c00d856102262492018c6d51af2001c0898924805b009422b887d01a900ae492814700562464493811d001e00b46bc800900c61ce4514891f04be2f0c571803b0b6601743fb849101da019c0a5813f02762a3a016c0091232097c0a7802d09762a12016c0091232053c07c802b001e0072015c9230056001a00fc121025625fc2f8400783d600c449380251246001c028891d037e33b2003c923004a001c48f83a10062249c14f8af901120b140164007804a001c48c8039003e094448d8031124e248c0f5848d01120e545e18195039a170c2e48123123a050c07d81490a6a0de434781c91b06013c073401f800e24640128031124e007c6c1891f12460e5409e8a4c803f00f401889271246123401280890072001c48c8931067a011c1288049026629ec00f804b804a2f0c0218cf10251007e0128251008200c44938923091a02241ca891f00662c0c14f831915f204e401681bf003d011e4918025072a00c44938047123e0a7c57c82c50112012c028802c809724740df891d008e07ac48f8025058a00c44938923091a0e546768251014e336c581402d923e248c01283950062249c0538b03005a33140634047924600c449380250112011c024c25101dd011e49189251262001c48c887d0b8e037c01e833d0936128c076803a807b00c4493802512460cec0834039923600946bc84bb0d3e032401282510062249c491808901de05940748b088063248c48d8031097635e404b8013038e07140514031800e246401c887702a2218c0848047000e00e4018891910ee054443185c30b9200f449240478246247201ecbe30262062201cc03d123a) (ReplayFast.packedGroup 5 0x1236002400087cf0016000400480111232000c48f8925000e2f1c12881bf032e012a001c009000224940038bc700222464001800b04a206fc0cb804a80070024000800304a206fc0cb8009000206fc1288925000e051c5e182a901e2249c2488033062e10aa001c001001a00240018c3109a20b144c28925000e2f1c0a38b6700222c6458e84df123234242d9800b17862e9c597800504a206fc13682c908ee004c1238af312ce0aa42958161095e12d45d9892719f2124427680c30066333c215836501b6112c0178c4718ea007c19781a517b600ac0168c81011208841d6800e802300046e3800b00021f3c004400f822a0002006ccb70007025c00480010036000c006891b04da01ec313400d8012000400d81bf001e246c6e38af31232010c000891b04da249c0048001003601043138169037e0944121837b001e0034491815d00062c8c5e1845706ca00cc21581db092232a2007c0010012006c605400d8002006c0df891b19220004004801b0082003412881bf0112004465a800f12362bcc1ca800900020a7402081bf011209444c38205091a12d41bc8375095e0dec1ad817f024a118418a401180120004072400f800200241288041011206fc0068cbf035a2462006c0010012006c48d826d000606fc128892700f6091a001c6dd00061b4448f4003800200241cc8018800300240208003124602240038001001e09440068491019a071400e81e1002a02fa006c91d001e2bb45e18003000e050c5df88990976025c014800c8007246c007891d15da002400780110042000c008814f002e2462010c01d01f1005e48e800f00d62492008c009000612ec6bc8097030a032455880350d3e05a45848021004e247a001c009002212ec6bc809701921a7c0018b088023003c00e8009002224740078a03002e249c1d9827115e6016c48c89250012003c1288041027a2b8c48f8491058a01c200bc00900820004493811b001e094448e801d17862bcc02d80f9113224640b08169092204f420e80cd019e247c1f1807d07b604041de4011923a003c57640018002247c48d801709760044007800b003a016c021891880030024012891b00222474011800f002e12ec5018927145200041d982c5008600745e184270302054a012c00901c60104041891b00a609c448e8023001e005c25d8a03124e09441d980e100ea00744c340178022002c0048017004a247c3688031000600dc138891a806f1a745f981651235005e0088025123e005c43e891b006b002448c800b14e9005e004891b0062094400b8a851612))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000000000000040004000000000040000084080000820000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000000000000040004000000000040000084080000820000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000000000000040004000000000040000084080000820000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 59, 79, 86, 91, 114, 158, 174, 231, 235] 0x88000000000000040004000000000040000084080000820000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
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
