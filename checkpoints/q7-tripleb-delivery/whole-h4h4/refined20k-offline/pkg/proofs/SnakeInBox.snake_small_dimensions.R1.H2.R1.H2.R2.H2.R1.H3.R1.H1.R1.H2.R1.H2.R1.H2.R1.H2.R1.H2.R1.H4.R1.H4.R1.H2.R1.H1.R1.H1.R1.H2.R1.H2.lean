import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x63e)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1b21842c855) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da39462865)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635469893)) (.fork (leaf 0x1d21a432849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822844e899) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d636c6588b)) (.fork (leaf 0xce19431823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a224446889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61d439833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x10e1c5)) (.fork (leaf 0xc21742a81d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15623c45883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21bc35867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5b036)) (.fork (leaf 0x1762b45582b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ca19422825) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2844e895) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1d432855) (leaf 0x10de14266))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b899) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(finish h)⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043c861) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3746a895)) (.fork (leaf 0x1d61ec35863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023f478881)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c6588f)) (.fork (leaf 0xda1a432863) (leaf 0x123816))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1aa2744a815) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d234464889)) (.fork (leaf 0xbe16c2781f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19e2444788b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x18620c21803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1c234467851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1da394568a5)) (.fork (leaf 0x1822f45d8ad) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b2354698c5)) (.fork (leaf 0x1d61b43582b) (leaf 0x129822))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023f4768dd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da3746684d)) (.fork (leaf 0xd619c31843) (leaf 0xcf597242))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x114a27)) (.fork (leaf 0x1aa2644a893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61ec39863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0xde19c17827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23646b859)) (.fork (leaf 0x1de1bc35867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ce1a433863) (leaf 0x12681c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e2844f897) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x2023f44087d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1aa334648c5)) (.fork (leaf 0xc21742d81d) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18628c41803) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b435865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x5)) (.fork (leaf 0x1d22a452889) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e32c6388f)) (.fork (leaf 0xea1a432845) (leaf 0x124818))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d439865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b63346588b)) (.fork (leaf 0x1be17c2781f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x10d18f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c434851) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c456891) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14227c4e891) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea39471865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1a2334648c5)) (.fork (leaf 0x17a2d45689d) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea39452865)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61b435863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844e891) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da374688cd)) (.fork (leaf 0xd619431823) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a625449883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc39853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1422741081d)) (.fork (leaf 0x1762d459833) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ba1742a84d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d638c5586b)) (.fork (leaf 0x15a2444688b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x6a054)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d432855) (leaf 0x134838))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45b899) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b616c2581b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14622c41803) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea35462855)) (.fork (leaf 0x1d61ec3584b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023e460881)) (.fork (leaf 0x1722a453889) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be3446788f)) (.fork (leaf 0xea19431825) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbe15c27847)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19e3346588b)) (.fork (leaf 0x1be17c2b84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x108a0f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233464851)) (.fork (leaf 0xd219c32849) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19631c61883)) (.fork (leaf 0xf617c2d81b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ee39c63867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf61bc3582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1c61cc33863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023c4768d1)) (.fork (leaf 0x1aa25449815) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61cc31853) (leaf 0x106605262))) (.fork (.fork (leaf 0xb215422815) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a232463889)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744680d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2f45688d) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e2344678cd)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e2844f81f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc39857) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1da3345688d)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca354668c5)) (.fork (leaf 0xba16c2681d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c54869)) (.fork (leaf 0x15226444809) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x4e01c)) (.fork (leaf 0x1762b4558a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ca1a432825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e638c69873)) (.fork (leaf 0x1422644a889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ea1d439865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb215c2a853)) (.fork (leaf 0x1822e45b8b5) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d636c678cb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x12223c46889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61d439853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x13a2540e815)) (.fork (leaf 0x10e1b1) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21c434865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4c821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d239462865)) (.fork (leaf 0x1021e434859) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b21642a849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea394628a5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61bc3686b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1422744c821) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1da3346584d)) (.fork (leaf 0xe61ac32863) (leaf 0x121812))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x12e25449883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1151c5)) (.fork (leaf 0xfa1742a84d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d638c658ab)) (.fork (leaf 0x1962ac45883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3582f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x6604c)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de33c4784f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1d42a835) (leaf 0x10e615266))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xda1ac32863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca324628c3)) (.fork (leaf 0xf616c2581b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x20220438841) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61ac3182b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e478881)) (.fork (leaf 0x15229c52889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c6388f)) (.fork (leaf 0xda19431825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e2644b893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xda19426845)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13e23c4580f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3746d85b)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1322240c809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a433865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a631461883)) (.fork (leaf 0xf617c2d84b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d61bc35863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc778df)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe619c31843) (leaf 0x122894))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2744a893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61ec39853) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce33c63847)) (.fork (leaf 0xc217c2b84f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2b45288d) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ce1a433847) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2844f88f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc2b837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19a32462845)) (.fork (leaf 0xba16c2a81d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a473869)) (.fork (leaf 0x15224444809) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b435865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7)) (.fork (leaf 0x1d22c454889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ca1d434865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13225c4a889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021842c851) (leaf 0xc8589310))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x11318f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e22c456831) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae35469893)) (.fork (leaf 0xf21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3a472865)) (.fork (leaf 0x1021e43b859) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1da394668c5)) (.fork (leaf 0x1fa2f45689d) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1161bf)) (.fork (leaf 0xf61742d81b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3585b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61b43582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xda14426845) (leaf 0x110a1f)) (.fork (leaf 0x16629451883) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3446688d)) (.fork (leaf 0xe619431823) (leaf 0xce595242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x13a2644a893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61cc31853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1941a825)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744688b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3384f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x79072)) (.fork (leaf 0x1da2c4568ab) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21dc39867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b839) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14624c41803) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12b826))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023c460881)) (.fork (leaf 0x1622a452889) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de3446788f)) (.fork (leaf 0xea1b434865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d439865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xee19c2b847)) (.fork (leaf 0x16e29c4b837) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021c437831) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c456891) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a233448851)) (.fork (leaf 0x1d21a433865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e63ac71863)) (.fork (leaf 0xee19c2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2ec5683d) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c632c61883)) (.fork (leaf 0x1b617c2d81b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2022043e879) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc78881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe61ac31823) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61cc29833) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1722d41c835)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1a232462889)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c66851)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e63ac738e3)) (.fork (leaf 0xee1cc33857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17a2d44e895)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1ba1742d81d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1922a444809) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1b43284d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x5602c)) (.fork (leaf 0x1762b45588b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ca1b432845) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e634c59873)) (.fork (leaf 0x1722844c889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21d432835) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722dc5a839) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d633c6588b)) (.fork (leaf 0xe619c32863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16224447889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61d439863) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2d4598a3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b635469853)) (.fork (leaf 0xf21a432829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822844f821) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021e42c839) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ba36c668cb)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21642a849) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da39452865)) (.fork (leaf 0xfa1ec3985b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1c22844e899) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d636c6584b)) (.fork (leaf 0x1c619c32863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1a22c448889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61dc39853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee15c1b817)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1131c5)) (.fork (leaf 0xc21742681d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19623c45883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3584f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x5d03a)) (.fork (leaf 0x1d62b45588b) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be33c4784f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x116a2b)) (.fork (leaf 0xfa1d432835) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd219c32863)) (.fork (leaf 0x1822e45b839) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19a324628c3)) (.fork (leaf 0x1b616c2981b) (leaf 0x11a804))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043c841) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ac3184b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023f470881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be344678c7)) (.fork (leaf 0xd219431825) (leaf 0x123896))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xba15426845)) (.fork (leaf 0x17e2dc53897) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19e334658c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10813d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e234467851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1141f5)) (.fork (leaf 0x17e27c4781f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d639c71863)) (.fork (leaf 0x1ee1dc39857) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822f45d89d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x18e31461883)) (.fork (leaf 0x1b617c2d853) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ba35469855)) (.fork (leaf 0xf61bc35863) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xd619c31823) (leaf 0x122814))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023c4778e9)) (.fork (leaf 0x16a2744a893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc29833) (leaf 0x105603262))) (.fork (.fork (leaf 0x108153) (leaf 0xee19c1b827)) (.fork (leaf 0x1762dc59833) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc217c2d81f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2744888d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ce1dc34867) (leaf 0x12689c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21dc33857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x2023fc4087f)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0xba16c2a84d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13224444809) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x85)) (.fork (leaf 0x1722c454889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1a432825) (leaf 0x124898))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d439835) (leaf 0x133836))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xde1ac2784b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d63346588b)) (.fork (leaf 0x1021842f851) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11018f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c428831) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b448831) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21a433849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1822844f89d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ba354668c5)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1141bf)) (.fork (leaf 0x1b61742d84b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ca31452865)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0xf61b43584b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10ea1b)) (.fork (leaf 0x14227448821) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0xe619431843) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de39c6786f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61dc39833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1742a81d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d632c5586b)) (.fork (leaf 0x15a2744688b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc35867) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc214427849) (leaf 0x73066)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xf61cc35863)) (.fork (leaf 0x1722dc4c839) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a31461845)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c72869)) (.fork (leaf 0x18622c41803) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d61ec3582b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023c470881)) (.fork (leaf 0x1d22a453889) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3446784f)) (.fork (leaf 0xca18c22825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xde19c27847)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be36c698cb)) (.fork (leaf 0x10c16f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xba1340e80d)) (.fork (leaf 0x1622b454831) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c234466851)) (.fork (leaf 0xd219c32829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a632c61883)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe61ac31843) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62ec59893) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d232463889)) (.fork (leaf 0xfe17c2d857) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c23646a859)) (.fork (leaf 0x1de1bc3582f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1a233c66891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc39837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa33462845)) (.fork (leaf 0xfa1742d81d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de3b47586b)) (.fork (leaf 0x19226444809) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21b43284d) (leaf 0x12c828))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x4f01e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de33c6388f)) (.fork (leaf 0xda19422825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22644a889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be36c4f85f)) (.fork (leaf 0xea1cc2a835) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xd619c32863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14224447889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x130830))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1541a815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b635469893)) (.fork (leaf 0xf21a432849) (leaf 0x128820))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14227c48821) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239452865)) (.fork (leaf 0x1021e434839) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf617c2e85b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea39462865)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1822844e891) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19a32c4684d)) (.fork (leaf 0xd619431843) (leaf 0x121892))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3ac6786f)) (.fork (leaf 0x16625449883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1cc29833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19e324638c3)) (.fork (leaf 0xba1542681d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d638c6586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3382f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x6704e)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023846e8d1)) (.fork (leaf 0xea1942a835) (leaf 0x10e615428))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc54839) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x12622c41803) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea35462895)) (.fork (leaf 0xf61ac2582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x2023e470881)) (.fork (leaf 0x1622a453889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de37c688cf)) (.fork (leaf 0xea19431845) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16e2644b893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xea1942a845)) (.fork (leaf 0x17e2dc53837) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c668cb)) (.fork (leaf 0xbe15c2781f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433865) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1dc33857) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c631461883)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61bc3584b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe619c31823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4778b1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61ec39833) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x720dc1a833)) (.fork (leaf 0x1e62dc59893) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19231c62889)) (.fork (leaf 0xc217c2b81f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac2782f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c2344678cd)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc39867) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1742d84d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x19224444809) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3284d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x87)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e32c4784f)) (.fork (leaf 0xd219422825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e638c698b3)) (.fork (leaf 0x1b22644b889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be36c6789f)) (.fork (leaf 0xea1cc32835) (leaf 0x10c611266))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d633c658c3)) (.fork (leaf 0x10218428821) (leaf 0x120810))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1161ed)) (.fork (leaf 0x11518f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61dc3a873) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xba1540e815)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21a432849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4e821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e43b839) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1de39c678c7)) (.fork (leaf 0x17a2b44e83d) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c718c7)) (.fork (leaf 0x1021f42e83d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3346284d)) (.fork (leaf 0xe61ac33863) (leaf 0xced96242))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x10d1ef)) (.fork (leaf 0x16a2644a893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61cc31833) (leaf 0x131832))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e31c61847)) (.fork (leaf 0xfa1742681d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b899)) (.fork (leaf 0xde1ac3382f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x110619268))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x2023e440879)) (.fork (leaf 0x17e2ec598ab) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ca31461845)) (.fork (leaf 0xc21742d84d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a473869)) (.fork (leaf 0x18624c41803) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x20238460881)) (.fork (leaf 0x1722a452889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3446784f)) (.fork (leaf 0x1ca1b434865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe17c2781f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021c436851) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c456831) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4e899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1da39471865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c634c61883)) (.fork (leaf 0x1b616c2984b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043c871) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba35462855)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12a824))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1c61cc35863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba3546685d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2e45b897) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1d232462889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10f18d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235464859)) (.fork (leaf 0xde19c2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d639c718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822f45d8b5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xc21742a84d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3ac6586b)) (.fork (leaf 0x11e23445883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1da1b43284d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x5702e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ca1b432825) (leaf 0x12589a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2844e895) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d42a835) (leaf 0x10d613424))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822e45b8a9) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d636c658c3)) (.fork (leaf 0xce19431843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224446889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61d439853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e2d459893) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21e434865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c22844f821) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3b472865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e6410b446990de25da22acaf316b1114659c87e90d890b4e5a589dd05a51116432840c8383070459f4443936e25da21fc8d711b22d62212c855169510865738af116b1107659c87e907e510665a1873f0fb1105626e8bad09bd103648289af12f9101e48682168803219c52843ff8f222d321f8cb3d0fd21cfc1f843f98b462d321f9cb3913221b121f8cb3d0cae299c3ae42ed85da0b9c10943d3898a133406384e904310f4659f817f0a9e0a3a1c9c2f707250f360bf84d687970fa41f28218879306ec59f43c780122a245778b1a878b232c5fb88ce878727944f382168783236c46a821a877f2d1432a88db11310ef623e85aa87731b2459c438f931226045ac438d871a0e3c10943ab8d9a2ce21c9c2f104250e46097813104310e2e1c4838704250d9e1bc837504250d8e1be837b04250b1e47782c686af0d041a3821886ab3fc48004291852238b21a8c2911c550d2e1488e28867b0a44713433b85223892133c2671a8d0ce61338d44866f099c6a1433584ce3502199c2671a7d060e0c18d38865f060c69b432d830634d2195c1831a650ca60c18d3084ef09dc68e432784ee346a188c2771a310c3613b8d16860309dc68a42e380163432145c28b19750b861458cb885bf0a2c65b42dd851632d213ec27d19350a0e1418c8a85b70a0c6444285850a31f213cc28518f509be636826f04f2317a16cc26f18b50b5e599883c859b2cd416642d592ea30044bc42d396962bd44298a1a85a32cec058846702410b2648282c7935e25ca15dc38304250a560928b3a852738fc7208854852338840008e22851f06dc59f428d9676048402d8126850f023c043428193d227ac10b427f968a0c6c032832284f7324c64a809e816b1acc05a8b4084ef34441108d12830734b46978181967e06040c18b410e462d2a133cd3b044a34f212cccfd19f633445c48cd2801732fc0058289051633dc12c8cab1976332c005828b04fa33dc12c8cf919be33846688cd3198e32e41468ca884b333a46738ca11702328a005c28f05220a2c65e8289195e0a1c64f828319220a04133827704f609fc12c800b1ffe3ff4610400b801630ba12cc259187909fe13f8c4684f709ec62a427784ee3192133c26718e90a061408c82852332fc667428f85160a2413e8ce319ca33446698cbf199632ec656828d9936324c5bc8c9484df09bc624821d189509be1378c4c851732c41118cb2851309f41438c9c84fb0a24145827d04f209bc6378c7118d2317462f8c59189a0634625428b850a31fa144c28319190a1e143828505023202143c283191d0a1663b800318f10a0e642821f190d0a06133827d18e5099e13b826718c509de13d827718a509ee13f827b188909fe13f82811ffa3fec60f4281801630b213fc259187509f6133827918c1099e13b826718a109de13d8277188509ee13d827d1ff63fe460e427d801630aa13dc259187109e6133826f189d099e13b8267188109de13b82791ff23fdc60d4279801630a213bc259186d09be1338c3f04de09dc7fa8ff3182d09de0058c2484df0964619426784ce09bc7fb8ff5183109be0058c2684cf30d412ccb351861002e5988c22801300245e9800a849300245e8800a848f00245e7800a845300245e6800a844f00245e0800a800f00245d0800a800b00145b48006844b00145b38006844700145b28006800700145b18006800300045b08002844300045af8002843f00045ae8002843b00045ad800284372cdc5998b5484332cd45988b52842f2ccc59b8b5084272cc459a8b4e841b002c59680088413002c592800883f7002c590800883f3002c58f800883ef002c58e800883eb2c4400541f1961e002a0f2cb050015075e581800a83ab2a6400541c3952a002a0d9c9c7001506c64308006835f217400341ad90b6001a0d3c81f0005067e4098002832f1cb400341958e1a000a0c9c6b9000d06463418006831f1a04003418d8c7e000a0c5c0030c6200020c4c0030c5e00020c3c0030c5a00020c2c0030c5600020b4c0030c5200020b1c0030c4e00020b0c5fb0011057e2fb800882bb15c4004415b88ee00220acc2e30009055e170800482ab0b7c002415385b6001209fc2d9000904e616b8004823f0b54002411d85a6001208dc2d10009045e14a8000822b0a3c000410d851a000207cc28b000103de143800081e30a1400040e585020022070c27d001103760cb800481b7065400240c983260012063c191000903160c780048187063400240c18316001205fc189000902f60c380048177061400240b982be000205bc15d000102760aa80008137054c000408581920012041c0c700090206062800480ff030c002407d8182001203dc0bf000901e605e800480ef02ec002407381720012038c0b7000901be040800080db01ec000406b80e60012034c0710009019e037800480cb01b4002406380d60012030c0690009017e033800480bb0194002405b80c6001201ac061000900ce01a8000806300c4000402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x96439a82df1a0a096467d8cfd1a0e1bdc6748ced19ae32fc1424735967204dc6738ced19ae32fc14242df85be1cd439b82df197e0a1466c8cc105ba19ac13d82db04f219ec16c8c5716da316239bc2df19a6335c65f82848e6b334466b8cbf05091cce5a187e90b711cc64c582d48e5f0bf418182128e5b2d3457b87910c891cae5a585ed169605fc31e472981b2035c109472792e62ff44bc4725967609ac02881208e470dac1e583a88e3f12241094127824e2cea38cc069043119ee33d8c6a893f127c7e24717893e3f0a16fc2df19e509ee13d8c968cd719ac6524623847a08ec5a28219054e188c1914713968202c4135822a8e23225c5a2470d94ba299422a470b84062e3410347099f3e2a0c7d047079d2a0d2474b464d843e0de432647059b921ef46e547039dca253477347019b921f0c6e546ff84ea11b437ec6e502451bc64c8857f12ea21c410b46e3913a29c459e46db851a086236ccb45063604fc18e46d791060bfc4ba46d59c0e09d470246cd9bae37646e48dcb1b7a2e7c6da46cb9d2a237474b46c98f5e2d0218fc31f16891b0e59c8101170a03fa360c2c509c11afe0bf84de8d7b2d141918b6b063d1aee04e809b051d1ae6155839e8ccf0e342d5405980b2199c59d46b794c6197a35ac3cb0d670dac21983a68d5710d4226840705a919961e08665043506fe0df8b3e8d4b09d43fe8b3f1676157c02b828e8d4705ec59f46a18556171c262469d854e13a42644697967204245b581048d270aac2da84c48d1f2d04058868d8bda08aa344cb41047208ca343c8730d0b193c44a46838e761d0c10b427596861a0c13a8b3e8d07201459d46818d621b9a25ac4b5169919fe0b785f68cfb1d143a382168c8f121429b84c489b7136c5a5463d8abe18f2171c21d0c8d0a2647d88f7042d09f659d829516fe04aa13bc3e707c62d5a133ce9506b23a5a0c1c977180a25ca005c67d0cfe099c0c182831a5609dc0058cbf04fa331c171825919b5002e17182590512337c67a800b1a1d19fe3378d548cfb355c6b343278cde354a141c3270cfa0b7c67a82830512338233ecd0b05be33c46738ce91a1233f45c58cfa85bf0a0c66e8cbf050b09bc661428384de09f4664426f85be19f433f8283050a19ec137467f84f6326233ec66b194d19ee33d8b3b18ce199c634467b98ce016463446799c26001c70a46779c9a001472746759cb6220c72e46738ce62cec790846d1e3d19ce78f89c11e4119c67ca853f1f2d0b867f082491fc50a2e7f480091fd50a2613e8ccd051619ac1448caa84fb0b84338827b04f919c63358ca88cdf35245a187491a950a4e720829316960b2c71f422b84562d02336c407042e21d44b9466b994202cc651464d8122021a0ddc36d053e0e9a0dbcb4510e226443268894817b2cfc0db80bd037519a615f82fd052d1996418889c8cc3000417782a1052d197e52a8c03149d0d7e3258646848b0da41af821884872d04119822b01520864122824316ad19765a085ed0c9219465a0860f01520862324cb4102ee184a322cb4d157e301c56242bb86fe0aea11ac2351681190e042807f040116962d28b4c8c832d3457a89dd157d18fe1ea811f07b518f616284d68c771d7c59e46398e822d0a31bc6f10435188e5a28239047608fc10c835b0c462d5a31ac1d903b6084a318cb45064609fc26684c502ae18c2319c3910082040a318c0c7043118be3f68b3c8c5b047410c462b8a6614e45ab46298d962ce2313c3910432010408546258d86097c0824623968a14cc1ae83228c43076c043461f90ee21f410b405980b22cfa30ec4e909d6086224dc49d0936084a30dc8e911da086a30bc357063918562da84850b55184e11d82328c1f08ac11880bf0bff08f410c45fd8fd21fb459c8447013204022fdc25f0fa517e67ba8a2b1eed120e2fc8483149917e652689e3169517de1008b75040914fe29f8a69168917d65a582bd09d217962708b9109b512ae1b784aa8bc726a44da8b5888f3178423c45c5921e25ca2e0c6950d89101e48784068b732d0c39c87990fa516363c7878d0b0721ac10b457f921a15fa2c0cfc70be63f222bfc86b12e915f648789748af32d0c3fe87910fad15de3f487d28ae721b44f48a4e8ae3171c1cf456f971e06f22b6c7c916b115ae4f089df042d15a66c08d94894b37241208dca82531bcc37a84ce807b26dc4bf403b82522cea01cc039007600f42528b390ad22d0a25ec47d097915a65a28b3d14ce12b2252cb39168a264459e8a6716861fa443284a50839115657484548acf2cfc0e08b910791159650f8bf71445158e39c855b8e2a1c3a2accfa904523eaa27fc99109fd154677283eb1dcd15363f48b42824b0dbc2d140b596762df409240b3816602d459d45499d723b32292cf2d044e3cba26acfcb09a914862db85a28a331edc5a042cf8ad20b3a27fc865088513f61e18b4a89f31f5c5a1447388e63f5226ac4731fa513465148a2716b1133e5778ae516b112f62da85a8896b16a45cc859e896728845a544b1921a11ba256cb3d0fd21cfc0cbcb3d0ebe065c3ae44ab8b6a168a254c5bb03ba1692252c6c7112e064c1e044a387462e9c1d244a19eea13b47bb449f9f7e17247e0447983ba16aa23bcb45112a2fec449447592aa2d62239cfcf048e3f42238ca6710ce1cfc528446f8f36) (ReplayFast.packedGroup 6 0x67401b483d860a0c1c109483b97ae2ce402188230202026241bc9d913b6085a3dfc43f0f7e0f0241ac9d91057212c3c048238892264c5a242af855e20ec5a248219de615422e9cb4b09ce174c2704109967204245bb8102903f3d3c7b5481d9e9e3d9219ecf411e2a0cf240dceeb1dfd1f0e19d8eda8f7b3b0476d47bb9d823b523dcce9b1d610a4e1498e848f6f39bc74246799cde3a2a33ac6790ce91ed66e78de48f67373c6f546338c6636e23d8cda31b711ebe6d18dbe8ac7158c6ca46d59aba35ca180c3011ad919ee6ae8d6c8cef19dc3e18f008cef19dc3de8eec8cef0cec3dd8ed686770cec3dc8ec286770cac3db8eb286570b6c36a8e9c85b70a4c33b8e8685270a4c16d832b067638da149c2931ce10b6e33882db0f6a37f2338c66f0f66379a337c66b0f623742335c6330f5e36ea319c6330cf63692319c5630ce2365a2b1c3330cde360a199c301066635ba143c21f00260d8c143430186520c046af4559803a006c59c80d10c650d5611089db0f32158a193c9c3108909be137832684f709bc676827b0cd6340a194c26f06520d54677449f8ab2127a3eac5590fa91f263e487d490333dc47c248179ee63e0a40acf711f05204e7a48f5c90233d247ad480f9e160d42406cee11df1202e7718ef690133b8477b48079d723b3a402ce911d4d20067498ea68feb3a4475447f39d263aa23f7c3371cf50a466f882908fbf37cc14847db9b8e376a3eccdc51bb50ce66e38ddc865f36746d7400b80163632193cced065109be193826f19890c9e6608cd885173f6414542d99fb23f72141c2831aed002e141800b1af10a1616c8d6085071f641938339065e0a141418d288fb30b646b247d785b2358a145cfdb051511ce7e68472893f3ef424f47d59f76127a38bcfb90e2d1f4e7db87168ab33e4c2ac47c99f22156232ccf8f0cb119ce7c686588c5b3e2431643519e3a0d421a5cf1b0695149678c85250ce63c9a292c5251e691f0e77487bd9da61eee75f87b99d5e1ede74c86d59d0619de1498e6c866f38f419b43359c760cd2196ce39065919d671a832a85270cec33a86771c660a4c72146778cee394233ac6751cbd0a467018290861b380418642dd9bfe0b7233ccdfb05b50cee3da833b0cf237e436a8e088cf319e470b47b59bc61ece6e687b19b6e1ebe6d0867b9b2619c66bf866f9ad60cce1808d5a8653340413d43018cd619bc19983291a4633fc180466f8cde3532335cceb06ab330466a427998b209e2170cc5704f10a2e1aa828b05c23f9a145c28b1fdd0d561aa866b05c23f92335c28b1fd915662ac8fa70ce23e722acc5591f61196632c8fa50ce23e6a32cc5591f5d18b63168fa30ce23e62316c5591f590d461a886731e550d462928f3886970d2c3398f288697149479b433d867a19cc792433d8a4a3cca19bc337067a0a4c725433d8cee396219bc6751ccd0cd619a83370526392219bc6771cad0cd633a8e64865b0cb419a82931c8d0cd633b8e54865b19d4731432b86560cb41498e44865b19dc729432b8cea3982148c29106561b54708432b8cf2387a186c351061a1b54707430d8cf2387216ec34b05ba1b5470642dd8cf2386a16dc33d05b61b5470542db8cf2386216cc2d9066e0a14693832c85b319bc6a8427b84f60cd4195830d1a4909ee3378d4e84f30b74335827b05b609e416c867a88db19640218b38864727042368b3a852f00045a2832304fe18b414b435f8d06187c10b866306bd183e3078b4082cb08840cd817902c91a460008875109a2082345c21f0d221a2a34cc21f0d321a2a124c2491625021e10f808d010d100653384008d832d2c2ee86c08cd3000433447ad843e033405580868f4f1f445a144ab89562d323cfc21d06bd156e110855a8c43087c3104613968205cc309461980020a8423f82968013002458d45c18b822ce22a9c21f0d150be617982f905910f761ed8bad07b9117e2a9800908be182c30c412b9676019c02e812a8d8f0f7c5bf83d88b4f2ce43638bdf0755168e5a685a7177e168a05ac0b500751e763ea8b428197088c06547978b4e2d322cfc59f169916a62d48b4c89af135c5a547958f662d023c5c7b516811d963b28b3c8f030004410477f943a2d2a3beca2516951de650d8b4a8c2309243084105820a2ce2362c6c516711dde3638b388eeb1f5c5a147718fa62d0a1e3c9b5078d1dbe0008296844f089c4e4476d913a2d123b4c89b16891d9e11081648aeb087c04340ff81fe2ce2084c109167104060808b388207040c59c4107820e2ce218dc31b168900de10e8036837b06f459f431986322d12172c00505c9136626c8b4a89c313845a544df89be2d2a26ec4dd169506661128198845308a42ba41b983722cfa03ac00300e91c3e110870e845f08bc5a0423184622d02116c22d168108ce1198b408ec70c8c5a2432186422d1218ec31d16891d863b08b3c8eb71d6c59e475d8eba2cf23afc89516891d661248b128eaf22645a24751958a2d323a6c00916351d2e55f8b4c8e871f645a14741958e2d3239bcac316991cd65608b4c8247048c59d412182422cea2d0c5a116991bae3758b3a8ddb087c34546e78dce2cea374c6ed1675196e3748b3a89e71f545a144ef8fa22d0a188c0090c310b7e27784f316ad010e0218b450cb62cf2142c31105be34146838cfd19f6))) (q (ReplayFast.packedGroup 6 0x18da54bcb45055614dc18d40c583fe03141014a95826604d45ab488786da0b0c4434a9382b20862548c87912dd2a3e29b86a0951b13a415384c2910b2d34546849d110a126a546cb4d0b761e5c2d481e106c522161b18884951710d4223844d12fa21945a24a8984b20ca409b8ce693b716dc4ed4a878e7a2a0e331891086432d1418c8bb1064129d653a839c94ef026451685c714eb2ee41cf4a6d8b760e7a4b7c9b712e510264118323081225f24a5c22504350ab61568b44901f0ac450487808c5b25bc407433d929625bc19e42e185c218b2292c96f0a491f5e38487d68ceb25c433a432d92e20cb219ac97106691fbe4b887ee850b1c2414242838e120a0a19dc27912e21c2419d8ed485b71c244b8827905b50a4e13c870912e20a4a319c70904f218ca335c70904f219aa195c2790e1225c41958eb0860309e438483008ce31c2413c86708cdf09e4384866f1bc90cce384827906650ca6384827906510966384827904b10cbe005832e8f871c244b882790f851f2617087c8893f0b8424f47d585c21f5232cc2e10cb119ce17086729027252c4094811929620421a5c96f06950d464b78f0d06a117a64a58f448a97252c7a342718bd2152c23182710c160c42535c17d0ecd29a6288853f14a1297e487897294b7084c15d82c307a9294e59c84391385292e10c861d054e131a524cb4b148b05fc1194425894a375a165c2cb0849260e4268982920323fc48082169487153c0bd828e94832cec0688126947f054c10c4765967a1d945f0863a947b06e45ca81c094770dac1e584a2946b2ce421c803f020128ce5a2803f11d128c66e482571b950fde3c8841887df0fbc1fb8b56945f0bbc17a8212945b02642e3839c94572d343c88af90e9528963c88b40944710d42514a2199fa1bdc67d4a1f968217b40bf822c8af32d0c3c88b430af21ff45f287d08ac709e43848d690ac528761a1834516ad286e43d8a19935e25fa50bc871142b261c4ba4a139672040c5ba810694231c1c7448e691ce527fe23987d309aa27fa507c67d149928264318869042d28164338a5293f71fa404c8b3880171c246ab89fb0015252e79d84991e791c2668f816f1a410b863848b4b12962cfa13ccb3d04f211b4170496f9e223c3c4b78a0188922ce24ffcfdf051527ee14282828093012401c80368c7b18f45a544bd969a177425e45618ac2153c52849f7938224c410c49f5857a0f94363413799fa04dc67d49f1886a10b20c7cb45130e063a4f6c9d3159106360c686e68de71bcc37a8b5893cf00e4023803693c7153c297400995e600220d7c711035e1d7a4d2c2c10edd11264d284491689028e30e84148113028c04449df89ae137c15e80db043125ae5a283c112d520ce5a283c1043620cc3b6496592ca1db21a7c34f0431276e2ef85aa83a335ec0e88d7c93ab2d2c0ba84eb082927266e487c71b9509ee6b4867a84df3b64777425984de096413d49c78086195c08049c59ce63a223b5cd7b0ed635f24e1c10500c204024e0c09507d2128a1fdcee507f63b9a4ddc5f10bbe1cda4d8cb4b09b62eac26f49a79ea63da24d1cb3b016204824d0ca671679267e6cf8da6932f16dc2d5493f91b624fa3e5cdc90f96372a004ca85001126565338a4e93270b0c26b4983904e1e024bdc561167d063e157818e92e338bc1588e308be32bd42f88b4a92df3c3c2268f10928f139c4a3495d92ba2d2a4b5c21b0cca20c44b2cbd90ed1258e67e8cfb12c3052c0a8821892bf1c3c10b495d858617924adc55d062125660e7822892ab3b747794089811215d24a9ca5d14ca2d624a6c853150223424a5cf9f0ac23e824a3c4e516ad2516425882913aa1e022a3c547169525066d38dbc927f2d1432a8a670e222fcc3ab454789ca151c26f41918caa1c440c8863a831f1d7c0c7876c8fe32d1432b8a710ebd1ab635686ec8a87150c297469f96721a7c3f886c4927b1c4c47181810ef1238e5a085ed02fe1c4a470c8e311c22d6249dc59f0bc22d0249cc0d301aa084a417c82f0d2124d61178b8f04611d36542874c9267070c0ea8a508b9316d42e4493185520f941d3411181660444373492f8f36245c488846e8f8b2d342f084b48f7f0f043e287be925b13bc5f28774924f078c0f0883c908f2d0411d81731139209641288470f01246622e80d1085915962b28b4a922f1cf439c82169223193c17148f5890211fc109449993da2d3424c89e3169523b613a80b30dcd23ae4e989cb096a17745a5462182f61d9a1c1c38301a61882474c31d174a0c82467cb41047a02a411748558e5221522adc7390ab522ee414878091731cfc3ee46658cca2d1245bc9cf112922ce0318067020d072e2f085f30e9507160e281cb079522c6109863502c922ae13a8774914b2dec1d2489d968208cc5c182348adf2cfc2b783c8913716ec2e4c5c90e69226639f8a6314b1225e17980d51081225641686908e3f121c38f489396962bdc5a0432784ca09b45ab42d7968a0ab453a82d7064e29da447c7fb0fc21e72443c29f0edd12f625e8b4c910b2d342dd81e30b4921862dd8091073d12a62548b4c90bf1ff45a0485d85461dba42dc27509dd216624b84950425215e04c839e90ab117421648458e7e299c32f45e58bca2d2a310c0af011a188235bc73f0d6d210e5a68ad313a61cd2420c03f107f) (q (ReplayFast.packedGroup 6 0x195c3af4b9193a62b4c3a04b8b8cae11b418d41af835e086a5c4c9dd16992e16245848d04252e06230842c8fe320e43f84b6f9676049c5b7803a8c5b18b44084b7f8bf22d2a038c07100ee080a5becb3901261a5a5bcc9cb150222625bbceef16e717a4781852496e32d0c010801909e61dc413a8bed0c1e02945a04b478fd22d7249ac02100322d042ff80a512691b5e1758b470dad2db66bd81d31af904ee09d86f716752dae49a8b4096d301fc042820280f701ec04082028c532ce41dc8bd50c512d9e3fe87dc96cb1e3c3c6821696c7008400f8cfd19f6258c09d8b3914422cea5b0c879136e25ca5afc7fd167518be5a1862f16bb13cc5f6877096b7230473f4b558d962d125a9ce95176e3a5a40dc81b06792d4659d846700ae00ea5a7cb4309e61dc413a8bed04612d2656e858390e2160a3cbcb4d0b422ef43cb47e396861fe43f1877493c31d144f08a4c936326dc4c5897e840b219c29f8a56829f2d2c2758177136105264a38149029e187203ec1ff00fa0812544cb3919a62a225a3c987168917fe11d85fe966f16ec2d5413989ae04e426f47cd969a177c0ee85a28d5f240c48382168d4b241c35786ec8d471a8c35247019b92372c38087cd16b12cd601f831a965b04cc09a82df07211b366ec86cd1b6636f22bfc98711f2285c2bf82168c2b0dbc2f0861496470afc1b6885c942b23e450a4b1793921f2c10d4b1191f22c0e4c5897495df208c4c88320959f2b3c4b94ab1968a0c7c5d1831c9553143428283c8946f027c20e80988c2f2d1429b86168c47188c44ac53716891aee032806901fd1ae6411899113162d1435c468f96720a8c28081088c4302b42ba4501819a033c10943f38b222ac41f9862089db13b42808b4b043228dc58146218a6e05ac34943f395622c4455483f30c1a15ec2c885850b2e165431088950d1e2af435d468f93a616542cb85850b2215ec30683f315522c445588621112a1a3c2ca85970b0a16442bd860d07e62aa45888ab10c4222545a187910d751a3e5a089f90d1e2d0c1108b1704ea2c8c13a8b43109e11bc5774b23967626dc336879b15dd1a3e1108b41162e2d2c04d868f04422d0c4db866d0f361aea347c68f16752bbe4968b3c912b2c745a18c0d16462c2c6068b2304422d0c5a08b1705aa2bbc596846f112a2c7a577cc0d163a2b2457788231452289c59b809b071e2cd459e4b3781320e8a59acb43125a2cfc3fd871316752c8e47c844701320e8a56cc54b1ead18862ca857b07e62c445588aa91686165c2c88b3f163a05943108b411696303458588f9088e02641d14ab1968a2cdc2ca85850af618345a183f316222cd42cb8ab1167a2d0c56c8b430ee2245c5914ab184422d0c59e8ab115b327ec56c4b378b2a15ec30683f316222ccc2bf4b35957a2cc4599c09916112cc62bf897510e211ba597c2a504312c765698b1c962305ac2c8859716222d0c3c88b4102ca2cfa596c791168220bc58b846e96572e8c1d14b1196862ce458887710e7e2cf2594cb4b0a9e135a593cb4b0a9e137a592c2a9163d2c8e3938b2301661bb404f8b0905a92c8e19183db135d2c3e0908b85024518860cd86209613208c4c383a2955305ac58446bb967e026c04e8b431696153c26f84d7018e04e410c8b3d125a09d455486ba96132c240cd8b3e96132c3c2c88597161227745a5484f90ea1e04425884f0d8d2c3e2c8859702d62c3c0cd8b3e961f1d9c5848181161e15921ecc3db17520f62590c87512dd2c7e1d38b7707412c76223809907452c6e5a189170aed2c360c28163161a2d0a58cc82312e9188e3118b44962f058c571887b12e625bc1918b3b162b02c41ed469981661a62026c04d01692ade0a98ab6962702c459d4b118fd22cf2311c8e90082188a587c56f167d2c363f289170ee12c2e3c88af715912c2635187668c2f2d141758616855f209c157864716892c1e0bd84d6960b01045094b038006086a57fcb45055618c2428c8510f012bee2a2827695db2b545644ae3859226bc567c87b0cd90fce1f9857b0b22165c5674ad98fca05ac56149d993b22b62570cb4104662df41174adf967e06f45b781be95bb26444ba4adb82d6131256cc86b11752b5e59c8041088e041a567cacf03362cfa567cacf02d61d9a567cb4315ae2cf43f28ace95af026c5a181ff0c5e2cf4567c09b16861cfc3b887911682059459f4acb94ce2962562c03504f92b0e12f81fe8fdb1fb43f480ff00822ce255fcb4304ea09ac512892c95632d0c55e84070e7a1dc2556c0410431224e4118987073d15be04d816502f6224a1f9c50f168615bc1f989fb16790fce04f809916720fcc32b8b3c883b2ce432b841c83831dd413a81c0955301740df456f8b22165c5568abf0a4e145c1ca83990b22165c5548b431586018c01a8b3d0fd22ac43c8856f16812b0e5a1831900d6017c56189fb16792b0e55887910ade2d02554caa907952afe04c8b38956f047c0ac84cd139a1382558c4f904ea0f22556c39507321d8c13f815504322aa404c8b3895532d0c55487911682059c0b28b3e95532d0c59e87e90ee218e459f816702e21d9a553ca9d051a18fc10c4aa59cfe3a7c75086cb1cd61eda54fcaf70e952a7659d812f014e049a54dc10100f6040a2a1c5310a852a6623388a581620f520ddc36d053e22940dd46378dde) (ReplayFast.packedGroup 6 0x77442f84ee8c932d040bb8b4104761924476822e994b2d3425a81e10715328e531873f149d210e5a688f9108532862f68bfa92f725ec2a78a4c993f26dc64ec87912ed1ece3d982dc993727743964c9990f225ba64bc9171221325629f8a4e992705ac6064be78e6e30445f34c9182b2037410c4c8f817e06fa232c465062132365a0817f11392f5e50a8b448d9b39fc5a945818b021b345a58fc716023f222c0c58116811b367e385ef1f91073e6e186cc838b07140e7827684af0ee45eb83aa84a7095c12982188f27363c0ef8d90884b2d046da8dc10849077e5a1879303be2d025e3cb4d070217845c6cb4d178e167a264c4cd171a1322645c141024532261508728990f17846324c8595b23db2641c87510f6085a640cb4d090a12ae5a685e109552cd62238b3498ef111c63b4c7f8556191a63ec7b50ce9185e5a282190082185a63dc039156131e62368b3c98ef01041924c758f76206a639c501167531c61e5836f075131be2238c5498db32fc59d8ce9026e0cca635c2170d5e1e02544c16b02c908d62ff8234865332fc1948a8898d3261c144897498cf17a4746486d90da21cc10b44a98bc20dbc2dd83f9179612a2632c4850c1a0e044cb4bc7978e1692631c7830f0a085a630c4850fb509361ab824d14390ca61948259144233a262fc7e909e51a3e1c8868e98bb1b0c59d4b0788de2d0a42ccb4b10b20b145834c5b8e8a1c3a62cc19b033a0e3262bc06100d20c7a62ac2ab14ed2e7e153869d171a1332217c42f173d314e10c82a907a522962f688a498a30b142f68a9887bb0fa405383dc848b3a541228e96989f02c41eb4c4d85ba374c6f444119046104416a4c4b864625ca624c36d0425311e0648218988b0dbc62043d787aa2ee41eb4c4381020862620c3cb13ea0f6c053821880ff0e7c03f83a685bb2f7416e427997ba09e233acbdd0ce90c365ee830c8fbf2f743ef429197ba0a4216dcbdd05b50a4e5ee829286572f7419543a584320f2c15283a4987f26444bf4c3d8b961d0261dc2b50edd30e641188790885295e4ee8a8114ad30de38f8c358a6e14ba619c0d900a200da618cb4b058a1b0406084d68b1b0e2c1fc406f90e21632036c06d00de08aa617c0bf043130b61ef807907a930ae219836b085930a659c899d0cae1b12613c36b06e60b521c4cb4d120a1d2a043c1e3071202b40434c2582da13ac2654c238e063b424cfcdd70d9a1c144cf4c21870216a260fcb3b00ae09f2606c5c703fd1dce6bd87731af9239674a88e51d2d16ce2d986108eff2d2c3bc8c0d0efd17e64c3886512f90d3e7bd8f7d0bf23d2c40e42679d2a3a5c133834e983b1f843f58b58983705a40b18ae29833001410d4c1781821382603c6470a6e2ffa601c09f0d892ffe06384cc97f72d2c0bf8b2897f308fc11c8b56977f2f545408bbe97ef21bc4c3897497e72d0411d817715c1186e74a861b1d2d2fc659c812f16f92fae4378a14858f21e41634be786e61d2a5efc0b108ba0f525eecdf704be37d2141c2831ad235c25eccead1d560dca5eac97b12bf2a045a546fb906e257a37cc6f90df6086a5e9c1ff01c208025e8cb9703f920ee5a2875710761db258cc43516312f3e216843b08622d5a5e6c98710462c240a9839e978b0adc3b74bc1968a14dc150831a977f2d2c2ef83cc850f14041434bbd843217fc04b807180f62da403880ca9753295c5f38a4c851b2cec22e828c8c7b2d2c31e855f058a2f0c26c41b9968a10cc155827e80b7016c03381b896073b747b68ef317462b624a7c2891605209e41382890f0122e63fe88b888eb253c23a479f830a1e7a5cfc43716ad06be0c981ae839f071c0e783ca96f724144d989728f3f1a0c3cf4b23874a2dec1d34afb8ffa13ba3edcb4d0b6e1e5a19cc7db067237246e58dc11b6a2e7c6d949df86e60dac3934971930e23e44bf48139102293a0c9c77703261b12408c011002e0aec15f845907a91c265a6873517de1d0233bc89f0c9e2cf22dfc55515f5152e13b8b570b7e0e82292cb3b0576117431f86da86a30d44292432d86a2204216ec2dd06590a0e1418d8a8a4b152c409433d8a963d6219bc5251dd63c1213cc33d12e209e43848676866b0cd44b883371cf91fde19a8e788bd30cd473b45258a4a17a21a5cf090695097e59e825f0fee2ce24d2c9df1695203e00a89a4855b062c4f4861f101e0ab43c04b1d967204c4280810695831cbc109871f164523ae24c88ea9493208c5d448578b8e215a2b7c5cb16390abe41682ae816f02dc2b745f195f22d0457a85f114910fde1fb8b429487193c59e498390c6260a4a2c19b148524ee4368944905f273c41749098a6e14fc59e873f0cbd1e263c38b4d0f121dec49d4835921220d2447c88f168527665a68ad3139a2b02420c2f710811a1e3438b448d7f2d2c2ef86be8dc71b8c5a24287801a0a1a443c2f10922221a356c9070d59252e46f824511ca252a281c90d13b113b628184ec9777121c1b682a30cd128f651e8b3e8cc311fc1bf82c30cc124b64968b4291d323a45a248b791ee22da36ac7d70da9049e59d80a5024d2ede440887f042d2ed657a8740976714f429d8b5697632be439b4baf8ede084a5d6c64b0eed2eae4298b4a9753261c4c58ba116892e9e41c8b4497473c1c1a54ba1967200fc08349a590b226925cecb4514ce)))) (q (q (ReplayFast.packedGroup 6 0xcd23f7c7df0fdd11ce14887ee85b311cc16c47c3996e1f0a65cccb71d95328665b8ec885070a0c65d430d9bde0c32580cd87197117be2f78b4b160217cc5a04c87886a342a344c8650d110ee61dc8b3895f72bec5a14be79a462d3206bc0d716751f463e88b42824b04945a64b3591f22f62478ca8119b920ae478882a950f2cd45a249d199422d2a434cbe7169912a62548b4c901f0774643479f82c61e7a156c011101d06260c482ac84c3097c1304087819a021a20ac415169502e64348a86816f02e405b4945928a2cfa390c78d13a21c842ad4c91810a3242695c9871431336659d8a9519b22d5a67ec67d10da2942520cb3b152a2902026cb3b0262013267dc1e3011a07fa002ccfd19f600144b1467584ea0a52337c5b70b410ace159876e81570e4414a40a181560482045c0a1011504ee3378674814b2cec09d80a49a5308ac03b82329a4f1e6c5db47b39ba61eca686cd0d0bfd278e42989e29a4b178443b45698ad21eba691cad10e81135633984d4911b219c33e8ce1111a1582690cb3b153a2a9c13e8219015a0114109426f84de0d2a65ecea11979347e13a87429a3b33a412c471799fa050467d44d5893e0b84239871705b213541454d1b930226a44be4d1996022bdc5c6cb4d07022e32168c2d1167529564e58a548f6b1ed433a4005800a1be2587cb0f16752b6e56d8b3a835b2d2c42481ad0ef92c3e058826b161d2d4e43c8c0e8fa31ff43e84a39867a3db2362cc790d891ed668087b48b9f173c1fc44ed947213b2552ccbd16a62a925afc4ef01a22d7a68bc5970af607fa665cccb167532ae4c3886f12e91a264db897083632d342ee8caa835b06c40d6414d829a0522132cb4104ca1a2268acded0619344e04b872297e72d040ee88e28c932fcc3244d119b0a32e2607ca51181e2932092c5bb02491e5674f8cbc85a309ac16846a781260d5a127c24f0f2914860ee85e10a411a2e353868a9a1f261c16a4d0d86b62fe2685c0990e4534260f081e304250f6603b808507b1164e191841b12f9163e0f085930b1d022606980889a0f2e5c1164d058ad236a21eac0a916d50b3631f83d505960b32681cb6b0c7e17fa680c5690f61326e64d8b4c99ff1c5c26a4cf99cea3a2267bced919eb3a7c65e8ec499e7094c0028b1695273b645bb42dd9bd20b72045c08b0ae90f7e1ef8c2d152533c605887248b1f078c2c782bf0425148624c89dd0a4133be5a681290de62b343a042bf857e1dba338c6710ce9035e06b80ad0241194e329871099db274c44c4ceb936e1c1a672c0a716dd338e02880cf1081338610b8cdf8cc60b8a66ec9dd19b71cfc5654cd984d20a52334c66904252b6e0588b0e8b6700fc01b444f84ba113c2d947b98b6e2b6a383c98710de25fa149c29305b61ee4308c7071cd110ee21d8610999b1edc3dc4cb5968a10e418d4cb1961e2cea654c86f14b12c461c785e293c7187c65848e188da30ca0dac98b036922765a1873f0f0e1dc243bc8470ca1147e5728740836b2cf40da87e9168514760b587668a2b2edc5884507959a1cda217ce9511c23a5a15ac381087224620dacccd056a2cf466c8ccd11f206d215ac8f905a906d62838515167e21dc264851d0a3e146c4f18b4b0aaa15146668ca9167a2f5415a8b430e7e2afc565842f036a22e45ea851f0a36141c28e8ca90e7e2b2c28a89e3169615542a28b41113a321c0c0874b0ef21e6c3cc884d196906d60da87910ee10ad65ec8b3a836b11745a0889d016206d4090812301b2315c15a4cb59966085a217caf7168202c42f9842f16d52b2e4338aca885f08fc11c842f168922e63c888b8996708741af489d9682227411f8cb490ef333459e8a630a0e147428f851b19522f545a1873f113221dc6598770996b2d145a0889d047210be2178cb499b3077c5a1873f0ee1335e59e865714ce065a464c84911be232266ac6370b4d333659e8ccd0fd22d0a666cccd03be2cf4667cb430e7e1dc2666c5150a361f6a665ca9504f933260ef8770998f18fc3074cc593161b12415c82d105527fe32c89fe9987020c10c43f587f6086477283f51dcd0cae477832a8bc7178c4bf4cc1909a1e0215acb4104d6211c0c0817905761ca43b782cb056a1de42f98650835b06b44034cbf8be6177c3a042539b92094c6e54cad936625fa655c38109692f76111821a97b705dc0cc48cb8cc6232a5ecc87913610ee62d38c7904af095c65583b8919b00e46564807919a2f6c46847d390361542334c38b0cd10d3e5a58f5f1ed20d3a3c9c7d309a909e65ec8cbf0f2609e22b1c793197e158a3dccbd90f711f0e5ec88068a932f642a4433b97b232fc3c98bdd06750a4e65f8793052518ce65f87930c6519ae65f87930cd50c0665f83008ce332fc3c986708cdf32fc3c9866e866732fc1994259997e09622b4c7930ad10cbe3c9832e80171e4c0058d9d1b6116065ec8793197e2f743e144738b0211ca26ac58109a932f65ec8eb499771e4c6cd4cb98f26366265bcbd91d6d32d63b1827f02ae17fa659c7990f36187c33e8a58865721e41954cb1937e198c46345ad969a16b42e785a8995f214c3be4cad808a00da5cdcb4d0b522e6c2d040a5814a048a655c44906350cae4c58a1885b71e4c5ec8cbf05b61ee4366832a93ff16043ea89fe995312644ee89e31695329e2528db291db) (q (ReplayFast.packedGroup 6 0x36163f487dc9b0709ac5a04bb1969a1e445d84d81990626c26bfc5f70402027c6144b27969605fc59341c9839208626bcc27516a1266e3b885fb0fd21c2c52985fe8eb3266c3ac49838172260c2374d6197a22b0a61bcb450cae299c437875e8eb32b443ac4685968a21c43424a6f968a26745374b9197222d325fccb5717f2096c1014bed818e07f2090cd1f02412d463f4879c94530b2c26e483f96761d0c6a88275015a32c2397c2b101e20a84185431594ba2962189c583030631a4370891086172d144c38c36834b09ac1e840df93661dc40c18783176d013e06f87e90b6e1214027873f0ee213cc5f68b4106de357206fc485009e037c39785290fb5037e6b08b3b1672069406780d11aee2d0404384670b6e121402b8557027e0c2c150873f1aa21404684862f044214740b5817101be1cfc4c3886f195625dc14488c31221037e189827517da32c43b880a70fca037c561431389de13cc3bd8ac300fa037a185cd6116762ce40d280d108ce015c1588557168a261c61b80f10a02299c1108c0505a9037e06f8616834b121402781a50e5e14a43ed41a59ac22cec59c808708ce121402b8557027e20fc1508ce31aa23424109851d02e228a41c881a516a20c5418580a70c2e08641898074907f2ce45a2886f0aae2d146b08b3b010e0ac402b8467009e20fc3068987186e03c46a88a670ebe11b401b8213044230146554d51833a354261bcb45067e219446e8316907f021c23385b7090a015c2ab8797107e338c61b483f8562155c5a2898710de299c6b5875f01e211b441f49658182036c56f431792ca2d12187c7e515850c2e185830f14250c5618a8317142509560b6839084a30954128821884f7355c13d4c31969617746184d779676015c13585989ad735ac5a248b182ce22c26bacc1d0ff21d0a6b9c175164d20fe0f081e3107e084a6b7c1c9147935b639082169ad70cfc43288dd0ed9359e3178b409acb01541474071812601c26b0c4851ac1358e43c8b789ac33584306804f1abd35862428d60980b2d1460288fb0512160c3424d619522013c47e88f711f6245c4db85b71aba2d040c187d10f1a2eda6afc85f0fb535760ee85e107f111962ec84648e5f07840f1872e9ab7097c3f481009a4b2d042ef817f045529165a085df1489217e0ef81dd10be24b250bcd25168114e63c68a1700de31a2227c539089d09ee36a827b160135660ee85b715121632340c7fd0d0116362f0858c809f1cfc02740ab967602f40554a29967604fc0554979833607840bd851c90b32d2c2ee8858827f046c09f833e809f013c6ad804f1ab225e45f58b4511f21b5c5144d5b96721fa439987710f361452514cb3b19c6155c0438c36944f2cec043821307e604bc0538b5093cb08ec4f249799ab225e24dcc0f1042525e60278b3b157e26e43c887710fd22ce447c8b3b00ae119c0438cb1014e0fcc16a898712f126e60278b3b157e23e45a089b91676015c2cc49b996721cc24bccb450542338c10945999676119c56d44d1944e28a44bc89ab1372134460e85989ab3013c6aac8f91521013e0278b390e7e1fa44078b410f221dc26a9cb3b00ae178416880b110221ca2050cb3b033a066c1098729014130de1508c371aa3066c1094a6f968a195c533886d0ebd16665378758809f013c5a2843905fe18346a880f90b32127449c8459085935461c0804f168a10e417f860d17022cec1ac8557174a0a84297819b0af2084c1c18b4093cb05b42fb435980aa225a027c381090a203c5a08791130e0bfc30682b10aae1cfc533886f16be279422c842d062a1db44788b4b13aa1b0416285dd07be013c1ac833e82bf015c23088dd067d03ae59d85ab0bee057c66c8273052a03cc07581fe97c71e1c3f2877093cb219c4798d2a930727944c148e58e6e305439a4127967604bc09348df9676034459d826b0162117455347f59cfe20143fa8e951d2e239474688df0bd22c5c3becdd30619173e24c8a4c8b5f16bc2e744b38efa2f8c2594cfd93d227ac67e4d338bd234ca6a7c1410431063659d87fd031935365b4821898db2ce46698c6c99bf010c66f47d39d461f0a382cc7d0e0a23b219dc33b0fa5352e5a6847d0bba0fe26a4c6cb1cd52e9e5d3875e9a8f20e444f4d1d9a3a19ea6a2c9ef0ebd350e17d82be9a8339fc3658ccc8c370bcc15a426784ce088c30d443b8116084a16cc5c308750a2e16c828a9a7f21bc5284d3d814e00ea69dc5e1071616aa2cfc1df0f0e167a5efc2cb10a62f7a1a5ceef06952e060688b808f5b1fdc74641e783ce1eb269ccad31a1933760c9821a88f316ec1b78478962b178458a482b935e306c2e288371056085a657cb3b019a33724dfcb4b15ea32ba0c6cb3b0d6226fc0c68ce09a6f2f242d04d3584b219ea699ce8d1a633a8c6504baf871a2eba67fc2750455127e2dd809904050b867aa8f691f0219cc24f82d9051633fc17084a11ef534be04386689a5b0dbc13b83da9a4723341094d0d939a2c2a685c9af0bf13376056803a99773b7c7794cb780961872653c45d15fb02c45b747258e521c923e6c47d0b6e1f32476cd9f0cd631f4653813a8e9b2bf43a648b98b761f32126cbf906c23432125c24d0496287242cc013001e2162413c1df11d90a1e0098015050d062e435818b104d1f7e3f488b8866b1f7c19a42918522) (ReplayFast.packedGroup 6 0xf3c66c846d067e0d4c3884359819e2fac15f80f8862732c413a84ee861723bc68542c1832e119c59d4121832e2cec242800d033a066c697408b9a12140404540eb832e2cec02b873f08c2034407587e501b204840cb8b3b0e7e118407587e5090a015c006837f107d0486090810f0702121430685570a5e14dc5a285350a862cec09980d108c2015c0068b8101de00dc2328bcf0d8216b447840eb870218342ab82c1090a14bc29a8543032e2cec06884610e7e015c0068b8101d630cc077829504ea13ba075c48506fe10c42db8b3b01a2118430680571a5e34240b580ea8583065c59d8485001a06740cd8d2e832f065c3f28cce832f065c49687fd1682121400685b710be0b044c3830b11fa0d62185cb41130e357447c83588583156c39f85fa832f12140cb8d5f055b12142ab88f91129065e39f87d1101e2d0206ccb3b00ae347c14a40b78e7e02dc3f28770816f121400680b701b2181c30086a71672065c59d82c101b21a9c0cb8b39016e1834006892d139609d42428557169625e41568caa85832d1467189cb0d810ab65a58b3b11fa0ab42808c1f13aa17742fa8390832f02dc2db84850fa22d0439589cd1aba0dba06cc0b713e627bc2db8485001a155c1858b3b01b20c2c59d8485001a06740cd86a71a5e2ce206cc52f13a6272c52389d7095e14dc25f80d9168a301459c85fb1956261c04c81ff174e23846848b4b032e0b042c384e0861702dc4e9858c816f298c3b880b70c02181c1898b3b0b6e003412f87e916721f6c3f48b39016e0c4c33480b70c1a1fa459c831306151f6e5a2853719c6163c26846a78fd21dc2334cb3b19c618043038485001a1b046b1430b9072261c59d85571aee0c2c5a082c516961c846028d0e89a32d1435e81c30bee1c2c0b686a6816f0c4c59d80570b6e1214006855709a22b4c47c8ac9016e23e402b85b7090a00342ab825f0fd22ce43ed8ad3159217bc2db8485033a066c334838b0b551f6e2978537097e2d144c3886f01322e9c0ff846d03c200dc33440b78fb614bc29b8b451072261c4378c37174e2ce423680370e8609d414780b71a5d134626887708fb72b4c56485ef033a066c334838b0b5519a60f1866889a30c4c59d80570b6e12142ab825f0fd22ce42688485033a066c3ed800d090a078c33444d18a5e14dc25f8b4519f6261c4378ba708da00dc3ed8485001a07843344037819e00da189c5b7090a003418988590c1a1dc43e8825f0fd21f845a0885f1672156c41c89870e562fdc47c809909a2345c0b78a0c90b30c4c24285570b1a23e4564885911292fde2db87d1168212146ae836e912b225442f85b7090a06740cd85791a762d0244ac52f17ee225242cc85f0bde31922c6c4851abd0c4e3b88ad30b6e1214006825f0fd22ce42c6860d0fa2217c2778b41099e156c4c3831311f60d622c6cad3090a357a2adc9e5168a14dc35e8347068201c2189c2750aae0c4c2ad858d030206746b246c196962cec02b855708ce1b0461888590cd22cb46574c8982e635ba2f8cb4d0e6a1d040ef85f098531ff43c88d8497b3077c58d49ab88de1cd21bfc37f1a85260e47c8d389163152440447f1935e320c4bf475983be1dc21a2c533068a1af2227c601089d070e1a0834703851a5613983108d1316ec04c844706c60ea222cc3450499089e3fe822686b3183443789748617015c2338d6a84971fac3ac42278f1e24b20e1c251049506460c88b44832f2d3415680f882bf0d24113414184be358207ccd090cdd03665a2899d0fe22d12027cb390fd2065c59c87e919a900360278b4d001a220c17f82eb142a2d12006c04f169a003424c80d901f223e423d8b4b0e5a2d046bb8b390e6103e606c800d01f2013c09fcb3b00ae126423d848916961ca439682d11681036602780d9169a23e454840d9809e03645a688f916722f6206cc00d091203645a080f9009e2d346c38b450d1103660068499009e1cb423d8b4a801b013c5a6830b001a23e406c8d7716721cc206cc00d009e2d3447c8a9080e317fc0388218801b0c2c22c800d1aee2cec02b82d104d6035c058812316721fa40278b4d0e6603642678c8881e32cec0528d4e81b32cec06c855700ae04fc59c826b05622d14614899d0cae1a543bb815f014a0504078821911621ca2006c983009e2d341ac830b0386133c1508d8716721e6c3cc872b056227744d5800d0c3e33041af49ab84260874237884d0311260e1ac804f06162d340e1879b0f3223fc48082a1099e08746c38b3906bd0d66027830b0e562d340e18b4513062d140278b4d03861e6448088ff0f36198c436892e83871cfc18584cf0ee21fa459c838303860a841ac41c38616013c3958d890ee21f841588b4514ce2d344728ad113ba070c32244cf83b22a220e1cb45130e1c1c43789ab0eda29640e184ce9b17084c31a8a889b13013c47c8b4c9b0f0e0c1acc359042528265a689dd0e590c2e39f830a8e5f267432b84768617013c5a68b411412361c18589dd0e591a8e3f487708617155c59d846700ae04fc0278b4d0f220ac45a582c506162cec02b855708ce04fc0278b4d0f2227543518b3b0f220e445af8abf183d1a8e59c87e90ee10c2e3988b3913aa1cbc1c88caf1aa20c2c67182130d4613ba6c3c04f169a2d043c887d09413013c47c8b4c82bf2d140af8a09062d))) (q (q (ReplayFast.packedGroup 6 0x35ec6be8b3f03a20722119cb41042618d40be823286272d040b9871286072d343c88a9e85ff02ec0618ade85fb2d142198a9685b31e443a542d1969a241432042c186d6215215ccb4d15ea0e22159c37307ca2c7a134c3cb163d08565a588f50bc904f659d861d128e012c134813d0529070e6698b39167633a409b88ec827f077c496400d801a0bac5a282ff110628545a68485001a0bf418182eb168a0bfc4418a15169a1b5c47e852901f101be5a28a71174d01262ef83f8801b01245a6806f11f204fc59d8057157e003424c847b1696070c39685991681070e59c8730801b01245a6806f001a2ce439f86a70e661e6c28a400d801a01245a6813f16762afc02b8598801b01245a68b41001a2774396400d83862d1429b8049169a04fc59d8abf00ae01bc47c800d0aae0b54398882316721d8c1a08331196227540538616838701245a6806f142a21920cbc16d09d6131a0cac28119b5057e23781ca827f01bc0248b4d11f22a42037c73f00de2cec02b8049001a04fc0248b4d00de2cec55f84611aee02940688a9d1682307c0af89dd0e5904fe59c87e9027e0dfc5ae8b4105a2133c394413f890e04fa0afc13100ae155c5a5847b058a18744ea85d309c20cfc1c885e7069a2a52094c8651a5501be0ca8b390fd201bc0248b4d001a28245a0819703be1e643cd8129168a14dc39f888f1af213cc423880302be17cc60a8ae508be070c2d386f50429057e006806f032a2ce43f48129168a14dc0248b4d0e7e13cc0cb888f0f361e6447c880316722d3439f87e913ba2f9c3a0815e842b254c30f8a8114b1070e5a28b4108da2e2c18f843706ae11641ea415f969a2b344ee8b451672187c5408a5914ba254c6778999135a1ddc1dc846d1236057c18f412980922d340cb806f032a2ce43f48657133a169c094804900de065c0ca8b390fd2195c2d381c3042904a65508c150f361e643f4873f14ce09244368a5914f204a2121cb4102fe1a3210acb4d0f361e6439f89dd14ce2f9c436874114b22b3453c8a7f0de5070e5a6879b0f321fa447f8901122e13cc3698873125d065e0ca8b390fd21cfc3b8419580de01240ca8499090e12243968b41032e01245a6806f11e1065e6c38b44832b01bc024800d14122d042678195168a0dfc6c34195809201bc5a688f0832702e410b41218e7216e4387816f028103b64f2807080df2d2c23d872b00dd029629a860504ba0b62037c049169a15e45a0404f81d203b40b681fc809301240378b39009e1e0c0528049009e1dec5a0878703be18345e340a593161a7c3258c6310fe253a027c06f16721fa424285b7009e262c39f8b5d16820b54050c8fd11f23572027c06f16721fa402484850aae183439f8195090a18340278b3b08c21cfc2db805700de2ce43f4804903be00340ce819b18b2199c2d08b5d15562af43cc879b15762afc5a08cbf1aa6028400082b308de192c2d380a50242299c31d875d191205bc0788d7f042a048a090cb450a6e065c29b8b4b16721fa42248193150226fc30f8b790241065e318829719121d920cac52f0a7e14dc5a28657133a335c1f885c1032a29bc436883103223372090c4ed0991013e0378b39009e262c64f40df8f3215fa027c06f16721fa402484850aae183439f804f00de1214306873f0b6e2ce43f4804903be06740cd8b5d0cce17845a0404f8a5e14fc29b8b450cae26741f885c1009e06544188a6e80df012406f806f0ef635dc5a0406f81be01bc6bb8b4080df037c59d85b7024201240ef8485001a155c0e1804900de261c3c7878d032e25dc4ba88f70512245c48888c283872d1429b8ce3089e1af42978607038617dc0b58d2e846305ac2fb419781be048424285570c1a14bc29b8b45130e21bc0cb860d090a16dc02481df0f221e5a0cbcb41099e354c47789af12fd037e06f836e81d705ac10940df8092077c242800d01d61f943bd87830f0a0c4c5a087890c1a180406f858318d2087439e82b881bf2d141a285370e7e1af406f84f306860d1c1a082750bc2090c0b9835701520f6411840eb824201240ef8485001a155c2db82c10b6e0124242898701d6065c02480eb0a721e3414480b8832f2d040cb8d5c85832d141608537089e096c39f86bd0a5e18bc3068607168228742e88d5507f10c4e3bd8b410c0e176c2cf42c1968a113c2db853703be1214268855b0c0e2d043c885a08243066c0ce838b02410ae65ae8b41130e121407581971ab10ab64778cac832f2af4598412183360674242800d02420124075852b0b6e01240ef8485055a1682090cd2f167503ae2db81df090a18342d08791101e2d02024c04916721fa439f8770816f2ffc262404986de065c59d80b7090a00341e78121032e2cec07580b7090a00344c382c10626219415f83590166029c024850105aa060c11088f711f6230c64b8288809321944c38557090a299c59d85b700ae0d4c0248841006e11b438888dd067e0ae410c816d0a1e13121e7cb450a6e338c3dc8d2e8117022c1094353890a0afc6bb86010c0e16dc59d80571a5e163c51383530f7214742d785ef0a62060454a86750d910d6659d8057196209d44964353857e289c2c783f886270b044c385570242121453380eb032e2cec02b800d0e7e150c297886f0a6e14d41898359057e2fac59d805701f212d42d680370bb2) (ReplayFast.packedGroup 6 0x62e00c80790c1d026e08e81f316861e443cc879b155601d4306859919062ce44b78b3b049e2d042ca860d0b322ce403a896f167602640f385850b2e06141cb84f903de096c570819f0136062c1098b45007e0bdc2238a96849f11bc10e8c1b0b5d07ce08e80750b2a15ec2c285970c1a2f2c2cc8b3903e606145908875167602641cb84f904b6093c49182d4849f0a1c0cf818b0f022d14416891f088e10342c9816b0a6e12bc1f541f380ea183425c8b39023a093c12f8b39023a16542cb82b30a0207cc047862083e72ce408e80750c1a084c59f81f2849f2cf449680750b0a165c5a1860d0ee2245c1278b3f043e0fcc0f9821289732cec64c43eb87262bfa0cfc0750c1a2c8459d85950b0a18043038bcb0596067c42684b9109e2d2c06783eb07ca09dc49b85411492135c05d839089f301d4306892505a90e5e03a860d16422cec43a8b39167a16542c284f9033e12e442780cf02ba0e5c5a289c7130e17e4451876889f301d43068b21167621d40c28b390b2a15ec0c58781168a0ac4223815d0b1a0ea225cc0750c1a2c8459d8875109616ba25bc9c307950ace59e892d00ea16142cb8b430c1a0fcc04a824f0ee21f94649424f922e2cfc16a892512461bb456487a9126907ce6718d0f1689057659c8447007e1b0a08ec11d167a057415180010af6165c5a186010c0e183426a892d0f0e1e6c3c880df122e2d045a284f30a6e097c3f489fb04062ce412686bc823b2f2c3068b430b2e16142bd859500ea057413a82a3167e13543b782d51046261c5a285370ec604742cc8b39152e01040f984b912ba260c50b41f3968a301c57f809518e10576151815c83cb010c3ab415d967e05745558aa3002e000400a8075167a16542bd85850b2e2d0c3068bcb125a0b5441181f1073e027c4fd8771122e1bb40598099167210744c28b4507261dbc16581f30fc61ffc44387a3169615943bc81e514fa2d620f9c1f316d5057603a8b3d0b2a15ec5a1860d054605744fd839f10460b520aecb3f167a0a8c03a85950af616142cb8b430c1a05740908ac900022d0c2dc87710eea1cf448b824f073e1aaa0aecb3f167a0a8c0008b3902ba2b2427c8b1b049e0e7c41182d484ab0ecc5b7424f813e1bb40f980b30f522daa0aecb4316722cf43998b3f002e000400a879b08de245c5a4864b168a1d741c9853f05aa14e4411827e824302641cf8823088e2cc45a240e38546131203ac8f900ea2d145a18b3d157a243448789170d4e2ce42238c5480eb2d0c59e8abd121a243c48b80750fca1dc203acb43167a2af4306890d121e245c3538b3911f2026443285950af6165c300860700ea038c3b889b712ee2b0c41184bb14e9038e59d80e31686243448789170d4e2ce447c8b3f02da12ec55f8b1f079607140258aa881c717ec0ff407596862cf455e860d121a243c48b86a7167223e404c857b0d1a219459f85950b2e1804303869f16862cf455e890d121e245c3538b39013215ec3468b3f157216142cb81210cce0954432866700ea2cfc333816d02de2cec5a18b3d157a243448789170d4e2ce447c809910ca16542bd86010c0e13041cf82b3163e208c22383910796071455f866880eb2f2c30386010c1a2cf455e8b3f1686243448789170d4e2ce447c809916762afc0b585970afe2acc2ca857b0c820a8c2668771073e19d422088231676026459f84b7163e32440e2804b147a09f40c084ef01c625dc03a83230dfe057456d80b3049e152a34fcb3b0af21dc44db85fb12ee2d0456180c5093e208c5998bbd047229d435d82770b7e12dc4ac41219686243448789170d4e2ce42bc80b916821c4c203818102411a3647c82a9056519d612f82028c832cec28086408cd32cfc59d804b14e228f413e818101c61bec03a864f11ba1c42333c59716862cf455e890d121e245c3538b39013215ec2fd81fe8c83084c028827c8c77024404b83f30725093611d824c86cb02fc56f424d847a09341ae83650431185e41183cb096a0e9c04b8b2e8be730bc56f45db82fe09ac11b45d195221d143a384068b5f150c2ca857b0b0a165c306857f0b1a084c1ed83f3064602544bb818310460e8a2d6c3c3042e101c348459f82361b1a2ccc8f90e61150e05380ad0a85163e59d812f1a790a1e05682868b1b165c2bf83e90a850ee65a582bd077115fe05682868ab70e7c18d809f0d8901fe03f86308a870fcc10943c78ffe0f1a29ccabd0f361e643c88c8315c62b3c5a0896f06462c4c68144458d8e2c24222431396762d04058826b06262a9a26ac88305e22f5a1a7cf5f1eaa3da41a78f8109a914d647c898705a9145601f8501088e262c5248b1d07220a94638450f90ca25c2024c0491699028647c80a1169913b66098a4e89a3020c03983da896b2cac1d044259b4e10946e1899e895f007c00c80a707960f6a248c9af10f2214c463446d84be077c3b8436d86da0b0c363446587d2029c09780ca88bf0aac1d444598bda0f82227c2bb114910f630e83df843217fc5ed43d98c3e33821eac2c518590f3e4d28ade87730f7c2f2438b96960b0c24889d087130b0c452437f969a23e439a422f968205cc11d822f045a077c455435987060d121a9cb3b025e339209dcdb502750d36109883d18650d1638f8d8a86871f043df43419cd23502198c43d1401074642688ba8393)) (q (ReplayFast.packedGroup 6 0x181c5e5857916822cfc0b281330f3624b43b8874f023a027c04c83ab0da21bb208ec239168204cc3cd88ab043e0b54411896f10ca220c1008bd3049a04742cc86231671047659f861305aa208c25a818b073e0a7c08e853304ed08e612f89fb03fd04ce641896e81372d0c0228b3b167a183403a8b2112de21ec237809b13f61cfc3b8409b81362cf42bd8597168604cc12f87e503fd04ce5a1804516762cf43068075164225bc43d846f0e7e1dc2022c1331672026402241d181b60e42022c045167a2d0c3c385970af6026c0998b39061e1cfc3b8416180ea18343938323167a083c2ca857b16122ff459e8b3f157e16542c285970c02181c30682c9095e16bc2bf81c507e6014451e864101820e4209ac39f0d5503964c382d4808b2d0c2cb857b167a026c0998b39061e011459f8135168a165430686010c0e2f2c2fb8d1717a614d40b082a301ca354431c81e71acd0396306807501ca208c16a40e59796181c300857b0b2a2ce42cb85f717a62cf4306853502c20a8c59f8abf0746190c2df80e507e6012c58e80630791058626284c7073e14c40b0844116ad038e28680e31aa1039664884c709960aa42868505043203241b240df85620abc58f4045826a2d140998b3900ea16542bd860d008a11940428b0905a901165a18b3d008a18e409a8b45167e04cc59c809b00ea16542bd85850b2e1834300860707e608e41f98b43167a011439c873d0c7204d45a28b3f02662ce403a85950af6165c30686010c0e037c131828703a2083c55f8ad50e4e0c8c56d8b411a1a2d2c07080e50acd098e306857b0b2a01d409a8b45008a2cf431c8b3f0136165c300860717a62afc070804b05aa2c241e581c50b7e323a11cc20115aa0a1c11c81d11a1a2d2c55f8567038a2c2416a420f8e4e1b9449641d18e721cf402882130546343c355839e81c31c9c6008b3f12ea2c242df81c50791037e59c879b0f2211bc2c18b410002037c58c8320808b04d45a28b3d14e22cfc0998b39013601d42ca857b0b0a165c5a1860d0c02181c5e5875d0086193c3b887870f361e643c8846f0bee160c5a08001151224d44f281e704d6093c280834503a203841078b7b0c7e01120e8c503059621ac59f8b2903a1038628182cb10d6000459c8263169617945968109020e0384411844108120b7c4be89af1a41098e43581d0849f0fcc03a85950af610242c98987073e0a8c190412d96320e7a022cb3904320e440228039025a1024083413582662ce42c28597049e0a1c04c813508ca0fcc1318b3f04732d040588b6a826b04cc59c84470af6165409a808508bd04d62cb81331672093c14385950c02181c5e583f30726098c5a08239047608fc126813500220a7c3b78689023e17fc29b8c76872b2ce414f82a50a0208641c88ad6826b0e4c59c84470a02084c5d0803f026a0e4431582a50649098e57b8b4b110e084c6718b3e849f04cc59c84470af6026c63f80750b2a165c5a182630bee02645e982cd15922b4c1cf829f049e2cfa190cb3904760e52166cb39013216542bd8b430c1a1804303879b0f321e446418b4103ce08ec126823d07e60e4c130882b059a0e6c1e582770a6631da166c59503ce111c03a857b162a0ea42c9829f0a2a084a131c78715d9098659c8447073e0a7c1ca413386422d0c59e87e909f215ec04d80751686183459e873307d61e6c3788b4518fe1e445a08787156a1fa42ca85850b2e180430382750f9e11145a7822b047208ec126818102662d0c59e87330f362b8a099c4b905aa2b3c6418617064626dc1ed8d2d026614cc5778ab1053e0e6417b85af1a2e098459f826302fe0b3227cc73f09e50c863068598859f208c3098b45168202c45f9861716d62d2c1268acf164220bc191813306410b3616782cc89732a6462882cb0efe230456744458f2202c45a043eb967a2d0c39f86a6872b079c1d1839f0426054c10c803916390ace41182d483e7153c5d541ef8afe084c46683cb0432167c58f419f8556301a099c061006a048a08ecb45072631ec10940ef96861ccc353879b0de1026e0cf809b023a01d459e85950af62d0c30686010c0e2cfc0f982b3167e07bc0cf811d00ea2cf42cb860d01de00641f98abf02662cfa159c2b3049e2ce43f483eb0122025c31d83f3042601442228b3f038a0e641ca8a3d1552156c13f80bb0c2d111616a882305562c8a1f5c60d167e093c59c80750b2a15ec35c82d4872f02ec0618a3c849f16542bd809919c6093a159cabf1679093e2c684b483e72cfc0f7819f023a01d42cb860d168a03bc00c83f302662cf455f8b3e8267219456e8b390afe04c432040ef823a026c0cf81ef167e2cf455f8b3f00ea16542bd860d0c02181c4328add167202640778593161207141e5858d0176014451e40ef8b2e01d4306886515ba2ce42bf8b3f0b2a15ec0f98b3f0b2e01d4306886515ba2ce42bf8d510b2a15ec2c286010c0e029c2a183f300a21904099824f0a2e151401b827701de0e8a127c0cf167e014417f80ab07960e8408d844483e732c402882130b1a0fcc1d18411153907be30680751521067e04d811d00ea183459d8b21136e25bc16a8727110621ec59e8b43167611bc49682750b2e15e42c28b3f0c262d1441185950af6185c00c83f3033e084c01c8a96831712d41cf8153031608620cfc2ab10c1) (ReplayFast.packedGroup 6 0xa3213fc53704fd0b6616c8b4c87a702cc12143c393562d321d4c1bf00ba311a1d3c8e516990e6e1558570872f2ce44e180ec872b3dec7d989fe86cb2d2c2708b9309b9021659e8a670cae12b2031c06301fd01e6042807904590c863b880b908dd0c4e59e87e917161d72187cc7906390536155885682930a7c1cf4147829205340a3861c85bf2a044f142cf8546131a166c5bb06ee0e7a132cb4103ba0992157ca8113962ea214cc9dd040101760df805d051d0a564db8182850f13cc5f484ee84ef13b452842638932121423e895f1409098604b825587d20e8a127c2c30c3108e649c8a35042508d64e98ca283cf08d45a0408f811e079a107c73f132908065408879175107be2d383ab0eee027c198839e83170c8c22e897682cb09d41358b43144a13ba0aacc1709ad04d639f8b3c825b0e5c0fe80c9017e28f2090c95112ae2d6203ac82910a101163068045167601d4548411d87a206fc02e89a481df0ac41d04045808a2cfa072cb410bfe08642fb80bb15c1038e14c8bc481c3086415383d281bf2ce402081310205031e0e18c7d018328c40e440ab8542191a022c045168a031c04c80df01c20fcc0228b45018e111c671811d0af616145e580ab043e084c1c9829f018102ae07083f3008a2d140638447023a16542bd85850c1a2f2c05580e301c20fcc0228b45018e111c08e8abb167a15ec2cb8b430e7a2c343b8825f018a1b0c1ca804118e1038e1e188371696067c155853701820e7c62984d500822c72070c0c7012a01145a283e901bf111c2ca857b08bd031e0228b4501562ce2060cb450a6e2bfc3b1827f139a05540b040ab967a047455d8b430fd2333a022c075167a1834022821f015601142cb857e81572ce439986f0808b01d42ca85850c1a01141f98727064612bc4d7409b813e025420e404580ea183407280750c1a038430686070c0215ec2ca80750136011455d8b43167a030410788650156151409682130a022afc58c805107460f9c66540ab80ea18345a188651796181c30085850af6165459e81350136011455d820f0182037c06380e316320e7c49880f7157e02aa071c60d10ca2f2c3038601168616142bd8595167a01d409a809b008a2aec10780c101be031c0718865135e306c2e2828081c71cfc55d8075167a16542bd8597168618043038b1907460e7c49881c505462b7c28080ab01c609d405d830f0e85038e2ca857b0b0a165c257857f07e6084c46682190796167c1d340e1967221bc56e40c78a1a149c6a88b9501c6217415183a1073e13340638499156d031e06383910822095206fcb43167a03044e68b4b157e037c6a88b43018204b206fc54f0e4e26bc06f83c915be012c0ba8c408183027c04c841c81372cf45a181d1167a030455f8b430b2e15ec0b7871b04722f8438a818b00ea16542c2860d1a2e0594000809b0c7203bc317877116e22ce45a086130f3611bc09082610b06244432782b10eae22a204dc0c102ca15ec0b78b3d0e36165c5e9820100ea16542c2860d1796026c16a89cd161225746488b3d167e2afc03a85950af61804303860d009603820e8c09f013210720b2c57b167a01d42ca860d0c02181c6a8809b042601446a88abf139a2d2c2b380df85aa071458440c1831605bc09a8075167a16542bd85850c1a2f2c06f80e31576083c0608b43013e026420e40c1825a084c0288865135e2b742578b390a022afc0b2827d05520e440f785050996030451e81d1052907be55f80aa831701d4306872682c32d2c10c861d1ae504d6306807506461c9a04dc11d168a01d4306809b06461c9a04dc11d168a1834432857b013605bc0c58597167a037c38d8bd3040201d42ca85850c02181c09a804b05aa0b245848bcd095e16fc0e285f2826b037c03a860d023a2d140b08b3d0316026c38d816f0b2e15ec2ca86010c0e04d20b0cabf167904d65e980e081bf15ec04d816f0b2e01d43068b43023a2d144328add16722cf406f818b061e1e6439c877081bf01d4306811d168a219456e8b390af6026c0b7818b0b2a16140968213026a037c1f4860d0af6165403a811d168a062c09682131796026c0b780e302c22194164416180ea18345a1811d168a219456e8b3912de062c04d85950af616142cb80cf02c21e1c3c8867f1682093c189416180ea183408e8b4510ca2b7459c809b02de00440b08d0f02c9037e06f884e826b08745a1857b031601d4306811d168a219456e8b390b2a343c2378161026904b64328add16720a8c687812c82c304745a2860d10ca062c03a85950af607bc1548051002201d4306811d168a219456e8b390316026c0b78b3d0af618043038bcb038a0b5455f81611552132a0f7cb0912e9062e08e8b45167a2d0c04f8099083905961f985950af616142cb8bcb098a131c285850512ca07ba055c5010426014405541339de22dca08ec11d16762cf404d857b02de31fc38d8597026605945a181330f222d043068b3d013615ec0b78c7f0e2a1e6c6418ab5023a2cec2cb80750b2a161430086070b322d244b982c905aa0c8c05883d70596062c59f879116821e6c13582ce8317245c10b864b167e0b8c45f893c82cb2ce404c867f17a60b32099cb3d013615ec0b78c7f0e362d0c2cb8239199d04765a185970af62cf404d816f18fe1c6c11c871500ea16542c2860d0c02))))) (q (q (q (ReplayFast.packedGroup 6 0x2d342da847d00910b4e29f853704ed00ce48289af10f600cc4bf412b81a2284a019c12b00650ad64ee81a595022932095c18502c61a0c59e406786d60982019c3db168a21ec5a184ed05f205a40b18ae31046214c4d7890513ba2a0452c853f061e01643318b3b167a0ad443d8b79167e2cec55f89dd09da05a40b18ae307b62d14482821d0162057c03381a502fe11ec2958a3d00660c8451540338066134c1a44033967613245cf82a10e5204ac019406796762414058887b167e2afc54089dd09da05a40b18ae307b62d1457a821d030a0b4c0c08a3d08ba2b6c06b880f02462ce41a2810d05b2019c4c58bd90542172c42386b4856b2d040a88a2b0fd2183415a8b3886430e3419043499a0e08aa187cb45118e234c1718349061d13b60c2816313ba2a0450744cd83be133223ac6a908ea250a26acb730aa23bba267c36b13e10f6e1ed8b42899b166c3a543db98360dac43d89051436264459c83db0e8e135459d8099099a306c5118c1b030a058c0b48a4319c22cfc2678abf1679135605c8b3c899f11741dd8cb0899b21ec02c89051436214c4d782e311162a0446944af8e7a244222dcb4d1a6e1692073ccd301ce334222cc831113d113e140820e888b26dc28743118c160c4220ecb4505e606e2200cb4505e60bf21d5cc7907550fce2038b4c8623116c18843eb967214045f843e1984a2e940cb43d98cde2d321e9c4a50f962d021cbc69b133a1bbc32b87e90d9d0d7e4b282ff09850d3e1418d5705090d366818b4081e31bdc07843439ab22d3212bc25716710c860ee89da85f719f41ec423984722ce2177cd51069906460c88b3c81f303e45a642e18d462d0a16fc16305bd07e60fc8342834b069459f4075939e01d2113c22716850b5e3538b42825323bc09442a59aba2d32143c6811675092e5a88b42846f125c4bc421585c20d3a0fac8b91699079e5a6875118161cd20eac287168506b65638b4c811f0df4047418d94e6092a0afc489099d05465ae8b42822f1f345a6410d976a2d3204ec01d0032072204dc023003e0722019cb410c6a079a017c18d042d004e2138013005e2f1a009c033168a0ba40098883013602742f785e10bda2d2c54089dd0532295c52681ad0a7e2d0c4f08747080e057c01e8ac70d2221340fa89fd123a0434403409d8026027414c8b3c821b075416b40f7854a0f94591409d813610a459f802f00662d1417a8b4b168605fc4db840b013a12644f489eb08122cf439f80f70e26043439f8be2821b233c086873f0d461e6c1af410d9672315447c810d0f36107434c899a821b0a041ec866318f21924509821902a2196c374827507a5027644180131686027411a8b3c813b02740198b45085200bc17a8b4b168624240868b3f04d609d404d8b4b02fe00cc5a289b705ea00bc2058429016602bc05486eb145e23d428e816b08122cf40d0873f1af210f459c8151160904363268a2f11ea05ac350409d80662d144418b3f005e0bd404d8b4b168624240bf810d015e02a451788f501ee10246468b3d0e7e25ec1d4809d0d41043659f802f0136090c07bc5791679026e5a18429082e2cfc222802f0026109c20f888301ee043404d801305322cf204dc09b093210242ff409b967e2cec0588b4b021a11140bf809b0e7e2cf204dc97b013617fa07bc5ed16960a6459e409b96960af426c815907c100ce4418b3f002600bc0198429082e026c5a18b3b088a12b407b8b3c821b2cec13580b116d608dc2ed818116962a045ef89dd1a321de207bc0b105321cfc1078401169612645ea85ed07e5026e0178427178d00ce0178427178e2d0c4418013006627741078b3c806700cc5a1874900262d0c04d8b3f110610a4213802f178e102c24c89e913d6102459e8b4317c60c841f5825f13f6171c1cb409b908a2cf2019c02f084e2f1c0098b43110600cc4f4820f167900ce4418033130e23e401e4033967e004c5a1803300b203dc5838b4b02fe17b42058883167a1cfc1078a6710b612642b081bf00ba27544d2809b147503de441874712222cf2019c013084e00bc5a18bc701ee27a401980b9167900ce583803281ef2d0c4418013041e2cf2019cb3f169605fc266828f04ea24b459e402f8026109c20f888301ee00cc01782f5168a0434540811709322ea459e41178f8a0a6459e410d967e2d2c5a1817f03be13341478275125a2cf207bc427083e18d408b87c5167e004c31a810d022e0bec1e682ef168a03dc20b840b083e10a444184d509da2cfc1e68017000200540ef89dd13d608545a585ed02fe135c5a18459089e19f404f86ad095e1bb2276cba91679135631a82ef168a004c59f810d022e0f342008b3c899b2f542388b3c897333c459d44af8166296a10acb3b088a12b40588214889f2414487896d080e113c59d888d11950f365ea8a81169617b41e64459967e12bc00a8b3f08b223e46758b3b088a02c410a8845167912be25689b70a1e1162256cafd167511662e3839e842b27745a585ed08b20854041861c88cb010c080401396860c1c18286350025111659d826b051910265a585ed0be9004e1838305167e1024009834487d726dc05c83ea883b089c67f892c82bf101c0af440985e62d1420f8429107a0e0c0578575013e107459e43f38bea176c4ea8c4287d7101c61f43db91de34aa146cb3b0162) (q (ReplayFast.packedGroup 6 0x1a9e5a287570e220ac444946a38702237a34fc1dd132d1a6e13a892c893b0dac07b4171977e2cfa0b3c16702e212743b3426986de09a204acb390a020e4404a8ba0877b0e041de412b82562ce234ccaa50f29185602286148d230264606443b857610ea344c05f00d202d2268cb3b014e13445b74601969a18040d7468380c22b12340cb4d0b6e11f40ee80488cfb16ec2d28045091e16aa33dc795197a1b343db467598fa19be04e877319e50536223814c8cd318a468446678072084a32dcb4d0b6e352a329cb430e7e136a2b8c0910ae1167e2cf87608c9b2d0c5b287d089b72d1c5a14177969605dc27584da8c93291c4ba42418f8e09045a043a986de0ea2323cbd50a9e303a31dc48f149d18ae2db82a48c53111c0a4428193d20a044f58cb28a0f2ba42834619884a34522d2c5a517960fe213ecb3b09d213ac1c8845d04fa2a7465b460f936e297a2bec9910af9181e19189b7196104860908ee48bfb1cfc59e45a186fa218222dcb4d08b616845a58499090a06922fdc7f310021b3474645f38bba311214dc29b0be517e6194867a8adb180c3048b5683f3236446b81f90ada1efa2f2cb45132221945a289c90f9617e20e5c39103960af42f245f98782194c41945f380460074134406780ce1b8a2edcd711a2117066ef8d148b7f0bc43b742038132080c24f8c3c8b5f171c4f245a7968a0bdc543459780ba26940df451791fa0e044ba410382061b6428b4595998a2ce22c1cce909fe334a2bbcb4508722f0213fc27f168915be5cf85fe83232d144378b3d168a299c0c844bd9b82375a0d7cb4d06de12f20c8cb39168a264432b8cd7032206ba2b2c7f90fb9154e1b9836f10d114e648b8c288a5f1dcc29c450586de16ec25a43578e7a101a19fc357067d13d607b887689e3298465443a98bba2cda03bcb4102fe01745228d2500ee0ea2147c7e90e7e1f7202bcb3f00ae2cfc0bd855f051d01d610b858300e9114624c85091929052604c85bb0291110e4bb8c0912e90f464378a6104ed04860908ee6856b21e415a43ab90f20eaa1e2c3cb09690ebe5668c1c8757174415a43999676012c645437f8fca27ec649436994ce1592198c88b11121d7217ec7390e7a0a7e2038adc81e32ce432582e30eee016407886fe84af0eac12b429d85561aca12ac36b126108be4328442836b14dc0da852e845b0a7461d410d969a277408641ed90f20a520e5cb2d09e213d454a41bb96861cfc2bb41158b6a27da03cc09504a9019e5fa871080ab264c5a5404782ee137a016cb45005a14dc0ec81db07262d0c155804711f2019c17e8c79167a01e4543805480f32d1421981d903b60e4c29b81b90b8e0aac38f8a8f03d605b43914067808e23e4033882305a9019e02388f9168a00b41558537167e07640ed839303ba2d0c0ef8a9718f2019c24c871f06fe2a1c491892b08a22cf2033cb4503b2076c1c98a970b8e0aac29b81dd03be2a3c3188b3d03d624b42bc859904ea2ce416a803f1246084c1d38737169617bc0bf8bfb00f2045422f40559672262c39987e90b823602023cb3d168a00b415581df00aa121c547804703d901565a181df167a2d14155853703b2076c1c98635150e2ce439f82d6808f2d0c2238b390e7e0b5a016cb3d0b2e00b40ec8367168a076c109829f08662d0c2bc81df125a00044e98b3f03ba0e2c15c8595037603dc1f48047168a077459f81db03b200b4109838b03be1654000890f17b231bc59c40479136072c0a4809f013227ec59c8b1b0dda02cc36e86df0da208bc4088629075608644b48aef06d20f12016c59703b607645a18b45043a0044016890f121a101c59e891717b216e423689fb047100b62cb89d303b2076c5cb81dd03be011c5a181df168a165c02a802d004a2cf42fe8cce80ab2cfc5a2819d03be225c1e88b3911561fa459e4047936e2d145a1873515a610cc5a5836b01ee172c03383030e9617bc59f83930aa6011c016802504322cf42fe8055168617f42dc4055845e02cc1b58b4508662cfc0ce821d00b2011c02a802d004a014437386e9043209d41128173045a0cc41d78c2b0c0a182c0e281bf17aa1414558831b11920e6431b86f91741154e5a28b3f1686225c59c8b3d0e7e0b5a198cad30b960cc42b7809f1672154c31b8217190620922cbc5970b4e2d0c6b18b3c8b4f2d8459f8b4b0c6a076c6a881df168a2d0c486890f0cfa1dc442d83d1005a00942fe8b3c8b3f2f943ad459796862cfc1c58d631679165647c89d8823b2cfc5a5817f0a9e0e2c0548d51023907b60f581ed14e913965a5854109ca0d922c6c0d112e501f60b580171a1216dc03e42bf85420afa1dec5dd077916161448d0e8aff10d44e3457b82f610522bac72f168901be327806e8acf058c2c184ae8acb21bc2a5455b96861dec040454b8e7e09da2a2cb4d0c1230822a1cb3b0d6226cc3fe86ea81032d0c39f87d080e701cc040822c8a731dac5ee81c88a6b2cfc2ae817f00b514ce3c88b668a4f243448784070d06204a259c4b31695145e54d871911d1145610b884b18d50ea61d48175043114364db8865187d0cc61d184b506622d14432803c8a1710d451d40758d5e01d227cc5dd06de27d2276c2811699134e5a5847b0a9e275459d85f502c20e4425bc04b04f90f6e2a2855516ad0c8625b83a281472d2c23d80a2861f) (ReplayFast.packedGroup 6 0x111c1d245a7968a0aac2d3477f91f226c2263c2b1098d064639f81908623334c194426d84da0c423bdc823086a08ba3b9ce69168a39fc3658d328a170264285430f87960db20a3c30f028e2cf237ac57718f9180e73589c48aef2cec09b8ce90e910c3e1878603169a2cf43f2857703be333a301cb410ef62cf43f28cce8b630c8c1c442958c1a219414a45139b061dfa1afc27500ed0b065a282ab0a6e0dac1798433083a01fc35a848709120d7c28982c08b531dac3b987e688c33b444108edd0dea118437c4483969a180c2d885a8861f2cf4428830f0e7e1f94241484f93961ada187c8511696213c5a6836f03ba0c3a392cb3b0162117439244839992120a42ac73f14ca09da41bc5b7106e0382428cb41167a1dec3f28cce905f2d341c086611a12196a384ce7f0f5a20ba02ac8f500a915ee5a584810af50e161c083850e11213e0a38b3c909b39d474486989083084c0568a40907f16dc1f048378b6e309241acb4b057a13a426c42419b9609046e448338046008412248318032006c12243f784ea0fda417cd311a921e5a3f3cc19039119a60f083630cd11f8e75e855118e9001604d80048f3f2cf46ab876b0f3d1f3e20389748f0f19ec762478597aa155c46847839b6a1f8c5a0461f968a0ba41a3876889530c8c4db89a2890721e454082b5090612aa0eac4a9167a1cfc0ea44a98fce1dec30f87871682077c254461f8fce1dec30f878703be2d045a6836f061d187e3f3877b16821f3c3c287830f0e077c5a5861f1502293424c84aa905b1e5437c46958e7e299c528453590de14d218ac73f062901b624b806c8baf175c23186948fe71eb43f947979ce61e5a3bcca810ef11f8e68287e28ad334142b447059b4e1c1236bcb4b0bda1b5a2d4c5dd08fa16a23cbc6f30f2d1f9e59e87e7199d20ae53d8a5d14a120a60138a96904b2284454897690272d342ee848f0b5120463fe8d288dc3077425446518dc22cea309c5ef0c261942315c62b16991ebe43187ae8dcf241437345098932142429f865e900f00d403080b48dff1bfc5a648018a6e14fc2fe8a4e8f0318743c04739939a1ce23dacb411b6a12943da47f78b6e03b23f9cd3114221bea3f1cdbd0fb7129462647d9935e2a2a2e6c5d70b9a2d5a3ebc19d167d16b62d68b4a8f9b1c0c7688ed88f97309462947c7813229b23e2c0af0691028e5a5854f0145124654084908c7f0c8c4db89af162618fa3e1cb4b08fa17d23e0ca91167501c6010801f0032097c3f287e900e22ce23dfcb6303911ee63a28a4e882f220c191841712e51bc673986f08397072c5a5424b8e7e092a373c9910dcd1ede73a8678858310cc16044dd969613645e484dc8f630dc462440dd81ba2fb23d7c82910690f562ee83d4848b09145aa476988721da23d4c2c50bda119c62747a3842623d40b586a08f3f34d468047979a621bec230c6cd1d11013659d846100991e3e74b88a68c471e6c170424d8c4609345a24789969a07742b3456f847a18742b744b7967604c425b478188f613223bfcb410162238c5cb8a1e8ef3187c5d4477783be09d4277432986522c046b485f88eeb1cfc59e4769808223a22bfc0990afd1d9e5a188f08ecb31f40e48d008ec315a462682dd0eb7129438c4751886a215a3a7cd5704b11d266ab86d48283215c2e382a3028205ac49c474786d627da39ccad311f22c2a037c06f16891cae3958b428e5f0dbc397473586de1774684867c824b2d342ee81248e5f177c0ee867c85130a24398472b922e136a393c7eb03f10f261e48b3e8e4707141e4c1bf079205d402583ca8e3726bc48389728e3336cc68044cb89962e942634713968236d425287059b7a1df236bc6d7169511de5018a0b08ed1bfe6848566814323e45a685b70141096612c8b011ad234d2148c32f052103c613a80f08df73a9465046f99d4a32e237bcea50f851bd67518cb88bf71fdc2fd46f38fee3a3a2f4c5e90bf51bc62f48e8e861b375418642dd9baa0b721a7c34f1b550a0e1418daa8ddb0a0c6d6400b8506002a2b1c5630f5d1b562b187b08c2b158c6d4432986521b5221dc3290fad096612c86d4823b1ca421d407780ee2cfa057c0af023910fe39f8b3c83ef07ec0fb820d168a10fc43283168a2b320c28a41678336059a283c507169915de30a8c80860b0c142bb437f95022952033c06716890b9e12f837e857f0b9c15f46eb93ba2c2a2b3cc61169905a60b485668d9f1b3c5a64147828e2d0a2d2c5a51699133624c84cc80fb003c03e46e990ca261c144803c8dcf219450c461b8c1a186a372c86f0b890a7e437829e8c33172c4dd42918672186414846e394ce21bc527455b90fa156a369c2590fad0d9e1b3814c8da3274c35b455b8cc61e7a13dcddf08e60d3c00586d10da60ce46d58d9f04f6156c59e427b99d2096413d46df968236d425284bc8daf05fc31e46d39b6a2d0400584a50fb11b460058dad06711b3e4ee83028d930e4408546c5869e367c0058dab06711b061bb814c85bf0b7c30f8a810ad629322cfc59f167906b62e585b7035901b60368031042519ae5a585dd09a504ee335813a86830d045a245359322110a0a3c7e5113901ce0a38b3f168209b40bf853500e6187235ecb39089a041235dc1dd13c9123624687b882771c1409d46b1968a0aac543429785420a5a356c3e51649))) (q (q (ReplayFast.packedGroup 6 0x1fbc6d38b3d0556171c75e8a211e961acc1b5855107d212740e480b71f0e2d0c3ef873f168236d428987131ad212942f683371af2339c2f48671117613d412185491cea19e43cb883107761bcc34c880b1da21184762832d1db20d2c6ef809f0eb63d8436b87bb190a39fc10a40b7855614dc20e8780815b2cf403f8b390ab62d843998406813f277439f873304121de2048c55504d9021659c807f166a2d2c04282991679021604288c708660aac1bc8b4b00fe000c59f853705e61074200876318f22cf404885791679024605b871f004a2ce45a083790e3e2d0c0ce854d0a6e0aac2e3836b07d21ad44db81ef044a05b40b986ef0c6e130c4a5884901b61ccc0e081bd0f36320c3c240859672021403f8b34810b01fc5a580ad167202145a180030122231c15585c700fe2cfc59e8c390a46327c5b085d1066e09fc1b98d79013d02b61d58b42813f211c30b4091810a121424c8b3900fe2d2c5a18303121a243c29c8b3c810b01fc59c8b3500fe2d2c00188c70b8e0aac59e82990a6e2a3c0b58c3916c229d41b9809110f501fe59f8b3b00fe144c59e8653167101fe59e8b4b053203c424c807f16962ce45a18b3d0fd22cec00188c7167e14dc1798485090e1224394808501e2121424c8b4b16862ce457a88d3013e23cc322879904f1027e078807f090e231c0018b3f06f2171c6a881b8810b1174042872d168209ac30484ad051a02c438f82bb0c6a04746638621108e08642f585d5013e02b42ca825718f22e2c0a28143063e10dc1ae8b56810b1224242849906f21c7c0428609168106e61608b3a81e32d2c59e829900fe231c00180b785e614dc21981b8815b2cec22e82a1054e1ca408e86da80ff2d2c59c8b43167a1fa459d88c7167e166414c8abf0b72171c155807f093212142448085168202dc1c980ad03b6211a05bcb39168616640018b3d169601fc24c8299090a021459d8b410162231c3f485b9167e2afc39f8879066e1da41048847016e087402884070cda12a42088828816f122415585c70a6e1c7c3d88091078a1ae40258c570dfa25da042c7e90b72136c1ab830280ff231c59c8b430b320aac2e38b3d16960a6429b87e90b722cec0018b3f0d4202dc0b580ad0e7e194c4ee8a8110f21da45a08a5900fe309c5dc8449043501fe058873f16721fa403f844912ee1f3c32580f1003a0212056cb3b16722afc3f488830726024453a80ad06e211241e287cf03160e645d6439d8ff2178a10dcaff012e0e72042c3cb0742185c60140039672233427f88c7167e2cf43b38b4307e202143ef873f02de35e45a08337169605fc4338a670e7e158432b85ed048620d443b80030436171c46b829d108a11c41d9849907990de6155837891af11ec547421b933a0e5c10d48cd967e2d0c46648d38f36242c3a548cd96722cf43f48b3b119a23c459e48cd9696144c3c8873f0ee11efe6cf8b411b6a12943df44d1967611742688c2d05861ca2465c8f70e551efe3df8c7c915f22bc38847458f321d143b848c98c1a12145cd4525869205cc29248c783222d0a461cb410bda233a45dcd5719a22ce45108563167a31343d98de10daa1f7c6da47818a6e1e020c8cb39167a1fa40c8424995a209223b0cd9f1aae0ca46d38b3d0ac60ccc6268a311b3e1d84626826187a616a212ac36b0b8e098412a82188a4f299c29386e291731e443e843e98b8e025c1f4836b074121363f4873f02a10cde0ef81ba842b0cdc10a47f18506002a0dccb450b8e0aac0dc8aff016e344a1bcc43306f1147e566851e8eb7334459c8b3b19ce22e2186c77d0eb60c3213cc98b0fe1085613c82148e2f213476244598bde1784322421b8782116410d413b8e2e04ea2bacb45107229c42ba43959efe0e5245cca2105b50cf67aa833c915727cc6a2457189422dfa1bcc3790ae1085640c8214915332147bf8f531ed20e5202acb4b00aa084a1cac81707290d6e0a38b4285cb0d6c17245838876160c36948a5855229da451c09913851cee1a38c768d0f2d145338913122a1a1a293c73b0a4d228659d845d06a5227e59d8ce9026e158a003c007176522763c9828a89c705d427584e29137284c5be8aac912b355c19446739f0e19ca0d2c87903491efe68087bf0e9122365a28867127d10b621c8a2f0859222e2a7839318691d962da8c70880b11ac4ad407f94c6299c29f807e87f73af45bb81331dca3b9c1fd87bb080a1d941a0474d8ffe1d3222fc5b508bd1d0e13a8742809b2cec068804c9113126423e8a2a90fb1c94145487b872601fa43ac53f0ac121ce6ab825890db206440b886b89423d7a431cf5310c521a673f88051a9217a219bceef066d207640e8f7c867b0cf47b7481795b2205a431cad91edd203676f8ef486733b74406400b80160ce2197c32f06711f267d987c88fab3ecc3ea47939f661e4a430cfb50f91217e7da87d48e4b3ed43c946fd864609d437e40f1864603c20a0cb87028102560088094815f2e0c057426d8bd609b2304c0110e49175e30485d68ed3317c5a146238ed22d12104c623168507de10481f68dc31b845a6434986922d020b3c1e102cd158e30a85628fe71fcc38446158652185230ccb4b09be1864265485b8a12130a42cc08d0c4d204613a881090a3152440548218ffa24b23f3cd1d1a011f96357893b042d17362e68138874b) (ReplayFast.packedGroup 6 0x1eac3d08db31b961bd2121c2430e9d05960b28bef06ae2cea183c307033a279a1fbc41d0c410f3e57b80af096e270c12f83f683372bdc23d8b4a82cb2cfc57b80af01a22d0c2f7873f0af222840b284d282f72cfc5a5854f092605ec0cd83ce8823228c12a4385812604bc08241618b8e0aac1f08c86822b21e457b80af022a104459f8b4309a210c45a28aa3155e0e145a5816117de0d5c59e416196762284043845d085a2cf439f86b702c2059425b442d815e2d2c2c884970859134657b80af08222fbc0688b4316761ff44968b3c8863104408a8b4515ee02bc30d8b3b0af22cf2208cab312de2cfc57b8b4b082202bc08a8b3b010e2d146718237846e093c109441186de2bdc0578115168a2abc5598af315d22fbc59e8ba914f62d0c39f865f029a346c38682ef9aea2d0a0b0c909106d04561b78af7015e2d0c08a8aaf15662d2c0b08b3b01a2033c50a84110f8e0a8c39a8845167905862bc8b3c827b338c4438d08822b2d0c5578ab315ee02bc5a58bef0bde04f41b785c90d5a2cfc59e820f0cfa09b411b81e306ae2cec1c88115015e208c21a8974822b1f1c08a82a31a120bbc01c8add142504f65a18aaf027a211459e413d95ee2d2c0228673015e17bc57c8c65124e07840f180a515462abc1c2847d088a2cec22e89190862058400c8b3f05de09cc09e416198ca07845a5847d167e2d2c2fa84d102c104f609e895c8ce72acc4c3897487b312141ec43ab8b6e0eaa263cc85098d184667c86108ce31fcc3668d308c2320b4308843689eb15ac66d44c7898e269c27a4555898e13d62aa8670895b3b645bb886310da1eec40d84ad09fe13d414546718e4a0a2a337c98d08720b5232bcb45088e14dc32b466d99f211243088cf484df09bc135434b869609aa333c32d04d5011e5a584eb008d085675e8cf5042909ae5a58f61094209aa2a4cd310a9119660218bc08caf16d457f86b1170918ce59d8ce9026e18ca127c2f1049d195632a8d468c971f9c63e45498b2a33d406d85488c6f26445ce46219da21544549461799761f34406400599ce355c69a879f19ce2cec68080050e910fee5a286cb1d7a33dc1fd44f58e4a13d426a42ef8cce0bba2ebce7f0f5a175a30accf50c0631f20a3c4b11032147c145879309aa3dec2b8881c800702bc59e88791686051c5bc80028c13313433782dc8c0b21e44da81828ae315c47a5448b8aa23b444e287f309150b762b487db0e320b72301c8331062094a10ac7bd01b608522cbc95501b61c0c2cb41d596860752125cba3049507560ea80af0006358c59e45eb8bc202c45a741d596722d0c0ea424b86a2092a2ebce7f08c211942eacd491389166673f8cf90a991576301882c8917095c67a848a8a9318b45d1826a89133d2c2a88ed1028a1222245cba31db20d445bb824b8a92092a224c7b70f0d092e7a5824a857f122c1c382be86731124611833889eb3dec435881c84d7321440b826a89133b645bb824b90c621b424e824b051509fe73f871684d71224261889c84971c9426184f509423d7c4d340af84d609fc5a081dd167a15745a5848f1672092c59f8275015e34922a6c82d1a9210da20ec41d1a9210ca29cc82d19ea153406d85388b2f3af467a45958aa211222b1c73f1af115762ae81471685157613f8b4b168209ac2ae836f0d0115760018b39167a2d0c39981bb1a4e08d2125c24b168515567bd84d48a9b154442845398c5a2e8c29c45499472206424e828b0e4a15c42614539990a205c26384c310f9148e1b78812849f0e1c1274095803e003c04a440591722d0a139c2730bce101228fcf810fa913fe7c0885e89eb3e0433944d59f021962263cf7f10bd130e7bf867289633d547b444ad9ea6207a254ce750de512767c3886089133e1c3e443398dee0ce2243c549067111963e9880888c31bdc40444498dee202a0e7c615039d10de33d86f8886719ec763441d8f2a3b1a1f4c25f0ee10f362328b38878b172c50384c6877721345a143b3994e2cea1d5c8c916990e664268b4286e3147c5a6435d90e22a0a1abc82116850c7e3a28b428607003c30442c18aba175a14ec33510d10a4e68a829110d10a366ab856284ff2ce45a1884d167909e62dd81dd08fa01220c9c7af032509b600f801b169605d4051426b967a2ce459f826b1696194c289426b96722cec1358b35169909ae59e8b3916762d0c0a38b4d000606442bc8b410da209ac5a58b3f0bda11ec59384e702fe151c0af88870a9e171c1558379053a0fa46a8888b07c6165c302832684d706ec5b0855b0961099e3918b3e84c326f43a642579da215444aa42438af233a210dced10fc507be5a681ef0e9508562a8834a832306445a141ef98221cda09dcce91676027409d41c1868203c20dcc9d70f710516768855104dd050e58b88e70e01047624c89d3139604945a540f18f7a135206dc551197502de5188260815b355c59e8e69168a0a4c666809b0ed6099a042c0190109027e6cf8d571b661b545a08b3d0cea23b2001c003167902165a08021119e2e3c43b40039672000c5a187e903be333a03fc84d1685000e0018b4d0b6e01fc1b78d4a80ff01fc5a08b4b00062d3443c8a8106de32042908ba880ff2ce44268b4280072ce403f8b35118e02b42198b39167e000c03f80851cd6334421d8d9f0fe20a0c6ab8329084a)) (q (ReplayFast.packedGroup 6 0x5cc0df81fd04b60f6a051cb4b0716153c0bf85ed1aa20d24054805d01450bce22a8218852f2d1429b843902be0e0c15d83590e3e0a5a116cb4116760c0c06880b111421492016c4450059032e1d880ca83ef057c18181f7057608b41ac41f7967603441c883b283df05ec4078b4082f72d0c118817b167a1e441ab417b83ee08c408a8b430f2205ec1b9838103dd05ee1188b3b16861e4459e8abf01a212dc45081f7022a0eac44182f308162d145388099079a2d0c3c88115010e20f40b3821902f61ce41f2842c879b0c340f78967121a243c48b872b0c5e0f343af82b110ad0eae11881f716762d0c3c88b3d157e034425b88a108ba04541d5830d0e7219aa1d5c751029a10d426782b1168a09543068a7104da07bc39089670d0a101a0bdcb4b0bba05ea0fbc4fd06d62cf459d8b430462034455f84b7075607dc1d58b3d16762d0c118879101a22afc25b88a108ba029408a82f30872053429b8ce3123223e4322860b0e6e12642e5850d045a0a9c26284c902d613dc27d88408a1b0864367826c83ef2d140fb84350b8e1d1c478826c89fb08c42bc8b3c83ef2cf43c8892d168a21943fc87ff022a23e44b88987031a1cdc4d48acd16b207dc49443ab967a08c45a1879106ae2cec30d8b45125a09d4068845d153a23c4335423184622d343068b3d0756159c5a081df124e0d5c59d8919086908c61c08b4c816b2cec5fc8a9508a602d20d6c46f1699013e2f785ed09fa06b201dcb3b0b1e00dc01d804f043107660ec8230826304c4582450b968a0d0436582148833037c1f08418860f03541834503805a2d32269c86503aa00f428686e910461042268c4990c75125e5a689d305b10f3e5698115079d124e674887288d72d143658e7f1cd23b4463384650aa1115e04c844718e10fb61b1862882a7054c3e342e587da0b9222acb450872084c517803f0db10b9615382e4886314fc5338b9f1689026e04d809d0a1510be4828b4c84a32cec6be8d7b039a2db404d809d03920e441a9846b04a110b62e3855307450fbe2dd836f074509460498b3b06a60fbc0538457019609445ab44198a6e03821fdc5ef022a02121f4cba307f622a21e9c3a313862da451f43cf8f2227b21cbc013175d0e561cb8cd2816f15a405b42d9969a045416c4355969a243c3cd874a842f2d042528db51b3e1b4c14186df042d0c3e69886fb0d9a1752149c42505250c365a68791022a23e40f740bb817e02ec0fe42fd81760d6c05f85c703f90bbe3c88abf025a02f431c83e883f704d41f440c3818607ea170c0b7167909ae12f84191679090e4c886bc84831f743fc838e81830a0c21284bd0182176a10bc2590e09066e1c8819a841b0a8c3a841fb819207f20e5c4470ef62d120cdc641096e0c3a077cb450072299c1e580ef0ebd05960e580ae82c309041e9896a828f29c446d8654816f367c3be80b70619045608a8b3c828b2d0c3fe85d10f4d04ce5a182fd09b504565f78b43028a0d5c59d8af7015e2cfc08a8b4b0bde1cfc43c81331d7a026442188f91a3605844158a7b033609b418a85f50c920e444118987168a333c29b8ce3110e189406687a28267059457b80af167e0d6c6cf8ddf069e2d0c0a282430522109468a8bef06ae2cec09b865319a633a43b085fb15f22d2c43c873f1df604547688f6115e62ba42438147108623e468d8f4b02c21284316820d03f620ac53d842f001a0c5473f8649130e39ac49689c5085a33d46668ed90c2e1eec5d181331151051e0b28af7015e0d6c6cf8ddf1ad20d3c0a282430522109468a8bef06ae2cec09b865319a633a43b085fb15f23b442438efb022a3d845a5825717460d4413582e1168a1b2c1778af717de2be408a81451df60d5c329816504ae2e8c057835b1b3e377c1a782430522109468a8b3b026e334c67487610bf63b44243835105c22d14365826b1ec2051c0a28bef168621e44e988990e7e230446288bd0b8a05a4281821706aa1e9427741479cfe271467a86211472051c10d8ccd085a24b2177cf4b094232141ca89a70c42112467a89c51cfe1ea404f42e198de02ba135c0af18de39a2124c447168604c43f68cce82cb2bdc0578bef06ae2cec09b865319a60d6c6ef8ce91ad21d846cf834f0486109468a8b4b15f2059457b80af17de2d0c0a28357167604dc3298cd3167e0d6c6ef8ce90ec221e439f8d9f069e090c2128d1515e62ba447c8d1b02c208340fd882b14f610bc00683151cfe19243d689870ab9059675e86710e1212a43d4809e82c32d0c39f8af315d22fbc0b041458ca605120b0cc1d05de1154386838f0491051624b8af7015e2cfc1ad8d9f1bbe0d3c5a1816504860a442128d1509262cec09b8cd319d21d842fd82e117de1cfc5af8af911421b447a581151da22d2c2f78551013210d41b585c713ea095c1e782190c3a05d40b684310c7a1edc2eb832d04d6051420e83410556216c0b044979bbe2bdc0578b3f06b6367c1a78b430486109468a8493167604dc6698ce90ec20b843788bef0e7e2d7c57c88a1169617bc04c843506d627d41e7821902ea10c431e859885c339ac734886715ee02bc21c8b4302ca2fbc39f8b5f167e17bc238820f17aa12644ea85f505c22bec59d88a107220864020812a89272fbc1ab443196861cfc5f782d719a60d5c57b80af1bbe24b4216c35b1b3e) (ReplayFast.packedGroup 6 0x162408f84e080632cec1b7821d06b602642db80c5167a1cfc3e3804f07a600c4496864d06bd03ae0ea838705461f1a06fc1d500c631ba054c1d500c631bc5a2409580c607544378c6f168901f6010809501d6190a038c4391135018e0388b4b08fa2d0c0318b3b11f216dc02281d510f202a45a083cf0f2207ec59f80df00fa19bc59e873f09b620ac49687f90ffe03bc16389af01a20b042ac897f070a292c41b838f043205ac29d853d048e2a540958697007e0c240468213071a038a077c06301522d045a18791167e075406f8b3d0e7e136c59d887911f219bc03e81fb00e22d2c23e85dd0bea0e4444d858d0646026412485f281bf01140548b4116861e4459f81d511f20f3c43c8071169611f40318b3b0b6e2d144c38beb0e0e034419183530bba17d406f822513aa30940cb8bd5134208140c786650d1633f206fcb3b03aa086425b8abf167902a60388b4b00c60d6c2db81d50d76177c07980a901de23e443c80631676037c22e8c4a81bf01c45a5835b0b6e01140ea86bb10f211f45a1806301be086430e82bd167a05c439f823508622942079cb4517d604a43518b3e81cb2f5435f8b3e81bf2cec0ea8b3f00962c3a054c0711696177c1ad81dd10f211f45a18063167623e42db81d5070e1a7c054898702520392054cb450cde0a84054887913160cac07240a98152005c0088015056e038c1cb8417058e0e22054c0a90f2207ec07680df0ab203ca054c66f0b6e1aec1c880a9008204c409580f38b1a0b1c2d840a98bbe07742db80a881cb164c1c440a981520392077c07116962d0c0318b3b06b6075400c80a90f2207ec03c8399167902a60108b430b6e2d042ef8135015101f60388b4b08fa2d0c47c835b0b6e075435d883f079e2d0203cc07d07d501c602289dd167a0802031cb4300c6011459e86d080c701141ad8445168a075459f8b3d0e7e16dc0318b3d0e7e1012031cb4103ba1aec0f68879056a2d2c23e817f0bbe09942a3806300e203bc4bd8abb0d36291411f807881df011422281d5167e2cf439f82b51696177c23e817f0a8e1afc273807983ba2d142db8013077a188c1b0856c80e32d2c10c80e110ea04e2031c07110221e72022c111008a2d0c5a08b3b0f220d5c59e404f82a60e8a022cb3f02e60dbc0ea8087008a354459e8629168a04cc0ea8b3f06de021c0228d51033a126c161852d10b901160ea8b3f02e616ec1b780ef053604445a0804502f601e424785dd0a9e09cc1d4813d168a219407b81750722013c04c806303aa2cfc0b985bb06de03bc0888b41008a05ec03c848f0bba153c13983a9027a2d1443280f702ea0b0c027809901e6046408982c907ad03ce190844b167a04445a08b3f03aa01140bd8079091e17742a78273075204f45a2886501e603ba031c2c906da099c1e583c90896018a07bc25d167a03ce1648abf04ce0db2077c1111682075403c8b3f008a123c1d4813d168a07840bd8087168603dc226822f01de05d4079816704ea1902077c17302222d0402781d500f22cfc022848f075204f45a2817b10ca03dc226840d168608bc0f0850109f21cd42ee8099010e0dbc2dd819b072209d40b38109008603bc59e417580f22cfc0ba854f03aa0d6c04c85bb01862b7a0b3c11116821e4413540f7967e01e40b9873500a2011424783a903c20754280813d168a21942ee8111168205ec04c80870b762d0c3c883ef07ca2cf41ab80f682470e4410c8039020d03de2a7835b01322d0c1648abf05de066a03cc1d5167e05cc0228099010e0dbc2dd811116822d0c3c8807902e62d0c5a581d506de18a45a288f1167901e60e28b4519c6111c282849b042619a403c80f7167a059c09141c5967a04ce5a18b4b11e1013e0ea8b3f02222d040bd804f168a21940998b3c809f2d0c0b9804503aa04445a08791167e0264043836f0b76338c223804f0a0a126c109866900f203dc0b38b3d024716ac1d2839106ae2afc1d683b70096048a0b9c1d5167e04445a0817b10f205cc50a8b4482e72cfc0888b4102f623e443c8d1b010e338c11b8b3d16962d0c1e3879113ba1bac5408ccf062a0eba0a4c0c507a502a60ee80e501522cf2088c485008a11e2054cb4300e22dc2051c48f0a6e20da048cbf10831013e1c38148805b08c459e817b1682004c01681df038a05ec5a08b43046200b43cc879b1906077c048838300262cf44db80a311f211146c0803d168a208c05480a502be093429b817308de013c0008b6b068a24e422a8307007e225c509887700b209d408841c596762afc423830307061c7c0fb41739686087439e866305c619641ac40a986b605ec5a08b43046200b43cc879b1906028c47c803d104611145a281df00262cf40af89e50a6e02a40bd8b41168608c401687990f36320c05188f9007a208c2228b4503be0e0c009821d00220c1c01f845504320c6c04282b10bda16b2054c35900022f04237891719bd028e01681df06b605ec5a08383086a0dac2e3820d068a27941838254805b05ec5a08383167a1a6c051823106b605ec5a08b3d0d3607bc1c18013015223e41d385cb02be00b44ee8230805b191422c82b9045a11140168b4513ca0fec29b829700220c1c17940a982f62d041b5835b013210d459e869b01220e0c05288a51446171c10689c107ce0f8c0e283451aa20c1c10c85ff02da)))) (q (q (ReplayFast.packedGroup 6 0x5320c9c09900820404211814c811b0234069810082bf0c1c1828344827b3d2c73f887306b6367c6da89410da60a0c2128b41094a1df463386d50f66271441683331bbe0f8c6b4806a81bf21e42238153003a006c00c80d10c4e026202ecb3d03aa037c21c805d1682016c00e801b135e1cfc1cc855916760a1c2a187d1044e08c433189610f1a193403882df000210ac21180d5169611f407c40df83aa0b1c1b7814c80bb075402e82c706de053202ec1dd01be03941e48b4b07162cf202dc1d5135e21e412f821109e605441058b4116761fec4018b3d00b604f4415819301ca0f245a588ef055a0e3c248885312922bac36e894280b707541088b3d008221e40a9805b040a0a6c200405b83aa010412f821109e609d40a88b4104162cec3b8835b167a21e4223831f022201747a581531cfe377c04e8ce70da635a42ed8d571a6a1e0c10b87ad1b3e1ed41de8cf9069e0a4c5ba84a51b6a007400d896310622d2c10a8b3f02fe0104183815f0a9e0d9c02d832b0252041c1828938842b01ac735835d04d5064e163836f029904f611882c706de0532035ce7f199a107402f870306560ce430b8cd3065a16041a5405f842a165406d866680bb2cfc43c827303260c0c6b18bd5027a2d2c0bf805d0a220c74035805f1479084639f8b3c8417075420389af003a006c00c887903aa01041c88b750c5e2d040728b4b080a0f244d78879129a0d6c2dd81dd03aa279404c8b3d06620dbc221814d0592208c5a2804f06d20864171851b0a56082c108805c86630d6c0ea81dd0b7621e424f867f04be0dbc221814d06622d12203c879135e10bc4bf882302a6097c00e801b00820e44068877102a204445a08b7502562cf41a685c70d720aac209841f196a23a448482810d111016477832b0cde163408340e586de0bba051cb4b014620dc30e853f01ca29421fdcb6506ad0e2e0ee85b7150221e4163873f0b9e17840b9428b89620e2c1458571103a13521fcc23103a90fb66b68b40861f20b418789c51d7a003473f437d86b602645a28c9306cd05260a4839e82472ce40678122802f004400b83ec85170a2c1be851e812b140404a40ad815a0d02018c549006214e21f8c41116710fae66485ea80e301c459c43e794c610c21f2c65703a90f8e1ad87be87b704543094343890a00c41a143d98bbe26ec5a6413182622ce21c2c38516710f5e2908b8887a723ac07b43cf8b2e095a1e6c3810062120a1e4c6c103a90f1e2ec80310a890b861ad82e0877b18442cc43b38cda09fa1d7c6350e1502de6cf80b6875b219c5338a50875722d445743a7990a0dc640a837109860a2e1d3828a87530d6c362434f86b6367c1a743a78f2600c439240df8062037a066c031019902c60588b4c874b15cc5a64231806208c21cbc031098d045608a8b4c871b00c4256438b80621552125c03104950e26018848a86fb00c427f4279806209e21b8c03109390db6018848886c300c4291419383262d3218fc31f16990d7e30c8b4c86b31dfc5a64235846a2d321aac031105d0d4e3e78b4c869b1b9c5a6434980621b8218dc0310c5504960188124841308245a6431580621e22140c28116990c263728b4c853f0a7c5a643038da22d3217ec0310dfd0be6018860085e700c432d42ef80621a02171c0310b490b26018845a857315f45a642b58c1e2d320d7c031035d0a962228b4c85370ad45a64299899a2d3214bc0310acd09ce6768b4c84d7113c5a642678a662d32132c445169900ce0198b4c84ab0a645a6424d8d1a2d32123c50f169901260188048831b06345a64195832a2d3207cc03101f108be01882a4822f00c408b41f5806207d20d8c031036108b60188b8c84572cd45a6420591e22d320fbc031095507be0188ca4838b2fac5a641b792e22d320c4c1891699063e55f8b4c82f700c4442400980122d320bcc92f169905d63558b4c82e700c42d1417188422d320b4cae71699059e4f48b4c82a70b245a6413d85f22d3209acacd169904ce4878b4c82332b445a6411395e22d32088c79b1699042647c8b4c81ef274c5a640f380620fe2077c9eb169903ae3cc8b4c81bf2d343068566819b0f645a640b191f223c45a280eb15ea17bc01881d519362d044ee837101be033439f8a8110f20c5452c8a651622223c3f08b3b199e16e427980b103be1e6c13a822b167e05e4671802d159e0c8c303804b069a1ec2075c03113ba03340ea86450e820d543cc8bb7167e00b44ba892281bf03340ea8b3f005a1812066c9dd040102a65a585dd0f850256109808b10b1018e0628d4c808b1404364403196860d6c02281d500c602642db80950152037c018821f03c60df459e873f0dc6299c2278ab9157605a458c81fb0b42128c02780c505622da410c81b71386034c06684ef0ca225ca018c0a9008a00c455c8527167900c6022803103be0d6c59f81d503f603bc0f0858b0b3a166c06f80a9012a018c04c85b7163203ac3e3804f0a020ac407981d50132037417e89a114ae2d2c26f843f0ac103ce1c8810504862e7459e40ef806207745a081df16760d5c59e4031815202541ad804503aa018c04c85b7167a0da439f86e30d2a08d45a5849915722aec4f48bd5163207ec0ff8c93018a05bc1f880eb042600c40ea80990d862d2c2db82130a0200e41c287cb0432187425d804f145a) (q (ReplayFast.packedGroup 6 0xfcc01a8247130e063428389a9009a178a02ec1c518de02642e3805d095e193c45f88ad13be1a9a02ec1c5013231bc42280ef0e7e0eb4533826b053e05d418482b514ee229c59d82b103ca1b0a026cc1d0ac900d658c88a480670ffc0d6851306ba2cea017c879135e054c21781d512fe208c019812900ba2cec59e835b0e7e081401a8b4b005e02640ef83ff1682171c15484e9145a047c20183fd009a02945a5847b04e213945fc404d908a03f41d6403590f226bc217897f00662644669843b02a6075402e8b3b026e33a443986ed001603440948ebd0d96208c1ad873f040a299c6cf8b4b005e020c04c842503be0ffc7a58d57168236d42e385af113e085c36a84a502160e4419a87b31bbe097c12e825b020e17ec63e804309521d74338867f047e17fc02088b3009a201c03280351cd209fc1a0846308a61edc05a894700be14c42a0822880bb21e44d7842f12fe00cc094882303aa00bc0758111167a02e42768515056229da019c87902a62d14017808d00ba00040d680330cc22d2a02ecb3f06b600bc1ff8b4110f2054c0ea8b4501be2cf40ef80d306b600bc1ff8b4110f2054c0ea8b4501be17fc59e811103be10bc035856300ba0a041ed80f5040501ae43c815303aa2d141ad80df005e0ffc5a081df085e025c0ea8b45167a038c01783ff03be01aa071cb4b016231ba04bc21913ca172c0868b4b04da025a069cb3b031e034c05885131695023643c815303aa2d14041877501be00bc1ff8b41167a04440ef89af085e25fc4118021054e038c5a5861d0f02044c093808d02d61204535817d0d3a29a45ea8414824f0e0c0ea4113969611fc15b836507ce2f5452840e381622292069cb3b01a205342d78413024e086204bc87902a607545a280df0c3a00bc1ff8b4102fe04441ad81df135e10bc4bf8823012e21e40a981d5167a095401783ff1682044406984810811034e1c1808c812f08642ff89e502da06642e585bd0b86071c04b83831681025e04b84810a3a068432e4097968a24e41098a2f043a00fc51984ed1426056c19385f0811b2d1422a8213121208742764083967a21e40a981d5060600b459f402f8b8e10bc0178b3d0e7e0d6c08982d1169621e40a981d503f610bc041812910862d1406f80d3029e142409e80970269020e59e835b022621e40a981d503f626bc217897f0132038c0858b4501a62f44348402f9682125c59e873f05a22d2c43c815303aa07ec4d7842f12fe208c5a0826117620b644448b5f01de059c017842f168221e40a981d5167a1cfc5af811303f626bc4bf8823132204a41f8402f968a020c046832b1302141c0178091105630741204135847a07f2085c82313220fc207ecbd509320d92076c82309462f3466140e38846050466740d382d60d6c1688b4b10f2054c0ea81fb021603f4068842301aa10a406989391676053447a8129026a038c28180ec81fb05ac0b78b3d0e7e21e40a981d503f626bc217897f1046057c085811305a22d2c0fd832b108604d423d853701c22df443c81d501060cac0fd89af085e25fc4118021070a052c2a18b4101f9057e041837906ce026415584bf14c628bc1898a34826b10bc09a8879135e25fc4c08b3d0e7e044c1688b4b1056057c54285cf14a203f427483e682bf30746674135826a05a439b414f951a08642ff809703f9044e089873f1679044e43c89af085e25fc168816d167a054c0fd835b02be2d0411d817103ce12645a583d9029e011c5ea8177059623440d981130e6d05c61ad81d503f6172c0fe809882bf05b41688b4b09d6008c00f801b044a075421789af10f2098424b8115176222245af85c703e20f141f08c25168a14fc51b883b018602ec46c83c103f20f7c354878b167e1fe42b08a2908e9044e59e82d1022609b459f4113822605a44998c1d199d04f639f8b4b0c3a08645cf83e70a6e29445ea8b3f02fe0d7a041c2d1169621e40a981d503f6042c4d7842f12fe208c1bc814d055602642e3842306ea28b459e81bb146a041411c88f5010605ac0cb8a4a821721e44d7842f12fe054c0ea805b01be0ba4448899102520aac39d8b3d0a6e17f41d28695118a053404c8179084607ec52940fd85a22d2c43c815303aa07ec4d7842f12fe208c2e38b3d06b603f402d80df009a09944c88a370736108c4e140fd8bfe086407681d9012e076c07e832b0cc208e207ec337047200441b340df8c3e016a046cb4107fe1a944908c6e80d72d040bf88c280bb07542ad873f045621e44d7842f12fe0d344118153013201740fd80fd041206b4140884b100206241cd841f1969017643c8337069a08ac0a9805d007e0df202ec22b013221e44d7842f12fe208c0a9810b0846053202dc87903aa010402d805d02a6111c59e8b3f0326017403581d50082016c43c805d02a6111c06f8b3b065602344d7842f12fe26244c08b3d016204a439f8ce707fe2cfc09e8273172229ec4478170827b07546ab8b411cfe20c4735827b100a334c00e801b12c6010404e815f027901ae4218f4b03aa010402d887902a6111c06f8b3b06b60cac0468e7f106204a4735827b100a007400d896319ce334c4398b3d0162367c04e8d571bbe0d5c19982170f060f8c5a08db51ad2319c4e283bd094a057c03541938132064c1a6833704160104034837d05ea23a2105c10b0846) (ReplayFast.packedGroup 6 0x355c6b48cd30bf2367c19489410c1239fc73489c5168a1b2c67a873f03aa077c4138b5f0aee3bec01980c70382092a02cced10aa20dbc1e9811d045e22c421581e1104e01846d98efb167615dc384850109f2031c12b8017068209fc02c404983ba0472022cb43167a1cfc0248045169501ae1ad8d9f069e355c59e86df084a136c188404980d62d0c59e873f14c607540248447168a21bc268812480930dbc024406b86b607745a081e103be377c5a185bb03aa02646cf834f1ad22cf439f8d571d7a0b5c030808116be334c59d8ce9113e31b477d8329026e14040e7809f05c20a4400b837b095217ec5a28e690ce221bc1e884490f6e3d8406d85950496188422182a31125012659f855f168616ec0ea8099167a1cfc027806b04be18bc2798b4104ea01242ef817f00ee1254036406b86b607543e380990b7613040ff406585221b2c40240319d7a2d2c7b084a1006101866ef81df06b6075459e83570e7e0b5c59d8ce919a604dc3b0405f864625da02ecb3b0b76119c356826904320a8c2c7805301150166078824a80af3af422487b701b61654016cba3005901365818370808f0c8c4db8b0e808b298c1bf4023800a008c24c85bb06de08ba016c32d074d008e011802f136e21e4002802d04222d2c59e81a51502336c1fc8b4503060dbc0a64023800a2cfc0228023006604a41188047168a08c443c8021093201343ba8b3d0716028a023c0050eea03940d28b4a80472cfc00285e1008e0e040118005008e17840ee841b0459008e02b802309320f5c1dc405784621dd40d280a8809b12644e58b4b0bbe05fc09c86470e7e2cf2023c0050bc2011443c81830c7e0dba022c023000a01142dd8099006617841e5826906de0fbc08d86c703962cea022c0990b760ddc21a804e807b377c6264033800a26bc1638c9d06de208c2dd8099009d00be108800506b617fc59d801b04be0faa016c2ef06dd006e0ee87f6802702ec06e8414801321bc31b4007808a2cea002c03300062d14637800501622cf2002c03300062d1463781090eea21e40268007167626dc01e8981000a0ffc28387fd04ce002459e8b3f183a00b44154005809a000c002802d167d00160178003009a00cc1ad8b41169612946cf800719ce1b4c14186df1b6a21e45a28c6f16760d6466986610eea39ac13d8ed1167a2cfc6b4874f12821df42f4801316821b5c73f84a519ce1b4c14186df1b6a1d3c4a0877d18ce0c0c7a58b4b0bda097c23684f31bbe00140428275189a31f42a88847138a16642eb824512aa3334196841d04dd004e00980d5127218d40b5869080272d0459f803310f2000c5a28447009a001c59d8013167a0c0c63783590eea006c5a58b41167e05fc0018033168a0d6c3ba8879088e01340038b3b00262cf441583830bda31bc1ac8109007a12645e184510b9e23d44bd8a85043a00fc26c8cb502060b2c253818913ca223c1e1829903ae0e3a00dc409167e2d041c18b4b0bda2d1433080570036007c0b68047047610f40d181ab035216cc119405796962d0459f817f0bda2d14330807100ae14fc29e856100e6105202bc35b168a040c03080e9007e15bc1d74007809a2d2c00380590066000c5a28c6f131604243ba811507fe141c39b8119167a015c43c882b073a0a3a02cc513167d001e026800301a22d2c0198b4518de04243ba8879088e04c402c811507fe0c34317850705b21cdc5f884990b96046430e83e10122038410c8b3d0a7e0af4172882b14a22cfc5ea8a850bea174c58885e7000d01665a58513167d015e0168b3e809b2d2c0198003168a31bc0848a91167601340ef83ff11c62cfa026c03300062d14637810915222cec16a8b4b167e144c08a8737124500d666683f680672cf459f835b005e000c026803300be07ec1028b4b09423d846cf8a671da221e4016826d1df607142c18ebd18de0a0c2a880991cd2002c02e8187043e0c2415a82b902660d4c0ba89b5167633a4669803500b2263c53b81370a26063c1c886c310e603dc15882a30486010c01384251e960efc6a886411bbe1d5c1a287ef00ae34546b4828d11b2050c6d98e7f0fea1dcc1808609116225544e2862d07d10176001804d005a0814019805f169611ec02e8065028a2d32032c92d168209d42f6817f0f89017601982051696000c026802d09da01641f982210b8e09341b9809904da017c0fd8b3b0722017443c802f040a2d2c001804d0066017c136802d038a0264276805906e6171c1268b3b031e333c1f98221032a31bc533873f0ac211ec234818b114e0f74353831704321d5415884b70096316c58f85010c0e060416183b709ad016616c805880bf08145a580eb07fe0fcc59f802d00b3144c3e04033809a08145a5835b14ce1cfc0018879030a08741ae84af0c9e2cfc59d8059005a00cc0c78945038a07ec04c85c70f6204b404c8c6f0d5a1a9c1c8882500bb090c44982a30a0101361028b4b14ce1cfc0018879075a0e9459f803303f601741ad80030e7e08145a58a67074a2cfc01981fb108a12641d68bd513aa03bc02682a501720fcc1b5809909a6333c1ab81411681013639f82051696299c1d28b3f0066211424c83ad17aa275454280ef10f220ac0018b3b01a2144c0c784b7114209f410c857b009a2cec22e821d095e0aec02c88bf01ae06dc1068212809b))) (q (q (ReplayFast.packedGroup 6 0x95c016403196860754735827b10f239fc1ad8d9f1df600240f68775167633a409b86d3050600c46078b3f15022a1453d8b3d0e9e3d8421282c71da2144c0c1865313521e3c6ef815119a6201468a87eb051a15446338701189a11944e2882d12aa092c00d8c7d0e9236cc0224031809a00c4163800880632cf459f8d691bbe0d6c6cf800903da33a4369828303aa2cec09b873f03be0b5c6698873084a345414981dd1b662d0443c882b1cd639fc77d80610aee012442a854b030618144d4870100610136179836e80933b445a2847d107e3d2c6ef85dd03aa12847b085f50092026412440499cd609ec77d83f504a631f42f486f1138a10dc230804c808f0d0420e8620806b0dbc17940338046121418d836e80470774100849903ed007e00e818702c60a2459c88790306007c0118033167d007e00f818702c6161443c8a810e7e29444158605109e02c4144801d03da39ac47d82d5130226245a08db30e0235a41ad8d9f19a610ec1418b39026e33a44398425128209ec3fa82c71df61d2401e80288067012c02340299cfe27141ad8d9f08760a0c439842512821df46338ed11e961cfc6ef802902a100c673f89c506b6367c21d828310e610944a0877d18ce3b447a5873f0eb2377c014c75318fa15446ab8d7d0bae0b6c2cc862d083a095c1b6401f816223ec0c381630b0a2d141448b390566087c00e88791ac61cfc16984850b6e0d245a0862f167e338c0148b3906b62d1429483e50032007c03c809305421d92014c29705fa07bc17882a1070e30ec0558c070c621dbc1c881eb03d2029c065401d83da2cea00dce7f138a00d200bc82d079d004e75e855110a1002600e8b3d16861cfc6ef801b1cfe004c7a58d57050a075475e835b1b3e0264141832f002e10d416683c900660ac47348a670d960da4004847304c635a40358b4b1ec2334c40285f91a2a12840fa83290ee6319c5a08db3128218244e2859519ea036c1968371190a142c04d81250386077c1ab4017967a2d0c0ea801706d231bc5a2401783aa015c0098b4b08fa377c6ab8285167a0d6c6cf8283005233a412c84251a2a006c14981d5167604dc77d887916861cfc2da8e7f1e961b2c02c8d6919a61d843d68031138a33e4734809f0276111c155801703ba023c02480a280af31bc5a2404980fa28b2014cb3d10f22d0c0ea8a9106e605345a28369041e02e45a581a707f60bbc5a0401b83aa006c6378b448037006c00ec0051685006e00d8049167a21bc5a1820f0932299c2a58b4b03ea2d041e481d5086a026416682b100121cfc69f8bd506ee171c0a8862f1ab615fc08289c3005203b43af401b967e21bc59e8a671686152c0548ddf1aae35a459e8b4300b2334c2fc832910de083c24c8a670a963d845a5801d1df60d6c2e381d500da007c02f801b167a2d0c4378a670a962d2c39f836f05de18bc5a0401b803a2cf41ad82531aae0a146cf8283168601646698329084a377c68a82911ad217e4009886f14ce152c5a584a11ec23bec2e38f4b03aa3af400d8b411b66250462685fb00ae367c2bb8d010ffa0724221836f027e016a02bcc7d095219c402b8e6906de053202fc36f13ee0f54226805e80db094c6ab82851b3e0a0c2128d150522004c25085c71e96075475e81c904320b7435d883f0bf636cc7348d010f2e1bc463e8056809b18b4026405b96d22cca00ecb3d003a01645a1401d803a2cf439f8b42803b2cf46b48a6710de3bec00e8277149e2d2c24c812480b321bc533873f0a96083c3f48b4b09321d64092401d9aae0a1459e835b1b3e0a0c04e85db084a0cbc66985f9016e0cd4418801d03aa02640098f4b1d7a077c0ee8b431bbe2d046d9873f0a9601843e8863316963d842fd8b3b018e128412484a91cd234c402b4049967a07545a1873f01a22cec1bb8033104e0834533893905ce05445a082ef169609dc433403387922d12009c01300662cf411a8b42806721bc5a28c6f03a9004e0248b3d16861cfc26d801310de220443f8b450c9a2cec317835b03aa111c01980170b7602640ae8d0906de0522009cb3f06b62cf40248d571ad22d0c39f84db19a617e46cf8ddf065201646d989410c1200cc0ea809914c609dc6078a4f17aa1264317801300b610d41bb810113860414014806c80b72cf439f81d50c5e2f547b0806b0752377c68a83350bf6136c04c805b0886208c35e8101005201b41b7401389322d2c1ad85bb023a17740ef81e303c21ddc3e88b3b09f2004c001819b167501b62dd80990746013c661402986b616ec04c80c301ba02ec06284dd09be078c0f087770b0e06fc3e380291371018e5a585bb06de177419083ef076a055202dcefb03aa3af441889c3088e208c734897708861e5c5ad8ed1090e0e2202ccb3d16860112024cb3d16862d04022c0490d6d00ce6ef8b43167a1cfc35b8049168201ac68a804507522cf45a1873f00d60a746ef8a631ac62d2c43c84d11ec21adc1ad85bb1b3e35a46ab81d51d7a136c66980591aae35a459e8b430e7e136c66985f9065205443f587e106b618bc02283a900d60a746ef8b53150a21e44158d6316963d8435b8e7f1b3e3af4090836f04f236cc4a086090e122144019836f0b76075404c8b3d0e7e111c00b805b096a013c03181e1104e31ca019cb451cd21b2c4e28cf501b6047475e835b167a) (ReplayFast.packedGroup 6 0x2d140ea801106160d246d98b411da21b2c4328e7f130e39a46ef8f4b1b3e3bec59f8d69075211cc40280231a2a319c235862d002e00640088007001600745a1401796963d84054826d094206bc40a8963052a33a43a78029138a005c329888d1746334c0b083970e9200c2014cb4300020d6c1a48db31b3e25045a08ddf0c12355c69a4023869e35a46cf8425097a28c4022401d968a261c39f8a811596007c16a86870ad500465a180010016003459f40079686000424281d5013216dc29b8447033e0aac00382eb0e7631c2003cb4300021214547816b055614dc26485b7033e0754223800b013200a401e801d00220bdc01f85a7064a0a540ab8006803b2d0c000800b090a2a3c0b582ab0a6e13242db819f03aa111c04c802906c6117c0ac8023002a025400e402383aa111c04c8b4300021214547816b00160aac2db819f0a6e00a41098393049e115c5a5804118ee01a401180fe807b00042428a8f02d60aac0ea8447013200f400c8001090a00a40ea87d705ee00fc0da81ed18b900f61b180f902f6117c1d885be80172d0c0ea836f0032002c02581dd1682077c0a68b4500922f943f487770fa22cec01e8b3f03aa0d6c2db86ad029a2d1400480990052113444989c1054634240918051025900f64328442801707541b7801906b616dc35685511da2012c0ee8b4103c2078c0ef80091bbe01243f48cd30876367c141800b029a39a42398be51d7a3d2c77d87770fa22cec6748493167e35a409b84250b821d842f48797009a095c3168ba300a60e443208bbb013e0d0401e838c80a72cfc24281d506b6026401485b702da037409682cf00a23422025c35b0b6e00241b781d5029a00a404c82e3019a03146498b450a5614a4437805303aa0d6c1b7814d168a299c4378009090a07dc5a08125169616dc35680290132031464980490fd20ac4151804b0ebe010c02a8019193d01563478b3a80a7075400c814d168a002424285b70742224c13483b112ee1dbc4db8b3b010e1404691404b86b616dc01481d5029a2d1422681490a022cec54080b9044e13d2024c73f001205445a08348807b39a43db844908663af40068340802739a437880351d7a19c40094035968a0004006830b08d500be1a48b40805b36cc04f8e691b3e333430180ac803b006400e4029968600041a48b41042218ba011cb43003200cc00f873111962d02010cd9f0e921d844e28615076500665a180190001006e40c828a80330754118400180022d2c016800480032cf40118021168a0aac59e8021168a075401a804110f21cfc169801900aa1234000802f1969000643c8b3d0e7e00845a282d306b601546cf8d57050a0a0c6b48035013a176c21281d500822154415802d1ebe2cfc0008029048a39ac13d80091df607b430282c703062cec67483231352012c69a8b0f0e0215a41708db3007a17a43788d0100a60d1c73f89c5009220b412b824b0036377c63e405383aa2d1418c844680472d0402a8022806b00845a280550b6e000401481d504320a9c22b402f90f216dc5178381084e078c1644029967a00a40178b3d003205b4014805500422d1429f820109321a4a017c54b10f100a65a5802d000900860298005005a2d2a00ccb3d10f20014157802d169500060028d57050a000467482590dda2cec59e873f16c600240ea802106b6367c5188425005a00645a58db300a625046b48b451cd61df413d85e9007a00bc43c854b0c5e016477d82c7006a136c66986d50051016609780d109b62df201acb3b06b60afc26d862f00f100be59e8005005a2d2c4274021968200660008021003200bc0ea4001800a00040168b4a80032cf401a873f0002077c3e8400180022cf401a87fd00aa0d6c2db81d501261cfc56184f2800300d459e873f0002077c3e8400182d600d43fe805500a60d6c2db81d5012601645a28439167a1cfc1c0808900fe016c03d823901fe13bc0008043044e1e3417d405b8e7e18ba01ac055006a2cfa02cc00903d9015e0fe8b99040d015600480b11679014e1b48b3c809b1e5c42840459aae0a1459e874f112a176c0228ce8809320b419c4045872a16a201acb4103ba1784042403198fa011a016cb3d005a045c5a085b71686075423e873f0ca600c421c8879167e00d459d80d102620b042ee83cd06aa22840b9803f0c3a04ac022873f0c5d011608081eb0996358c32389d502c900d65a187fd027e17740b94031805a2d0c39f8b4514ce34fc5ea83690012261c43781171682194c2db81d508fa17740d883c7079a05cc01a841b0856103c0ef81e303c22cec5428b3f114217d44ea816516de086450980b300721a0c021805504ea1d0c38881810e4e1462016cb43006200b459e8009168a261c4378471118225da01ac0090a2e1f440ef80f28063177401682c506b611f415f8031006a01140ef81dd03c607846848b4316820bb43ba87d11676119c03c8053167e157c271833e808b0bcc1b7403596861dd412f815116820392018c03105e60dba018cb430eea077c16b8b3c805b0024018898710f22d0c3ba802d14c220e40dc8b530b0a060c4538676805b2cf41ad8f4b168607543ba8d9f001207b467486d305062cec09b8031061639fc77d84a106d200d47b08b3f1ad2077c0ee8ddf0a261d3c16b806500c2109466985c10f5a027c67c854d0672)) (q (ReplayFast.packedGroup 5 0x784173873f02a1003600080091582000a005c019167a2cfc5a286cb1cfe0ea47348473100a0d6c6cf8d691aae33a469a874f128218241a784251a2a004c77d80011d7a1dcc4e28cf501b62e8c1a8800714e2064400485b70c421ab400b801105f2086c12883411a02070c2f28c7c8007001c5a18b3d00320d6c0018b4503a206442db873f001a2d0400783730016327c1ab88930c5e077c260869080170004001800716862cf46b18b4b0322002c0048b3f033a16dc59d8051006e14a41b0400f8002000c5a2800700322d0c59e8d63169621940c8800b00122cfc0ce85b712de2cec02880370a520d82006c007167a2d0c6b18b4b0002002439740038002000a005cb3d000e002c01f80af1ac62d0a005c025007200ac013800100122cfc0ce800f167a0d6c2db81910132010c5a1800d00020024242835b03222d0c0218099167a001c5a28a71004a00e459f819d043a16dc432801b1046112c22080fb0fb2019c3af88ab08ee240c48386af13f2167c48b800b0002002459f8bd50a9e07cc259802e801700745a0878d00161c3c5a581810e3a06f41e080c3039a074c11185cd0431006e000800916862cfc59e80070036153c6b18b4a803700040048b450322009c24280191686001c432804301322cf4538821d0e7e14d46b1871b0fca1c543ae825f00c500361a4836f0d5a2d04129801f0aae006c0ef83571676017423382ff017a003401d8057021e097c39f80d8803f00042a88ebd1da20ea473480091bbe11cc6b48d57050a00641ad8d9f069236cc1b781910b6e1ab40608d150bd222c45a08099167a001c5a28a71090a3bec73f87730d96219412b86a717460d4446a852f0bb6250462689c519ea188400b8011024a086c0ef834106ae192a00ec00100120d2200dcb3f000200242ab835b032202642db8007003606440218b3d000e2d14538882310de1cfc45584f10755006e1cf83a3009e130432185f70432003606480bf0379000e63780028003075459e8b430002121400d8b3b167e21e400f8b45130e003405083150686164c06784b8801b00645a18001167e003477d8ddf1ad2006c003801f0aea2cec09b8ce906b6334c3b08d9f069e1d3c2128d151cfe39a45a2830b0d96319c187825717460a4c01a8351138a21e44c3814702c236cc2bb8c7d008e004453888390eda2354768806f003a02a42978d570675007e5a1800100362cec003801f1ac62d2a00ec007116e007200fcb3f19c6021c11b401d967e0064000800d000e007c01983ec803700640f64017800e358c5a54011800e0cf400d8d631ec1002e003872100e9001e59e8019168600041ad800b000e) (ReplayFast.packedGroup 3 0x2d0c00280010012000c1a48b408007000c59c83bb1679000e0018d57050a2cf40008ebd00320d6c2db83a91ad2367c77d8b431bbe003473f800f168a39a43658473100a001c0ef81dd03c234245a08db306c60a8c3e380131da2154435688b1018234543b9825717460d441ab8b3b19d2002c09b80e7004200b4310821b0021004e0018019000e07841b185b71a120a8c04c800f168a224c4328442800f000459e80071686002424281251ac62d2a007c00118dd00360008009001a0d245a0400d801e003400a8b430002000c59e80090e6a005a007cb43167a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800800000004000040000000000002000a000000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800800000004000040000000000002000a000000420100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800800000004000040000000000002000a000000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 85, 87, 101, 154, 174, 207, 219, 235, 250] 0x40008000800800000004000040000000000002000a000000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
