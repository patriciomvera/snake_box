import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x153ea028e)) (leaf 0x1762bc558a3)) (.fork (leaf 0xe615c29813) (leaf 0x6704e))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x10c16f) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17aeee2a4)) (leaf 0x16e2d459893)) (.fork (leaf 0x109159) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x10d1c7)) (.fork (leaf 0x1d21e434867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x14c8e8)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xee1642b817) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a859)) (.fork (leaf 0x1ea1d439865) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x118a2f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758730c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x10d1ef)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc217c2b84f) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043c861) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43284d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 46 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 57 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15d6b3294)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1aa1642a815) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c69857)) (.fork (leaf 0x1e61ec39833) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xca18c22825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13625449883) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1887092ac)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0xc21742d81d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x104a07) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14f86e)) (leaf 0x1822c4578a9)) (.fork (leaf 0xf21642b855) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcf597242))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63cc71873)) (.fork (leaf 0x17627c4d893) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842e821) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13623c45883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722a452889) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 49 4 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 61 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x149862)) (leaf 0x17a2c4568ab)) (.fork (leaf 0xaa14c22815) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xea1a432863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16224447889) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x181efc2a8)) (leaf 0x1e62d459893)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a432849) (leaf 0x12581a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x168eca29a)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x2023846f8a1)) (.fork (leaf 0xf21dc39837) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c632c61883)) (.fork (leaf 0xde19c31827) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644b889) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239464869)) (.fork (leaf 0x15224444809) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c234466891)) (.fork (leaf 0x10216d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10ea1b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 52 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14b8e6)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca1a432845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2b5)) (leaf 0x1722d452895)) (.fork (leaf 0x1ba1742d81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1b435865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x151872)) (leaf 0x1622b454831)) (.fork (leaf 0xf21642b819) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x10f1c5)) (.fork (leaf 0xd219c32849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e26c4781f) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x19a2b44688b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1181d3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x87)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(start h 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1566a5290)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x1a61cc2d853) (leaf 0x73066))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c437831) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1762cc5583b)) (.fork (leaf 0xe61ac31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e6f52a6)) (leaf 0x1762d459893)) (.fork (leaf 0xf617c2d853) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3983b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1a232463889)) (.fork (leaf 0x1d21c434865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1656c3584)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae15c29817) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546685d)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19631461883)) (.fork (leaf 0xde1a433827) (leaf 0x120890))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023c4778b1)) (.fork (leaf 0x110197) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee2e45b837)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c54869)) (.fork (leaf 0x14624c41803) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b42682d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 47 4 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 58 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 51 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15e6b5568)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1822fc5789f)) (.fork (leaf 0xea1a432845) (leaf 0x11e88c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3946686d)) (.fork (leaf 0x1a625c49883) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x18bf102ae)) (leaf 0x16a2cc52895)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021f43a85d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12689c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x150870)) (leaf 0x1822c457831)) (.fork (leaf 0xc21642b819) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa33462845)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4d88f) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c32863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1962ac45883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e635c698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023c460881)) (.fork (leaf 0x1d22e454889) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 49 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 62 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15aeae292)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x1aa1742c855) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c63857)) (.fork (leaf 0xee1cc31833) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xda19431845) (leaf 0x11d80a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1857032aa)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d236464889)) (.fork (leaf 0x1d61b43584b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15629c51883) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x14e86c)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1dc39857) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722844c889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x1922a444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1a233448851)) (.fork (leaf 0xe21bc3384f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 48 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x161ebc576)) (leaf 0x1622bc4782f)) (.fork (leaf 0xb215c29817) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d439855) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2bd)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x10215d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2022043f879) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3746684d)) (.fork (leaf 0x1da1b43584d) (leaf 0x12781e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1776e75cc)) (leaf 0x10e1b1)) (.fork (leaf 0xf21642a849) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21a433829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1722d454839)) (.fork (leaf 0xe619431823) (leaf 0xb5563234))) (.fork (.fork (leaf 0x10613f) (leaf 0x1d638c6586b)) (.fork (leaf 0x10e18d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ba35469855)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x5702e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 50 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(start h 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 56 7 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x148860)) (leaf 0x1762bc5588b)) (.fork (leaf 0xe616c29843) (leaf 0x6d05a))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c437869) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1c61cc33863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1538f6)) (leaf 0x16e2d459833)) (.fork (leaf 0xf61742d853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1151c7)) (.fork (leaf 0x1d21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f899) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x164ec2582)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xae14c23817) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1d432855) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023045c8b1)) (.fork (leaf 0xee1bc34867) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1121ef)) (.fork (leaf 0x16e27c4b817) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14622c41803) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(filled h 44 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 51 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x15deb4566)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1aa15422815) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1822fc5b8af)) (.fork (leaf 0xea1b434865) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a625449883) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x15787e)) (leaf 0x17a2d459895)) (.fork (leaf 0xfa1742d855) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021f43d85d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a23346588d)) (.fork (leaf 0x1d61ec35863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x16fed829e)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b21642b855) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc33857) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ca354648c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x122894))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63cc69873)) (.fork (leaf 0x17627c4d81b) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1722dc5a899)) (.fork (leaf 0x10218428821) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x19623c45883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc60881)) (.fork (leaf 0x1722c454889) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 49 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 54 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x159eac292)) (leaf 0x17a2b45588d)) (.fork (leaf 0x1aa15429815) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439833) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd219431825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14224446889) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1558fa)) (leaf 0x1762dc59893)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b234464889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ea3945a875)) (.fork (leaf 0x14e29451883) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1696cb29a)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x103133) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21dc33837) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee19c31827) (leaf 0x121812))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1722644a889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x15226444809) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e234466891)) (.fork (leaf 0xe21bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1161a7) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 48 4 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 52 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1616bb296)) (leaf 0x1de2c4578ab)) (.fork (leaf 0xbe1642b853) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1d432825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2b9)) (leaf 0x17a2d452895)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3346284d)) (.fork (leaf 0xda1ac3282d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x176ee62a2)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x1b21642b819) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e43b869) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a433865) (leaf 0x123896))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e25c4781f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1822e45a899)) (.fork (leaf 0xd619431823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x19a2b44680d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235469895)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x4f01e)) (.fork (leaf 0x15e2b45582b) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 50 5 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(start h 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 56 6 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1576a7290)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xea1742a853) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1762ac4d83b)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x12223c46889) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1548f8)) (leaf 0x1762d459833)) (.fork (leaf 0xf616c2984b) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d232463889)) (.fork (leaf 0xf21a432829) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f891) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x165ec4586)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10a175) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19631c61883)) (.fork (leaf 0xee1bc33863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4748b1)) (.fork (leaf 0x13225c4a889) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x18628c41803) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 47 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 51 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x15eeb656a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1d434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x18ff1862e)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1736df2a0)) (leaf 0x1622bc48831)) (.fork (leaf 0xf21642b849) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ca35462845)) (.fork (leaf 0xe21a433865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1822e45b899)) (.fork (leaf 0xce19431843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15a2444688b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xfe1bc3382f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x85)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 49 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 55 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14a864)) (leaf 0x17a2c45682d)) (.fork (leaf 0xea1642a815) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61ec39863) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x17a2d45683d)) (.fork (leaf 0xea19431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1a228448889) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x15687c)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3a473867)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x16c6d129c)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xc21642b855) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ce394718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xce595242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b22e44c889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1021842e859) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1101e9)) (.fork (leaf 0x13623445883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d22a453889) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 53 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1626bd578)) (leaf 0x15e2ac5382f)) (.fork (leaf 0xee17c2c857) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x104131) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439855) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de39c5786f)) (.fork (leaf 0x16e27c4b893) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x63e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc217c2d84f) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043f841) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3344684d)) (.fork (leaf 0xe21b43282d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e4748b9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1528f4)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e434839) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xf21a433849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1722d44c839)) (.fork (leaf 0xd619c31843) (leaf 0xb6565234))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x15e2444788b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1aa34c62855)) (.fork (leaf 0x10716f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x5b036)) (.fork (leaf 0x1d62ec568ab) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 50 7 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(finish h)⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1546a128e)) (leaf 0x1d62bc558a3)) (.fork (leaf 0x1a61cc2b853) (leaf 0x6a054))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235462895)) (.fork (leaf 0x1021c43786d) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe619c31823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15e27c4780f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x153876)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xba16c2984b) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1111c7)) (.fork (leaf 0x1d21a433849) (leaf 0x124818))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x164ec2298)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b23544c859)) (.fork (leaf 0xf21d432855) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023045e8b9)) (.fork (leaf 0xde1a433863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1101ef)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc217c2781f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239c72869)) (.fork (leaf 0x12622c41803) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 46 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 51 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15deb4294)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa1d42e855) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61cc31853) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca19431845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16625449883) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x188f0a2ac)) (leaf 0x1722d4598a5)) (.fork (leaf 0xba16c2a84d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1021f43d86d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x14f8ee)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xb215c2a819) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x122814))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17627c4d88b) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021842c851) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63bc768eb)) (.fork (leaf 0x15623c45883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023fc7c881)) (.fork (leaf 0x1d22a452889) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 49 5 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 61 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1498e2)) (leaf 0x15a2ac5282d)) (.fork (leaf 0xea15429815) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc29833) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219431845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a224447889) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15587a)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d232462889)) (.fork (leaf 0x1d21a432829) (leaf 0x12589a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844f821) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x168eca592)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x101133) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc33857) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239454869)) (.fork (leaf 0x19224444809) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c234466851)) (.fork (leaf 0x10716d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x110a1f)) (.fork (leaf 0x1111a7) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 52 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x160eba296)) (leaf 0x1622bc558a7)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1d436865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x109145) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2b7)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3346288d)) (.fork (leaf 0xda1ac3284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2b452825) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1518f2)) (leaf 0x1622b448831)) (.fork (leaf 0x1b21e42c857) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d639c71863)) (.fork (leaf 0x106a0b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c32829) (leaf 0x123816))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619431843) (leaf 0x11a804))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19a2b44888d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615429843) (leaf 0x4e01c)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 50 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(start h 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x156ea6290)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xb215429815) (leaf 0x79072))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c428831) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1c61cc35863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x10d18f) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x154878)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf617c2d84b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b232463889)) (.fork (leaf 0xf21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x165ec4298)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x102175) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023c4748d1)) (.fork (leaf 0x117197) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18624c41803) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1da1b42682d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x16e2bc53827) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 47 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 51 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15eeb6294)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xea1a432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3945686d)) (.fork (leaf 0x1a62cc49883) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x18c7112ae)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xba16c2681d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021f42e83d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba3346588d)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1508f0)) (leaf 0x1e22c457891)) (.fork (leaf 0x1b21842c857) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e6394718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ca33462845)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4b88f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619c32863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 49 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 62 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15b6af292)) (leaf 0x1622b45282d)) (.fork (leaf 0x1aa1642a845) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc29833) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xea19431845) (leaf 0x11d88a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16228448889) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x185703604)) (leaf 0x1e62dc59893)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61b43582b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16629c51883) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x14e8ec)) (leaf 0x1622bc56891)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b22844c889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x10aa13) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x10e1e9)) (.fork (leaf 0x11e23445883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1722a453889) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 48 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1626bd296)) (leaf 0x1de2c45782f)) (.fork (leaf 0xbe1642b847) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1d439865) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2bf)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xc217c2d857) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043f861) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21b43284d) (leaf 0x12789e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x152874)) (leaf 0x1121b1)) (.fork (leaf 0xf21642a819) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e434859) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d21c434867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f22e45a899)) (.fork (leaf 0xe61ac33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x10813f) (leaf 0x1d638c5586b)) (.fork (leaf 0x13e2444788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1aa34c62895)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x5a034)) (.fork (leaf 0x1762b45588b) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 50 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(start h 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 57 0 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1488e0)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xe616c29813) (leaf 0x72064))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c437851) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe61ac31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17def42a6)) (leaf 0x1762d4598a3)) (.fork (leaf 0xf61742d84b) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x19231c62889)) (.fork (leaf 0xe21a432829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1656c3298)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xee15c29817) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d432855) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1a433847) (leaf 0x120810))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c4778e9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xfe17c2d857) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c64869)) (.fork (leaf 0x18622c41803) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1da1b43284d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 47 1 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 58 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 51 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x15e6b5294)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa1d42a815) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61cc29833) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda1a432845) (leaf 0x11e80c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da394668ad)) (.fork (leaf 0x13625c49883) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1578fe)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xba16c2a81d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c53867)) (.fork (leaf 0x1021f43d83d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12681c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1706d929e)) (leaf 0x1822c457891)) (.fork (leaf 0xc21642b849) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d639471863)) (.fork (leaf 0xfe1dc33837) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19626c45883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e635469853)) (.fork (leaf 0xde1ac2782f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f460881)) (.fork (leaf 0x1d22c454889) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 49 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 54 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15a6ad292)) (leaf 0x17a2b45582d)) (.fork (leaf 0xea1742c855) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1a432863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16224446889) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x184f022aa)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de3a473867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d234464889)) (.fork (leaf 0x1d61b435863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x16629451883) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1696cb594)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x108133) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21dc2b837) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19a324628c3)) (.fork (leaf 0xee1bc33827) (leaf 0x121892))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1b22644a889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19226444809) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc3584f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15229c52889) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 48 5 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 60 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(prev h 52 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x161ebc296)) (leaf 0x1de2c4578a7)) (.fork (leaf 0xb215c29847) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439865) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f80e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16e27c4c897) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2bb)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043f87d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3746688d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x112a23)) (.fork (leaf 0x15e2a4538a3) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1776e72a2)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0xc21642a849) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e43b859) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21a433849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe619431843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x10413f) (leaf 0x1d638c658ab)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba35469895)) (.fork (leaf 0x1de1bc2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x5602c)) (.fork (leaf 0x1762b4558a3) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 50 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(start h 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 56 7 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x157ea8290)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1aa1742a853) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x107163) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14224447889) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1816fb2a8)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf616c2581b) (leaf 0x20238440861))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1d239c718a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a232462889)) (.fork (leaf 0x1d21e434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14d86a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x116a2b)) (.fork (leaf 0xf21dc39857) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a631c61883)) (.fork (leaf 0xde19c31847) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422644b889) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13224444809) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1a233464851)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x128820))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 47 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(inc h 59 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14b866)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219422825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2644a893) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x2b3)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfa1742d81d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21b435865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x173ee02a0)) (leaf 0x1e22c457831)) (.fork (leaf 0x1b21642b849) (leaf 0xda19426845))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xf21a433865) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xce19431823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x19a2444688b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x10f1d3)) (.fork (leaf 0xde19c2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7)) (.fork (leaf 0x1762bc568ab) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(start h 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 55 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14a8e4)) (leaf 0x1da2c45682d)) (.fork (leaf 0x1aa1d42c855) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61ec39853) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1d432863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a22c448889) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1568fc)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21742d84d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x102a03) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x16ced229c)) (leaf 0x1622bc56831)) (.fork (leaf 0xb215c2a849) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ce394718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xced96242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842e851) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1111e9)) (.fork (leaf 0x19623445883) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622a452889) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 53 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x14c868)) (leaf 0x1de2bc5582f)) (.fork (leaf 0x1ae17c2c857) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646a899)) (.fork (leaf 0xea1cc32855) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758723e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xc217c2d81f) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c728c9)) (.fork (leaf 0x2022043e841) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b42682d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a6ed2a4)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x102159) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da39471865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xf21a433829) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd619c31823) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15e27c4888f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba3646a895)) (.fork (leaf 0x108a0f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x6604c)) (.fork (leaf 0x1d62b45588b) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 57 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7da107c20f17f10de65fe88dd199223521b6c49118090d9e24a8c0486c714f4638853e85033aa41408eaa86bf0f8c24c435d8aca31dc2b3435b8d3a302c5368b0a86b30ef4600435785ca0af21aacc070a72150404f857103f50d4e5fe8bab11a50d46101888f0f4a1e7a1a7c17f0abd0d36605888f17122dba1a5c2030f4a1fe43cf434988c6117c0fd433584122fe2199c9191236305a198cb89171a10aa197ca7514ee07da195cc0b111e33140fb8a7516ed0c5e098813303f50c465ff8bf3062212cc0f9831b070d0c4e1f783eb03e50c465f984b3061f020c081430b87860f240fd4309a15a42f2135c26b1e190c1e1358f0a860b09ac784430384d63c1a08fc11f1c390c0608f8e1a85ff047c70c42fd823e385a17dc11f1c2906160c28e0e85f3061470642f3830a382a178c1851c110bbe0c28e068497092c6f842e9849637ba170c24b1bd90b6e1258dea85b3092c6f442c984ce3632163c2671b150b061338d888573099c6c342ad829635aa130c2611ab50aa61308d5884c7098c6a6426d84c6352a129cd3d04da094c69742a184da34aa14ecbf10fa102ae5f780aa853312b4602429397ea02942698122851f0fec0f94287868e0ed213bc12717e909d67908f2304df0d24600426b9e02000478142659be61ecc6fa425f91c2238c47288e703fa27444ea8c1684bb08145fc425997ea048c0118128849f2cd45fc80531801093653c8a7b03ed02a63a280a917f9092e6f282031bcd06167018e050307060c3e58bfd0309060e5fc8182849337cc6288df48367387c710814d836606fc5fb87f517f1047e70882391c2504466dc81111b75002e0058dcb1b7236ec0a6800b04b6099c6e5811f1afa36346cf800b1b9a36a46d9414d9b2231246c9411f9b7636e46b98c3b1ae9002e137811f04ce363c12d8d8104ca35c41308d61029a092c126824f04b2092400590bb217233c2005c00b19fd09261248d0c84b3097468b424f84b23492126c24f1a69092e1258d44829b097c6a9411f84ce096c0a5826104c6368c6d28d911b2636346be8d7f1ae635d46b68d5b1a9a047c129824d1a5a34bc6948d1d029a346a08fcd3d1a6e34e408f826a84df36a46db426d84da34640ff8d1a84db093468e426b8eda2fd2133cd830452361212dc14b04ca35ba0a5c26704d6096c129824d1a7e350469c8d2d1a5e34a468e814b1a3509ae1318d4e84cf09846ae426584ca098c12f8d5084cb09846af42639a8e000c6a442619aaa08046ab425f8496096c6a1424b849e092c699424f84b2093c691425984ba096468a425d84ba097c85c90b719dd097e0058cfc84bb0924685425b8496094c698424b849e092c690424f84b2093c689425984b2096c85b90b519d9096e0058cfa84b3092468442538496093468f424b849e092c688424f849e094c85a90b319d5094e0058cf8849f0924683424d8496343c126824f216242bc673424f801633d2126c2491a05092e125824d216642c4674424d801633da125cd0504932fbc680400b97d633ca004c0091946002a123c0091942002a121c009193e002a11ec009193a002a11dc009191e002a003c00918da002a002c005184e001a11cc005184a001a114c0051846001a001c0051842001a000c001183e000a101c001183a000a100c0011836000a0ffc0011832000a0fecbf117da304a0fdcbef17d630420fbcbed17e2303a0f9cbeb17de30320f7c00b17c600220f3cbdf0015075e5ee800a83ab2ef400541d39776002a0e8cbb90015073e5a6800a839b2d2c00541cb9692002a0e4cb470015071e52a800a838b294c00541c3932e001a0e0c993000d06e64c78006836b263400341ad9296000a0d3c949000506764a2800a8337250c00541998fd2001a0cbc7e7000d06563f2800683271f8c00341918fbe001a0c7c7d9000d06363cc800283171e5400141898eba001a0c3c755000d06063a7800682df1ca4001416d8e4a000a0afc71f000d057638d800682b71c6400341598e2e001a0abc713000d0556374800282a71b9c00141518dca000a0a7c6df0005053636e800282971b6c0014149800e1b64002413b800e1b5c002412f800e1b540024121800e1b4c002411d800e1b44002411b800e1b3c002411980061b34000411780061b2c00040ff80061b2400040fd80061b1c00040fb80061b1400040f980061b0c00040f780121afc00540f580121af400540f38d660022078c609001103b6272800881cb0d7c00240c786b60012061c359000903061aa8004817f0d4c00240bd86a2001205dc34f000902e61a68004816f0c4400040b586120022059c303001102c60ce8004815f066c002409f8332001204cc197000902460ca8004811f064c002408d831e0012045c18d000902160af800080f70564000407982ae000203bc0c3000901d6060800480e702f4002406f81760012036c0b9000901ae05b800480d302d4002406781660012032c0b10009018e03c800080c301cc000405f80de001202ec06d0009016e035800480b301a4002404180ce0012014c0650009009e0318004804b0184002402380be0012010c05d0009007e0028023000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x15cc0ba821302d2067a0c5c18b17ed0d8e1b18c068afb213c5fc456b90aa2fe22aec8db17f9152e46b8bfc8a8322f45fd453f91762fea29ec8c117f514ee46c8bfc8a7323545fe453790a62fe229ac00112a9041e0838bf28937126c60244998932301224bc497180902ae05380aa862b000418a453393922ffa298c9c717fd139e1018160847708ec273452f84721faa296c20100f9042e0858bf28207040c5f94105820a2fca084c10917e50e1e1c38bfe805707fc015420b84162fe21c2c38517fd0d8600283608a57150460345298a6e301a293c53d180d149629d8c068a3714fc60345158472067a289c23d0c19081e1038bf883c7078c5fb41dd83ba2fda038c00300e107660ec8bf683bf077c5fb41e183c22fda186c2030f3d09e613c8bfc800f001c186427b84f62ff21dbc3b718010e3e1c78bfe871b0e345ff438987122ffa288ca89180d142e4158bf68a1320945fb4507905a2fda282c82717ed140e5458c068a0327045ff44fb938a2ffa1dfc3bf18010ed61da8c0089f32dc460544f796ea302a27acb6d181513ce45c8bfa89e32ddc60544eb96e6302a26acb6f181504960928bf48247048c5fa42e184021cb2160c77d17e9098e5fe88e306f100fe5fb87f3163e20aa01ec03f007a2ffc37a8bf6819b0b840668dd91bb637446e78da917e604e46dc8dbf1b5a098c06ccd911b26036460240cd858236e426a8bf31b5236b41318d91019a364a272c4550692118422e8223044a30520edc1db17ed138e6058ba9112e1192270c66b02fe061226fce5510be395a094c12917e90ee660083b507720cec26ec05d03f5136e59a84d99616335458144b1896234ea160c2c11b850e0e1c1908089af0e0c83f44d585823712244c4891acd08261048d7689a3270c5ff44cfa0c2418c2f844cb8bd6176460a43cb9eee0f2c7bc44c79d5223a475540c197fe0e1c06083888983301418984a7093112fe436823703fa00140fd44bd9dce099c77244bb9d6e3ae47548eab1d3a31a474a44b991a62ff2248cc050922310c24d438b87162ffa25bc3f1092d08361068bf8888f2e0c5bf8c1687770f8c24b42eb892e31ec24842e3980e0c8c2b8853c858f19ac13942b5933e1bc44e042ad8ff21ffc0fb426785c60bac5fe893d17e9096e16282b484970eec6004249901a203c0fb41858bde111a0a5c1ff0dd504b6404880303ed02de04280b703e5047e5fa8277187204b2088cb1714ce112a087c46108ba3052075cf7707b63de2005c249096e047c0c282611c02092c16382ad0016052c12d82671bc2373c6f18d911b52043c6c88dcf1ac603ac5f9410f9ad635fc0888d931b2237446e78d731aea043c3b38bf4822336346bd8d8b1b4236cc0888dc6855b0ab46cd8da91b610b1e6d482c71b6637240058de2896f06cc71542499c7e38f425b8e2d049238ba25bc2611bfa0be418082e9836638a2130c2e9096e0b046e48261058e36d225bcddf0582370c6dc8dbb1bba37446268dce858309846d48db084c7094c6cb426184a60ab46ce4253858212dc25c826104c612c412944b9891235a225bc2091af112c660084b709622fd469c87031a6d12de5fc8d3900ae34da258cd3700aa34e2256cef3000e3bd2252cf2f000a3cc224acc011e7a30141bb8f3e89273fe41d68ffa8917124c2458c0720b62ca482c449397fe124c2458c0720b22cac82d449397ee41642e5905a89174164209905a87070e0c83e843d20f50e0e603838285934274123909e8013429400490a6858f0ab46d082c90412096c6be42ad858e122c24482ac891708246bd44899ac635940448bf284e709cc5fe448597f62e1c241c7b1117112060ba8213041908266b980a71ae908165fc8205011a082223fcc0b170e220c5ba447d92c2272223dca47148a305a18ec00106d60c7418a447397f61ec45fd8b87123a22fa238c8bf17f511ae3d888be87c32fec5c488ba87bb301c5438cd11511063e5fc840d031e213a141c3e107ba07ea13fcbfd04f609cc04e81fb050609fc60a4469813a07ea14ecbf9081a213c0c1818f053911966058b6d19b22dd2147c3f7051d09f613e8bfc88972c1465f8b0c8893302c5d38a6d16d9111e1a3855e888b298c53281f6887f20a45fb443d972a2fea21dc17d04e510e62b8857303f510de06780d303e510d64e789d903f906065fa877d03021de2211ca83180d105e81f8ac32081104e2e38b2117fd10460b48362881b212c5fc440b980e15cc0b4853c8813207c0ef8c5b03b1101e19f8571080b15a462a856280ab0154600428b9d520a2c755440398a6082a200c37b16d90ffe5388a6f03ed0fe61dc8c0087eb396c738402d805a2fca095c12b17e906365fc820f18aa0cd20c5c18d03150fce3d3879e87db41a411e906a87cf318c15a43df9f9211947e543c7825a2fd21e2c935127209da054cc05092a320c24840a7814e02a45fa43bd9f363ec21d9d0050476401a1d7d087075d049e5fa82e5024d0ec646e8bfc8487090c84843af8486423a1d6c4d518010ea65d08b99182d0cb6196896b180d0e8660085e107750e061c08bfc873f124c602439d885e31c4218439b961233945834393a07e15d48204383a0f6191c83e4243a116090c846432f865e2db21c0cba90f92234a1bdc9eb06f50dfe643849286fb2f345368b0c8317062c413437b93d2)) (q (ReplayFast.packedGroup 6 0xf410446959f021a4e7aa8f6a8d232fdc0d1868a8b1b041c081858d005207ea347c08708c60e7210dce550436395a23acfc908ea3f2a345cbf703f6183c01a862c8d13301425346878ac631d42b3443f887e142a341c66d0cc51a0673f8e868a6f3ddc0758397087215a2131c26317f906565fc8bfd0f7a15740ca85368cf329e433c467f9d5223cc755467d963e2c12238cbfb0f5624642384637980e29844b38b170c6d19ee1a2855e84c71ef4131467992b614d233bc6530ade158a33ac37506e207ca339c23f048207ca334c2c503460ada174d0310726175c81b904705d1199e787832d1e2112d67f684b51fdd192e2b7864a8cc713ac67284f88603172430185cf1fca174c17f83008cc3029c227465b91c2196a298cca50a61197e3d88bf688d70b145fb82cb08d62fea0a3c089020505066e88dcf0282051c0fd4193832611c232ecbf505ca048a32dc8e7182d15ae7e08fd482af057c0ab856a80ff01fc29646599faa3f9232acf0f06523c42328c1bd0565193e0288616873f129c1cf41598a0a0564283464d855a2c1201fc03f087f32c421f43018bae40641749027206e411a174c4b10926090c25e82e9075e0c02325c56d1829192647281fc85cf0b9c60a4647980a125c63e839e8c833a1c74e463f97fe1bcc58f863d89a2333427d463b91ca14ea31cc8e50e7614ea31bc4230326140a31ac6ef029518ce5fe87bd11c615720adcbff162e259c280815b0a650b8639f82e0830f1fcc405825b17ed000e5fb8003046e21d206ac4f3030e11c2068c0d101aa07ca1bcc55f089e060c05383788c632c4c586462f922a1fbc488462d97ee077462781e28c570c9422f84328c532fdc060860f03b9189e402880103ed189627784ed03e5188e53e8c0a87130e24637838c838314440e084228c43257429a461f922a1ff4488451b887a13aa111c0b10a35087610e8223069118765c384d48c372ff413d8c3d04f9100e5fc840306691866309860f010e0e7218dc31b0629185e01780d5034a00aa30ac3450629184e1098217069118460ec8c5903b5183e109821703f518365ff83270b8a0e1a21ec43d0c8e301a01ccbf70072085c0ef460b98162e1453084d48c131d84170460794d229ac0fb460591062fea301cfd507bd18062b786530ad1042e5f9810b186a04122ffc66b02fa157a2fec1fb087205c42b245fb810e041a2fbcf511ecd0bc67a88f6c85530aa417845ed9d5e3b0a2f4ceaf1d91179e17d8e98895b3a0c74c44a59d063a7a177c2ef1ce112567198e4c819f033c723448b9c66391a244c489095a3b12244c489094a3ac2244c2fb092a3a6a17dc2fb09163a1217dc2ef091239ca177c1b305f639720d9c0cf05de3922067c2d9036638d203ec201019e020c120807c897f219411784be848f246c1238a47165a2e445ec45e5976e2b7a2e8cbb70fa5143e5e98b4287db2f4c56e43838bfe17f2184c5ff0a1d0bde35082f684db1a7c2e8425384a636fc13683ed1bad0b6612982d906123702183c307070512c625883828bbf40f482645dba07a412a2ebd03b2095175680d902c8ba7406c81545cf9fd20c0a2e4cfc71fb5171e7e38fd88b833f147ec45bf9f363eca2ddcf731f1116e67ba8f888b6f3dd47c545b384ea3d72135cecf04d516c6768826a8b5f3a9c75d45a39d4a3aea2cfcea71d79167673d8e908017002c734459b8016399a129c59b04a636622cdcd951b5d002684a80088603424c00442f9a12a4262174d093213103360668e5085430334727400b819a002c7294261854238da066c59b05d20c0417c80cd04c237fa2cdc2a11c75135e1508e388013425c0044243a112090a1c1d077070512f683a84d6860f415c18344b1a0aa0c1a182d0530609124e828830486073fdc18142ff9fea0bfa1d9cff30766124c7ff43b38766402a13acf1f04e90bf678e82fc85e73c6417942f19e2a0bc2135cee304d50b6e77082da85733b7415c42a99db20aa2256cead094b3a5c24ace81091739bc244ce5905f73914177c1b31c610b666ea826c83670fb40d982fb05de37dc6e982d8836706cc71143ed9b7a0c266ca8daa841334a410442c99a4e0822004c30900120b248514009801242aa184c30907da0b2485043ed801242a2183c30720ce122c82f430787da41ba182c30520ca122c82e430587da41b2181c3030926400a181c3b3201d0bfe17f849320010bfe1d9900c84eb0bfc18182751e590c0e2528f3a85ff12547a442fd85fa0bfc13a8f2a85ff129479c42fd892a3d1a179c2f305fa09d479442fd894a3cda179c4951e890bc617882f304ea3c9a179c4a51e690bc624a8f4284d709ac17884bd1de10bc62568efe85b70c1c16d84bd1ddd0b6e2568efc85730c1415c84bd1dd90ae62568efa85530c0c15484bd1dd50aa62568ef885430a8417f80cd1bf60bca150c1b31c4d09b613682fd05e20b6c6fc426d83663892104c2b904121224154826d054212c22cac7b517f511f64708bff11ca239c47181fd08f611f22c9cb0b0be230020b0c20309de059c0b043f384060fca208cc070ae610422c8c20101060fa403e434f974e2eac5d6834f17f90d6e34b835a85eb099c17a457798162e1c5348b6e847b176411e8577079e18322c7c45518ee115a2c6c06700ea114a2c5c4591872114a2c4cbfb118232a445f419f8472) (ReplayFast.packedGroup 6 0x1dae00e801706911d9e13382df0a7314e45fe4765974e13c2092cbf50256311409244ff975613aa27ec4fd09fe07ca3afc88b09a91d7602883b48eb7259c5ff46598cb2409a3accfe505fd0d366058a7b06991d5e028802a8d77302c4ee8b8911061aea3aac0d702191c0e36c8a6d181509f65fe82dd02f209f21ffc6631815039e073852c81ff03fc07d887f07fd04a65fa8129185e04aa222c4450895135e26b85d287ab0f541ec8c1485df06cc17783f50436390202bc0570e062fe21e3cbf5025230c41e3471d9fa20ece38e8fe10765049e5fa8053024d1aae42d86aa8ea724b448846cf832e07f220bcc07203a408c81c85df0962090c36783af097a105c24946598e363f0432c82fe87b33ddc1ec8f788ea311144af853487ab3de47bb83d518010f661ec8c008e9f14ec65a854a8e9b15cc0bb86868e9706ac0d781f2820f041c5f9437786ee300209fc64b027e051421c4567818e07ea1e8cbfd1d26131c74e8eb285b32fcc6d482d8872b3ddc7bc80eb072a0f440fd8349012e163a240c48117f1134601a821703c912ee6038b870a0502fe2af80bf0acd06e675c84bb1d263a720abc4d10372055c0fe42bb85763104159474783e610dc015443b97fa19ac21d40db81b61d1a3a4cbf7058a07720b5c16b0f662fda3a3c0a10a591d1638d90268bc7178c2b34741864a10b2229c123187e0492196c45518e6114a194c329065a2ffa216c433186a10b239fc32503f51ce649684b8811302245f9473591162e245bc472f8076076a396cb8909e508d61188235021d1cae133855c890b12145fd472997e6245448b8bf7006a04122cacbf702d6077a242c88b090905ae0b58595180d1c9e33884f68dbb301425383f10c8d091636e824517f91c965d484f48e472fd4098809b025101b6081806d020912761f180d7098a1272117ce551cae08bc11b81fa8e430294227471f970e0cc41938c068123076c04881dc87cb060c3e48562826b04d409b8c1486370f941a2831a8ccf03940fd462f97ee1ec458c85048bcf24bc31745cf8146164202bc05718010ba681885d70962090c1749037208e124c25e83af179a1b3a267c1af03b50cbe6058ba9065d0b6612982d9027236e2214c429190210aa25acbf902ea084c1054301899e12d43338f871f323e0418042e9899e0ba226bc4b50b9d0ece25a83b284cb099426b42a98caa0aa2179c65505e50bf632a82fc8b6719542d942a184ca0a82130c26504c1033613280cc8413099410485e6819f082413280ce89130994104848885df099410482ee8367099410481b285b3099410482d884a70994104825285f7099410482fb1d3d1676005859c8963133c2584307899e0c1a182c4cf0609124e26784928bab199c2ea45d38cce174a17fc4b505fd0c0e25a8feb06051c7633390168e37199c80c471983b601040f04717836e06ec0f9471582fe09ea389c2bb18960af2376c88b11062ff416e86ed18960aea388c4bb1cfa3a1a387cbf509a604a413b80a1009e07ca386c23b1829042649788071221041e0848c29020d1c2e4f189e503ed1c265fa80cb02511c1e1f1834907391c165ff83c9006e0e3237fc36b06de07ca37ecc0b112e2eac27a46f9912e2ff21ddcc05094e0eea37bc4a707390bae1758c0481b303645f9469f9f420f7c34f46f5837a0b7415d4417a08e412420b903120691bbe104826503660fd417784df1c851bb6441888b17fa091416e82bc8dd73d8c6008f851f0e1ba61e586e79ed63d2c7aa435f980a129c1af46e58cce12d480f8c071ec630047ab8f6b1f0e3e647d68fc11faa3f9417f9019204e1aa4811901707663f847e88fbd1f523e5c371cf811f060f2c7a585f68d53133c81c86a90bbe0c1c24986e1848612f41d786ce8a7314e466184b88dbf24b444a86988dbb22145fd46db963e193236cc69d08c91b5e602849b0c8e0dc4068437f89560d9e1bf83668dab13141f1844e8da72c5c58646cd922a2fea2cdc95f0845002e132859b0da6390436886cd00151b4e150800a8da3086c7164667a022188c80942659be6199c6f98df50da209945fd46d182d62fda333cc070b2a37d2267c4cf180108261048bf28cab19543338bfe896b2fcc25a46cfa1360022366c26101991afe06482e50cd1019e0338065020d16b606481af0d7d06c60d885e10b591b2e26f8e2e8d7b0b2c16484f2882b301406b839e881f06bc35e4043882a103c081402d808600b401545f395a62b440fe42278be6178c583404b9072089c025818c8d9306f40df8b048d8f1a3c31581fa8d8b17cc2f18b0c8d870cfc22f858a8273374409c8dce893b129c24e46c1868e131422c403f97ee216c3f9803e87ff07dc1ff87c7069518e631c8bfc8d7f013c35ec02f00550e7e1cf8c048d77302c5d586628d732eac33684588c772ff439b863a8d6f2ca42098c068d6b0c7c35941b989a206e428046b386860c52358c03300551abe21c835c80ff025c03f4533980a0dcc248c4c509210c067cb8faf1f820c02298c5310a651ab61e881fa8ca30b743284689980a035c344864718011aae42b81fc8d53411c1c946a7a06a410a352ce55044e395a351c1750ae60d72350c1830ab907b60f6862c8d3f3ea434dcfbd1fa115065fd853f1962150234cc73d0971094e6d482528cbf00f408142c9858a197c5fd42098592))) (q (q (ReplayFast.packedGroup 6 0x12b43ef48559f0220d47d446718ce220d2254c96709510c067da8ea10d023b2c16d866f1d3a3acc2dc8f6f1d8e3e1415c882d1eaa16fc7b5830090a73ed47d7884c88d3116422a833b08d1214676382b8909f0fd47448e9c8ccf11643d98666909b3f042e4860309ae1d642eb8745206e411c425c4930dc10e361c68bfe862b0d0418a438f94b21b4a1c6c38f185a0e32420c5cb1619122624482a8907f0374050812286cf0d9c602483d813604a241ccc0712ce2c5c5c98422906f0f2c7a5473594da2f2c5d387348fe32ffc25583868fd3114c5fa475f98162e243af448397f62e4c24145e79796179a3cbc135023d1b8e2e084d688eb390423a8bf88d2b3d8c6008bff1e9a0f2c34a4475819e1b8a237c47503f63f242378fca8dc70fd436582ee8ce33d8c6008f571ed61b8a25ec1830f050ebe33884f08717220c5d483fe806705ac0f0402b97fe00cc01583a307150b6625e83ae81b3036416c42ef8fd2036417744178fe2105a174c7f105d11aa63f886a886031e5c3f883008dcb1fc43cb86e48ddf1fa406c86ee8b7f1e5c2df43bd8f2e0ef2104c0d90fd20822067c0d9019d122606c87e9091106ce06c81b284a7036412943f58fd20fd217dc7e901b20bea005c7e9001639e474842438fe2090a1d7c7f1075d20d63cb8f9690671fa473b482f8fd239d2416c7971f311e0e5fc892f0e021e0a324c8e30c91139e0b384e6809b00cc02646e18fe20c1c370482b8b0608a42f9482981ae3012413cb190ffa2c12397cb1717fe172c58c872f17ed20962c185608f531ea438d44db94da136a31ac6fb0c6917a62f482b89047059c020481d97ee00ec40e44e394da138a410c5cb1609207e6058b870ebd20765fb8167103717140ed4805962e2984582461f925a21f430f48018046016c0c6407580ea01742b347fb8de607f23fbc0b1013e078a0b1c17102c6139a3facbff0b8a0e1237cc66b0df2302a3f8d0830cda42122cec7e91cee16720dccea303711fbe0c1866d15561a1a3bccc0b179629b427b421d843a1de408741938332064a3f5c80b03522fe23f4ce6b048a39b2388cbfd1d2a3a8438847e780b607ea3f2c69d09e11f8e3a290368fc3201c26d47df8bda0aa203ec0a307d201f23eec457187a11623edcc05093231fc24b46518d2e19423eccc05099a1f5e06584988fab036416c47d38cde3dba3e8c0cb092d1f3e4ce899f03ed140e0f980a3089d12a66038b170a05126e602849b1896126224fc49f0951133e5fb802f099d1f365c488830d050d5660381fb064a0d52390c66b0e411f2602e810a8e7f1cfc1a487c903f51f2e231809b0b1d1f2621c83608f8b029422847c185723acc76347bf815e07ea228c44f190211423dbc7b709e91eee1a486c308aa026c0fd47b9980e05a42b985288cab10ac039843282fb05f40b042b98caa0ae2154c65505510b6e32a82da8b6319542d8426b8caa09aa3a3c6750e8d1ede66284f0887710ec11f8bfc8f6b301c0f981670af9172e35b85cb17fd15f6603862508720d8a19bc807125e15f2159c3370629022e046808b03c1038616e82b2809b0384026802a8e9300d411b874882172fcc01a810a8f671164035844e8f5f19b427b47ad9ee21baa3d5cbf500a61972340ceb70372131c34046f597ea014c08f45838b0616140fd46518dea310432846cf82b21b3c28340eb9eee3de407586ac82d705ac5fd45e79116179a3d3c08f0ad11e96447889103ed1e8e7bb84351ef114be3d588e310ae14ba3d0cc010bde014c1da479f8bde30023cec77f09e91e6e21e84f68b97104c2e58c0716322fda32aced505a23b4a066c655019a1e6472540cd819a398a3ccce551cae390c6308e408f2f3e3c3bf8f8c8f1f2fec5c384f28f131e243c781fc886310f427b40e594c2301a05ec4af0942305205cc0b9017a10c2061c0e5018610c2187cbf303e60344187433986720c523b0c7610ec607da3cacc0100a613341da47918432085460a478d961a32f4581454197f62e24441854084b32fd426482588f1706142f78347192215823becc0507c613143be47879c5e12545fb8e5f1cc2086c720848a8f0b035c16283e787ce0ada14cc29917fd1df660283650ef91e0e5fc812d0819015e13382dd0a75015602b805517e91e06127825c8eff0ff460244a9895230523bec4a309351dee06b8bf28ef3087c11283488ea30ad4385464d970a1c522d7cb190c99167e2d7859f1d523aac7508e9518d23a4a38dcc07170e108a38acc0b09aa332427845d58ec21d8c12645d39b7203641294041980e149c0f081db008210e2181c3030ba90bce18185d285730ae417942a18542398a32ac0cd1cc9175638d85d485fb1c6c814427585fa195413a8f5e8d6b0bf47ad466f85fa3d6217fcfe705fd17c62f88c0085a319bc1688bf28cdf2fdc48e8bfa822f045c3a843eb86e20fac35a460b8d3a182a165cbab17fa19bc38a42c9858a0b2c16485068eef2cd460083470be2157a36fcc05098a0d9424c4505858a0b2c16485048cf3267433c4609898a30020c3c807030d088e44487310c110596603816504450ad615a8bfe81ff046407f440f81a6103a31ec6df17f90d1631e8bfe863b13b41fb834506390e261c48bfe8ee70ca45f6896e892b099424a476f87c613141a384568bf717ec5f946638cc6302a3b6c3e30d81) (ReplayFast.packedGroup 6 0x301c58b89670845042625383130c8d00ae1fa84a4800730141f180030bde3002001c003068e3002001cc0117f600ac605888b17121a0c602828b17e61e7c60381df0be22fe44038bcb111a2c1c0018bf509921ecc43085cb0fe2188c5fb8c07058a124433a81ab1045000e4468c0117f6302c5e58bf911161fc42ea810912262fdc53c8a7b058a20a44978b130b96201c5c483ff14da188c34185f1098a1ecc22780a7044609343c187010572052c19b818f087200f40018237081221ec0b585d1053a231c29f84a7028d077e0ef83471801077e600828b0056302c3cf8bfb0fe2188c2f88bf9100e2f2c6028bf303be222c5c4868317ea13243d98257160e172c430804085531a6c17f4041980e2fdc16282af0b5a01040b386750c29095e5fa84c901960ddc1af41df80562fe41458c0b0f3e301c5fd87f114f2188c5f98c0517ee17c415782ab03be302c5e58bf911161fc453c8a7b100e2e243cf8c070c461a0c5fb85f111321f3c1268b070f061c042e583e5066e30043a484c50a8d077e5fe817d1802222c5c486831796131412b844f03fe029c111887e81e3078461481de81b30d1c26286c10f6603c406c80eb1e960fd42dc8f55095a1eb42f6882d055216fc1c682f110d10b4e7c18834857317c42f784bd0d0d0a361b28490851730140158bfb18161fc45ff8bf714c2301c2e28bf3095600ec1c38c0085032fcc01d82c5020909fe605824d0fe1095631187f0810b2fdc16281ab103900ae5fb80850cd62fcc602802b0f0a2254600402b980217c45fd802b180a1a7412a8c07010a19ac5fb8347098a09fc0d581af10ea13b412b427f980a1a145f9808517ee131406b82c5050219ac26282d304fd0a063898241047e19d41af402b980a30045ff8bf301ae061c6058bf717fe2fcc255803b070e17146038a6117f61a74305864d10ce09147ee802a8313062450a427f8bd60d1c2ec888484af19ac1a384c50d660dc42814255869a302c53086d310ce1f3a128c87108b107b660283e301d3128c24c402b97ee0214600802b17fe0f2c7178261019a16744198e7d1d16167c75f826b1e9a16cc7b185bb1d2a3a842f585d905023adc76582db0cde3dbc7c2882d0b7e13141a38c0b14c219ac5fd8b8920e2413c3f286850d3a07b45fb8c010bde2fe45ff8365098a0d1c3358553153a09442e2831d10ea05f4074425197fe300434e8bf70be20a2c2e5886f06fa12ec0d3812c83db1064818882f03da40745ff83650bd617643358853207e152413f876c83db3a1c41a8e9d0f821a52015c4c5068e2ffc33585c5063a21d40be802b0a0502160428bf3180a035c6028c01098a0eea0c3c37f180903ce5fb82c50346101c34540d99caa395c117823308ce11b426540859d7e2fec5fe8e7d1816220c602860b18960214146907107c638bc13080cd0b3a20cc745859f04d62ff42638e931d423adc76582db04ea03643c3882f1d0e0f4476382b90d6a3d8c7b785b70dd620b42df8c01098a0d1c5f98c070726407c34e90310f9a2fdc82787b301e23d2c7aa8f6b1fba214c41a8f810a6e0d7a078cc070b8a12ac01d836508160c2c1c840b383e61bfc358408598162ff45fd888317ee17c43118c050fae061c1fd83f70e962fcc06b82c504b60adc042825101e60a3c12b8255005e0c241c182f70a1a18b40f680f1016617e42d682f4830f11445fd8c0b17fa220c3118c050fae38bc13080cd0b3a20cc73e8e8b0b3e3afc13584c71d263a8475b8ecb05b609d414690310f9a41c45f980d901ae1e1c4178e87180222347ee8c050a8640fc2a785f1209e17bc262849117f2113c175839706ea3d2c7bb8f630602407480f8625162e018c0c3839a88a32fec6058bfd1106188c60287d717ee2ffc29583fb07ee1d2c5f980d704b612ac04284508a572fec5fe8c0b1106188c60287d718022ffc602836509222fca228c6ff06cd10663c385d3014a11421c6cc07203e0e4c429427f821e0b4c5ff841908be11741c683c904fd1496603852b189e149244dc1350789226639e8222912b06ac0d7828f098a12441d2837110e91fc66058bcb0ebd1f5e34e84d51712302a146cc0b17120e2a0f6cbf703460a340f64239847203aa24fc6490ab9114e002878883c718b40f1816b08450bb61448bf485172fdc5ff83650fe22fca142c4c90fad0a065ff836505020a2c142849e851302941768452850b3aa47558289050a0c2a3e8c4c90fa1224e17e903684b7035c12d488d86ee124460047978f2e2fd23cfcbcb0be2298426c88070f3d222601781f290c31324430488787c6043c2c7481b97ee00ec40d488587c6043c22c4881828604fa2d6c3750b5921fe1268879825a13622a3c5470a8a15cc33348779d960b6a43ac1af0356140a30ac61503e51fc65ff803b0fe11e7e3cf8bf890e7036424548718f66159e02f856690cb397c417438790ca0e1a437c5cb0b8a0394585486d835605f2281c28f0a0519366058a610c9903a6359802b81d200aa359c347051e1acc281486b897e395a434cf811069219e6058b89112213521bfc36506fd21961cb838490c7122c1fa402b97fe0da40154491892230121bbc37718090f0e1e1836090c30284227485f962e29641c78cc1161121761fa8e88893f127c1c6485b87ea12b2234c3e3069211a242cc4c51801138e2718c0a90af)) (q (ReplayFast.packedGroup 6 0x102e600835918660efa0c9c40b181505660ac819288e704f423946ed864a14922fdc88b170e13da09fc049066904f609f8881027a10e2239c10b0bf610e20d8cbf717f61ec444182d108e6056432440c389d21a5c1b981b08173030c05c85648857129c041842a86ab13dc23f843d06a916e6201820d009216e2375c20d004a097212fc25f160d1b8662c8206885f118c21746cf894e1f62359cb19162e2fdc01d8bfe81b7020c06d44f1980217bc02984f10f41195653088268acf19542b38432890b022424246b18f622e1c288467d8ffa19f2241c48317f51ab658b844a8d4f39045fc8bf71c5a137c43146a58f4e157a1fbc3f703f513ce04484f28a1b07ec21c850c8c3705cc10680af0c351a6e04486958e5a2fea340c7b10e3519e62318065085d16c65fa81310b6119a604181068ccf05ac3d881e0832703540c981fc89e331e41db425f99c22c12039c4f11396097a032c07300ca1152330c7170ead196e74387111d461a0214cca49053118a614787208827104c58f81e08c4f30041a384c50f42028433a4615898a0d1c3d944a98952301a302c37706ca20145ff45f997ee2fcc5ff803b00da18a2072c667087203943d745ed8f5e2182117d047092608ba2f5cbf5099a038c3d541e397ee085c01a81e288a72fd4098883c81e303c45fb40cf97ea36ec09c80ce845f1b8422942219caa395c1178bf709be2fe435282208bd3302c44b87248bc718b404887e6885b0d2421645e1848a03843028bfc8bbf085c02484028ba7189420245d18d0a1a3460a42fda0620bf20d8c5b50361045e3e7811703ed13c632d89cd04bd0fde21c833d0ad10f6e262804900a20a3c33342c797fa05fc16343c787b61ab2049cbf5062e07ec04983c684af24b412b42cb981613542788245059501061fb80408b7f0ef42e045b982e607ea241c73109050b9e16a82e68b0f056441545818d9e144227fcc0b112e13fa110c22103f5156660384239632298421145458b0215ec60a43c183f60c2c02483c08a6340c41c986a68a4f14c45ff45138b0e144a286c1750bc501c60a2807085172fd4102828a897f05d42b9868689771dfc24844539796302a205c4eb19c613521e8ceb305b50ec63118b0285d72ff45d882ea866f24144808b02862b2fd4172838685ef00ec25581048467302c44b8ba90ef1000e00185ef180108a600c801700361a2a0cac0d70cd103ee34b8c0481b31d6c280404186e20c52001c0d900061dfc602804101f6300415886df09562fca07dc04100061dfc600828d17e501066058bff180201046008003180a1dec5f986dc81f303ac11487a280832fe45fe80d91256225c00189e513c6189c2f08bcb056217c443f80fb05ee172c43c8b5b0c46267c3cf8c0713ba1dfc60284c5076231d45fb82af052e1a145f983d10d0a0a5c15785e1133e03ec3cf8c070bd6176463a85f117f22fdc0208701066e1d8407c814b030600f433b81dd026a08cc2dc810480831a1415184c50e460104050819510c10f465fa8701066e1d8407c814b030600f433b81dd17f608cc31d84cb097e128403641958ca60bd206cc0d917fa302c4418bfa81b32fcc001877f180a035c2298bf30006301406b877f180203642288f4a81b3000c60589e517f2278c60085e1025a30143bf89dd20e2390471787d509163afc2f88bfd09761a1434e83f510fe136481881ff133e29845ad839b0d6e301c1c9901f180217842f884d90c4638bc1308e411c960e345fe8e93019a3a34750868110ee19bc005859f04ea3d8c7b785b7209e17ac7da8fdd17f22fec73e80d91d0e24d41e881950c7621443d18f550dd6102a25dc00318022fcc60280d70db9114e5ff84ab0dbe3002228c4ab0dbd102e7b584090ab10fd65d4870281b33d8c2ec8bfd1d2638bc13080cd1d1a3a84340800b0b3e21dc13a8bf7081630145fa84c9203e0e4c7da8fdd17f639f42638e8707a2214435a8f6f0b6e1bac20484bb08a214345f980d90ca615141fa81350a4e1f640b38371075603140f943f597ee0fd45f984530b731284265400397fa000c35d8bfa8b672c341cd88090499156e26480cb0fb5156643484ba8007000c2f08c008a1b3a4c2868bfc8763156c1c085590cc1090e39b83b08013090c00445b1813604aa2cec22b03f5154e35a8f6e847308e43d144bd995a0ec2228cf6318023d5c2288f6b1e960f2c43440c597ea031425e454f87a221422a4c2530915151e7c283908a8700ec25581028a57099c389450d97f639f426388568a073d2c22844bd814204aa25dc3eb109912967e18fd48947011421c44539caa08cc72b445185e20b4c7b185f6882f21ac72a42fd85fa105c81b8393208e177c42540f981fa03e43c142758b6209d2135c26b04e910662d885b285f309ac2d9424384860be2204c82d0b7d0fae4168fae872320b47d642a1854220ca066c0cd10650b6e76682da871b3984417428d851a30121c5c7d118090e1e41f8bf487070e2c6054337866e2fe21bfc4630cd60f8c262809d068e116a08bc0fd022d0c2612286ec860313b41f542ff93c619e217bc2490f9e2c1a17acbf5026a1c22175c7c705390ae66e88dcf08a6050214ecbfd0e861ce2145c31704ed01361b7804c84e706940d081f2809b0694026425790fa244211bc27300d209ea111ceb30bd1077e47a81fc831f) (q (ReplayFast.packedGroup 6 0x7ec18884588bc70ddc24c45b78dc209722d5cf631802156c2dd88370cdd162e1bb83650d5a2ffa285c675004d056e3a2815a850f3004262828687f300d408640bb8f2a02ec1fc4343980213341a144ad88ae162c053866d0971128e5fc8e4109be1552107cbf90346083a0eec66d09e905560a781550a1500965fa85710ae60c5c264811f0e46128a010c021004a0772205cbf301ae301213cc40b095901a65fe809d00d209e22cec20f17f116665fc861b17f916261bb85cb0b32112a2c2c7a9180d156e2db8f631edd122e3ea848a885b007c00d842c8aab392c432452d8cea1b3226ec0830a590c8600f801b06410c4619d8c008183041406084dc834b2fdc2fc81a1034a0c4229fc37306ca2ffc297cbcb14da1f82293c55b180913ce082806d0bc5041e39484f3020d145e6058bfb110629b40ef4509926a1d0c29c44559d423ada03bc7bd0a5d01a6034807708a913e62a6855504b912ee22f82350b3906661b9819889530f8c38d4483979619521e1c05506ee0d1c26285ef07690c861a48321078511ee6038b85095111c637c87ae84e319b40c182710c79083e0b98213041d07865f980d7180902be02482170421026604c80af03c110062008c0a868730041a187a088d311a45fc446b97f205ec234c5ef04b910c63118597104106661bb8365033110be2f88b350dd510563e786a687e730047b180eb0b750cce3558c0a863317c43c0430b898a11a217ecc0106ca0c2a170c66d08610b2624486e48567201c59a8b02845f29ec126837b05c1077e21e873683ab2fcc06b8c0483a72ffc259803b0c19073610e85b8838f2fe410b813e83870c7c02041b587c618aa0cec3190565066e21e86828333217c5ff418f8eb20ecc18182fc8313021c217415f86ee1d6a0add0370bb608ba06ccbf317ee005c00d80350bc6042a044cbf90c26083a021cc0517fe010c4458891111e1f3c5c387b101a6259c5308a8d048a220c5fe80d902be2fcc044815a82bf1a5c34e880482b718241dd411781460b1a06ccbff17e61f3c530818f0ffe1fcc0a6811717f209bc16e82bb180a194434e87e50f1a19b454c85f10aea05fc2b040438086301406983770c1602245f984a706cd022606b8bf280872ffc5c38bf303a6022414c8a47148a010c5ff8089180a29145238b8701a62fcc19989670f62298454689b1039a03640af815b03aa01cc23d8bfd033620c428487fd0fd6182c3c2415b94c2034c5c3815b0f6224642c4415b982e074427c40d992ce1ec454681cd038603640ad87b10e6614fa0adc1fd159e11c423d4043868a18fc0ad8c05170e034c5f981d30666259c3d88a61151a07540cc8043033200f40e98a6101a61ec40cd88f5033a07f40da86210312120c15641898592051c3c74043982e2b2c0e4864903fa2ff4399860b17e600f435e865f0086121434d841507ce20542d5839a82b700f43d8846b028e14fa06cc1cd038607540cc81df08f502265c380d317fe2fcc0e9833312ce1ec45308a8d02b6036429381c3011206640fe8733031102264b38b870f62298454680d3038e02245f983f3094e30121f9c46b0cbd0cce5308bc509a9074e06b8c04838f073450a88c303a6071c19940d393ca278c60280d314c20fcc2d7869d17e6035c60086dc887f05ec1ae43f393c630143bf837707e61e944cf8c0117fe131421f43f3980a1dfc1f9869d111a2fca1f9c37713c6279406982ad16322984602877f0f622e1c58585f11802131424d83f30b0a2fcc5fe81830efe277460284c50936298425d84ab07ea1b645ff866d118e232c0c7834706f2145c2b043f3980a278c4f282ad14c20fcc3e78bff09562fca2c2cc0506ee1dfc4ee80d31632278c4f282ad14c22c2c2f881830ea62c645308c01098a2c2c2f88b870f4e19ac1a386150eee15840138c910b091d4e5fc8753154611923a9cc01098a2c645308b870cd60d1c30a878b0ac2009c2c2c0e50b0a1ac221fc49b09562fca069cbf301f61dfc2998c0080632fdc3fd843e801f034c018800e841f2fe41068c33041d081e44b8752811f023c10347ab8fe61e9e5368b3516151d963f9814d0ffa2fe416e82bc89bb01b426e83888d5729843b2443f97ee1fcc355843e8f0f1c0c0ba81fa8f07129c383477b814e14e23b2cb870e6d0c3620886ec808b011408f41e5842605a40f24033861a0d44019475f887a13da3adcc0109a60d1c3d0474f980e1ec458c81c085932c6416446818d02301a200cba70802331427a47499816298423f46ed980e07ec21c86ec8ddf060c0bf84b881e32fdc0b4821301e11b3e605870b0ebd1986605837b089117fe1a385fe88171f5420542ef8dde0bbc5fb42a18542395406682611c5e38b462f8e568b9b2ffc35b85cc8b7316e45fc400f801e1982366c6cf1809121636684848d631ac460345df8bbe2fe2302c3730c090bde17b8bf28a87150c5f9473593ba1cd239cc5f1167d1cde60584f719b61352398c74f17f912f65fe84bd0ab9193e1ba864e88031d94605411981fa04646058ba708011cb600d801704411c9600f801d044118c659786308e43183c078471b86921f72388c37106ea19cc1b886750e9605f2384cb1f0fe60e6a353ca610d59009e1df8027076909665fa80a504b11846530881e88eb18445fb440b88ea1a9a185c30b08151c0e10686eb0f7d) (ReplayFast.packedGroup 6 0x1b32034cbf905ba17c42cc84c514da01943368c3d0cae1b340d68681010201a400b806e81370dec2004081898a006c19d84a880d32fe42dc81fb043a02d402f822500b61c32032cbf905ba01a408940578dc22c7c34e87ab17f200ac16e86850d1a1fe43ff814d180229b433086ab098a0f8c04d866d1752015c056878d01020194089849a81372c7c34e87ab0dc2312c0158c010ff21ffc33084c514da1aac3af84f7170e301c04d878d0be20f8c262805709360dd41b8867317f2312c02b81b507c6131424d82dd0d0a1a340a68bf317f202543478179015616e2089c5f107c613145fc82dd06ea0dc433985990616006c21785b902f213940518674815b0ddc24d408197f217c454886b1073a118c22f81cc80df0204383867500de09f2055c25d043a0e9c3ee4057894e2fca015c6e10ffa00ac75f8b1f0d3a1eac721800b1d262ff426385a31802312c3ff888307ea1fe433081651e960be41ef8fb514da2ea423f901f180e3e847ee879d0ebe41c47b1904f17e6129c1f782c504ca1a3c1108e7d1c5a392c43282a10cb621dc2d587d3077a1b8c089402b8dc21ff434e87f90ffe2ff4441866114da2ea43af83f51896053458f87ab17f2300405587cf0f1a015c5f98a6d0d3a1b843fc8b1f0f5605343fe802b17fa2ea444187ff07ea1d7c33084f7170602ac3e7878d166617c436681f7035a18c460083df1f6a11fc80f8c071f42390c0058e93098e168c7ee879d20e2312c75f8bf91ec6413c22884a707de3d2c347822105f202b414d8e7d0542115443b85ab0fa60ef42e084d7022638b440c860f02de0ea410688b3088e060c493855c82df204c40c853d00e613ea02bcbf50bd60d5c050805682cb13141b281ec8227131c72182611c9621947438e9d0f821b943ef848b10b502b675f800b1d262ff426385a305f20f7c7da8fa1057a0d5c1338db90c7618ac11c8e4b0b7621941de80cd0b82115426b88770fa6151c7e08fd50eb21d143549023076617dc4348f6b1eaa1f0474e8e7d1d0d02ae60084c50d3a2ff423f879d0d9a312c342868d040205bc04d878d17e61144253835f06ea19d40898c070d1e0fbc2f88bf9053602dc03c820d04ba10bc18c821d0c320e9c3638457043e059405585cd04da02b2089c2bd04ce14e4553409b86ee0d7c5f9405797f22fd41728c010be2026c18c80790ce900ae37087fd18961fe43ff814d163e1a743d58bf9180229b4168830917e61aac1f181dd0402044c1008c010ff21ffc58f87ab17f205341688309098a204472b88171c5a2fcc40a87fd14da093c58f87ab17f20b4418483e317e6129c6d489191c86300453681c518021314536904f1f42129c1f183df065e0b4418486611f6a099424a8865019a122c42e81b90016167c75f887704ea16ac1de85c10306300426290711ec629b45978b3315461b3427b816f170e22bc2238fdd09361b7c80f8e7d1d56015c2d0837506e23d2c26b802b057a0c6433987d30f8236e474982c8865f2c341bb835e838b1f3c0fb878d0c622ccc55186cd09ee06b40e28446849f093c3b2823f0cea0d7a127cbfd17521cf421984f682272fd408982e506ae1e3418c80790a590776370869d0ff21ffc58f87ab17f2053416883090cc229b435583e317e6129c60084c5102a246448d8c4b0d0a1a343e781f70f1a18c42f88b33049e0ea427a8577032607741978aa1180e10f433c8bfd0a6a06d416e8329077216e2219c8af0a950ee610e8432875306b40e2424f888e0ea427b41c58dbe13ec0e28500813730042628bf917ea17ac0938795049e0b9404d834107721c5c10246e18d3a2c7c5368b05180213141bb8c4b06be2fca36cc21704260c2a35ac3e30d8d12e65fe892b0971094e1298865071a1e642a4466f8c56392c1c684a31c5e1522135c5f9019a167c22a826a820f041c5fd43919f0e0e421f5cf8707d510267c384088ab71ad42ad46118d6a3dc2304c66f0ab50b6e75a82da85430a8474545fb85423a32005c2a1001503360668e8c8bf3033400542ef85de3a2224ac7d5092909963ea826484a7094c24a4033911e00ca256c7dd0959164e2c986088a131e1c5fc428798aa3004143817b0ce912ee009850882fb1d2c0be40f581ea12ea296c52d18090d463f683508b170dcc2fc43e986e6162a18ccb3506310da62fd8c0a801f0da400740db87d2036a0d0c611181505860d0816088ef0ddc23b46cd8f6e302a190c33b06410bee5fa8dbb02720bea355c70b0fad1a6e5e585d5040d19a634e8c048c232f2c308428989920a2231fcc0106ca0a1a31ec77f08a1179e2ea85e684d721dc135462b84a60992310c17f0f1511565fe8e93098e11520f2c5c503c90dbe1bd86fc86d70dbc1b5416182f6058230dc9f713f60ad22d0cdd10f26373a1b5c4a706d600ec18744778be216841cd428385061fd205dc60f064a02ec23b84870865045633e8bfe82270ddc3668c00811f0454089808f062d11462288c048c1b060c27345cf81e20c5a1f7c45f0e81039e60284c90775025660284c506be173c33a4081810202541f7824101cd17de7da869e8a132fcc068866887bb14245fe41918322065c1ee42d385a63d8c2fb460b8bde0a1a304cb0506ee0a1a23cc0830ded11de23c84770f21158e0bb85730ac505f6339817d03e517e634b849c86a31f0c1a843118692))))) (q (q (q (ReplayFast.packedGroup 6 0x3a7409186090fa6050402a877505ca1bbc03741419b72050400285710c921a841ae41419c5e02d45fb821b0916217474e839320623ed40a08209044639f4244815a834b039c5e58bfd011e095c602888b17122fdc5f982c5020e1dfc1b9829100aa1ebc19b85f11802131430a86c1068e1a2c06383b683431854079419b97e61144600410797ee068c602825511162e24341819b080e2fcc5fb82c5020e1a2c30a8c00833701541fd8c01050e0612073c0e717fa0e2460040ed88261b12073c80f101a1c2c047889904fd034618e8bf717e612ac01d85c5103a0344279408f81da023c5f98a6d17ea2f2c60284c901960d7c0898c00811f2fdc07680e70efe2fd402a8bcb17e6301426480cb094e178c0cd825f0b9630040478c07100a181435982c50349023e5e5828917fa138c5fa80cb09921dfc25385e3180229b458185f104be172c1598ba917ee222c3cd83ef07e220141728bf50992032c2d8860f070e1fa408f828b062e023c1398169063e14a20cdcbcb17e60a245fe8bf717ea032c264877f094e178c5d481a9096e066c603833a83372f2c5f9828917fa2ea4536888b0ebe138c5fa80cb09920acc1f782e5023e066c14540ed9796015460280ed0ffa06846038055180a2fcc0768bf501960b943fe8bcb09921974050802505c60ce45fa42e397fe2c7c1b98b05044e188c143835c83432c64530859281db039c0768bf717ea3014264805511162f2c5f9828903420b945fa41a18fd2029c1b981a100aa212400941a196062d6c1e48055002501365fb831d009a171413981f30c4a03540b382e281db2fdc07680e7100e01546028bf511162f2c0d4877f09921f2c6038b8714c21ebc361860f05ca0632076cc0517ea038c073877f09921f2c4038bf7035201540d080ed05ca2fd2076c11f031a200430982130c1e10e43dd833f064a0d84332865309f203b43c886450dd906865e5888b00aa039c6028bf70352201c5fa877f09921f2c5c38a610f5e1b0c30782e50319039e0738a6d17ea01545e58c0509922fcc1768bfd0bd1066e2e785f10b960df2073c1a10ffa2fd402a888b17962fcc07382b1180a1324172811f06da301c0cd8bf517e60b9444582b106da301c0128b890d06095420283471801066e1f184a703360c5c24c837706722ffc58f867d044e188c351436d9796298440f41a197ea01545fb80e7180a1324071865d0556068460381610c4d0a4607885cb0862089c351419b864a1b0c0cd842c8237046c08e820c827704ec0a4820c851b005c00c80ea81cf2fcc6028bf50196039a119c5f11081041e25f8c0081ab2fdc3078bf3019612ac01d85c50b2a03c42e781068097012c0de804b17e603540d18bf68363148c28f842a809730145f9804b17ee035460083e30a6503566058483034230041bb877f0921012e0258bf3180a300406a8055181606845e58a61075219ac3bf8491051a0ddc1f48bff0da617c41d940d583421dfc299404b97e62ff4602836d18022fdc60583c309062fdc3d8891518162e1c44581a104662f2c53083e316321ff431780d701a611c428384a7073e121432f85a7052206c406a804b000a1a3c286436d980230145f98bfd068e17bc2628c0b170e01545e58a610e920ea41f184710d7218541da83b707d2031c307820b02f60db21f5ce931d3a2ff426382231cfa216a1d4cc0b11160ea21b5cc0b17520cea178cf4b0a060bc41f54283807603c4193828284872394121431b97e60dac30b831b03e50ae639282b887e32ffc01d84b3064e074c63c87f4820f041c0fd43c9908612e206acbf7122a1ec406a83c887972fcc253876d068e117c20e858c8793301c5fb87fd16321ec43a785808773182c600437387863002144c28917e902a6262837301510ece36c840285a70b4c7d440579c96015a1d4cbcb06650d5e0e28658806f2ffc1b283c9006d048e09184c707a1048e42e835681bb2fd4266867501ba048a1d3c86907d5048e031812287231ff458f8bcb160d02ee60084cd055e1a5c342868d09b217c405d8334871b12fc1fb43579d2a3a741ab82da8397072c39c43138aa60c4a0e2cf550389056e7b18f570ce205e47b583eb1f821724301815a871319ac310436d894e1b5a1a1c1d506d9004e5fa84c9070e0d0c0098272838b18440e2436988f207ca1abce7d10b50d0e600828708d10cee6058a5b06d10ce6600834709a613c2197c6230fd616a458143198d6e16d422543138a8e1ba41c8415b89ae1d640ad403f8de600fa164cfb51f790a4e1f88c0484fb0d241f1845a84db2fd417286f4849f3d5c178424b8c3a302a112c22d0a25087e0f98313067108363d18bff07963002075c0eb180105e60bc840882ef15cc0bb4037895600da0bbc1770ac107b60b28c0483bb0d1c33584d30f890736720866e838b0e440bccf631ed505be1258c7d076d053600781f2809f2fd40278292802b043c3ee4013980200540098675068501165fa81330089045654e882482270ddc1b28114816b1254432838d0f32122a038c60f00e207ea055c5f1080501be2db8bf8806f00dc1c440698d2e00ae0158bfa80cb0b9c19a405790ca1b44129402b8dc2053402b8883163e1a743d58bf9005629b43ff87a5133a1e341228c010ff20c24342868d00ca129c5f9406587c61314536809b09360194034866d0e16) (ReplayFast.packedGroup 6 0x1b6603815f0ca901365e5803917ea134c4458a6d17521e74602811300970d0c03482b103da2ffa01cc7fd122a2f2c34d840b17e630140898033898a0d7a00ac4ef087d004e5fe8bcb00260054603836a802b2ff45e5801309c62fcc60284a717ee3004262888b14da2ea43ce879b07e21a3c1f787e10c32102c0d182c5015a1a440b48413161a17c400a86dd0546120200acbfd0bd1004e5f98bf71802222c5e585ef068e3014262840b03460b140098c07170e29841f187af0c2a1b04253801517fe02b4353803900920d2424082a30c8d00565fb803b05fa1fdc0ba856080272f2c6008bf3180a102c0098bf7058a068c26283470bde2ff400a888b045200cc1f184a707e21a3c05684390096188c53d8a790baa10141ae80d104e20922025cc01180a131400a8bcb17e6102c009803307c62fdc25380ad058a068c11485ef1116012c40383bb0546120436382e10795012e34782910d8e0b84188403397e62fdc16281a30816193c1a385ef17fa222c5c4804d018200cc3118a7b14c229e42ea824d0c021a8c0258249133e052c0d080d1007a199431680bd00d900ce4458bf70c9e2e24060804d058a068c114840b098a0d1c2f78bcb08ca1ebc35c8615089e1e2c21c818302ea10142e9869109aa018c06389e3077e0edc124837703d607e4218862d057e00cc01e80ab0d5502f610c8215017902ae3b0814a802713145fb8bf50bd6114c029875b06720b941f180a106ee2ffc00980ab0d4e301a068c6a317ee0b140d1822917fa24b421c80f306ba19b413880d10c6a07da068c6a317ee0b140d1822917fa10e4348835d000a060c24f40c187fa0a3c341817b0f1502ae5fb864f058a17bc012862506ba1a8c0bd86910cea06740f9408f8526135203ac8610c4901be74e82ef0572217202ac3fd0e2901364f288988097301c5f98bf7058a068c414892d11162ffc02584ab0076150c17b81e501a220742e2881b028e030400283230dfe05ac1c283fb00c20f8434a80c711c6240c2c78789075a0b02025cbf301962fdc5c4888b17fe12ac02581310501012e5fb8bff0b8a2fcc01d84ab09920354026832307f602841c280c70b1d00e61a384c50bde0edc25383e3096a1db4128834900ea082c01a810d01060a1a00acbcb002a2fcc602803901ae29b46008113098a0d7a00acbf70346301460084c517e601bc0258bcb007229b45ff87e100aa023c00a840b06bd023e602808f180213145f980d706bd00565fb8a6d179602ac1bb84c5094e0f8c5fb868f01ce0204059868b0bbe0b3416785f50bba0e9400a40ab980e19ac0cc86d90155039e5fb8173042603c4119820a816702040fd408f80722ff45e5808f00de012c5fb8bcb007229b45ff87e117fa2ea45f98c0511160b141f184a70f360ddc5ff805501cd023e603836a80df00e40258bff1796222c536846500de1364552406f979629b4406880f0d9d012e6028bf301ae07b46004039980a023c02a888b179600e448a87fd00960154602806e80972ffc58f8373160a089c1c886230baa1a6c424891117fa099c0bf866b04ba19ec38b82a7022d00e66028055179600e46038a6101662fdc5f982c5009502ce2c98b1700de2ffa025cc0517ee201c0d48bcb0072301c530888b170e1ebc02580550166301402a806e81672ffc3cf84b507c630041dc84c5068e185424783110f920eda037cc010bde18fa01cc0390712300201ccc0500de2fdc4458bcb020e2ff426382651c5e02d406684551d262fcc602806f094e0f8c1ef8fa1072617e42cf8bf704360154445904f1f6a06a44038e430916217474e812304ea05041b980ed17ee203c0d4806f180a2fcc02a80390166188c12682c50402207418d40ed9e9618241de85c101da03bc530901f1cfa3f7442d907109ae088c1ab82e88283099471780b5019a11542fc859f100e390c2458bf704363a4c42e8e9d024609d40d48bf300de301425383e30d1e0f7c7d08bcb209e3ed45ff8f4d07e217141f586091eaa07147b08283077a3dac7e08f790b8221a4301869f20e23f740c7410783462fdc5f982c5094e0f8c3478055045210e4083862306e60a443c1808318020a1c2f7835c820f129c1f1868f045210e45fb85930b9603c434586c70f060cfc17080830ba61014017851d08e903be3478bcb01ce3d2c1ef8fa107262fdc10d8bcb209e3ed417090711cfa3f7442d8223038a3f047ea875906060ba43a2901f0f3e147c25a80f281db2fdc1628bf281cf2fdc114868f07de1b1c307816901da12d2059c4a707c61a3c5fb888b17960b841628bf70b8a03c4345881b0a3a101a01ccbf317ee17140788327063a129c1f1842907de1b1c21580d1007203bc0b380b280df01bc1c48c0080df2fdc0d1810720e21dfc0738c0517962fcc5fe80d7098e36a41328e2f016a033422a8e93011e2fdc1628fdd072617e42cf821b209e3ed4114819b17fe3d2c1b9880508320a4480f846f00de1da43b885d51ba236e426c81b305de212474e8e430246082430482231eaa18440bc85c109ae0ba43a287591faa3f041788e7d091101be602888b011e2f2c5fb8bf301ce2ff406b81070efe066c5ff8373100a407c1488da904ca17e471780b5019a167c22a8f4b083241c44f2892d098e3a4c7ee821b209e06943118b5b049a1c0437d8e4318023d8c24585ef10ba)) (q (ReplayFast.packedGroup 6 0x1045fb8c0b180202d4270807d00d203a408a40518bde1a8c1a384c5094e04fc01383b9087207ec3c18051002a0c94041821e816b129c09f8c0b02b229b460085ef0d4603ac1a3839314c2407c8188ce502823d2c0098ebf1c5a09847498bfd098e030417c858b209e2ffc1f184c5015a0f7c7d080d700822fdc7ee864706be1a343428f6307e60ef405e870902123ed42e084d70bae02e4004809b0926411c3f187590ad6151c3e9887708aa02d406640bd894e04fc07585ef0726004c2c5904f07be3e841308ebf023236e412980cd017a11542a788771eaa07140684109869e0422068cf6b0b8e21a426b80d082b305047a580131d7e38b41308e9317fa131c06082f91816220c600858b209e129c5ff83e3098a02b409f83df1f422fdc58f80d700823f74323835f0d3a1a3434280690296112c81885f107261a8c0758f6307e60ef408c8db904a6033405e84550a9e21dc7aa81c51ed6171c434815882330b94029811882b33ea425287590606175c05c80090136124c82387e31126407c38e8333059104661f184a7023211ac1ce80830ce9052e34b869d0f1903462eb8fa9017212940684147867e1cfa0a0cc01028101566058b8908a2061c34e80548283035c0f6413f87c61a3a084c109108a211c3bd85ea826f302c4418bab0e6e1e74041871e82632c7c3e7844a821321141ee40e9847e0382020c1b7037601045ff8c0501ae0a3c2288c0080ff0ca41938c070f622e1c211405997ea0c5c37a4041980a035c0208377180213141af4041980a035c0de81bb036e06fc605813117ee2c7c0df81bd18160e6c2f881b70376301414780d71802131422881090d1a1a14034869d054a0a5427086a30d920d1c5fe8a7b110601645c48041040201fc12686f1068a0f1c1db804903e21aba020c347180a13140db81bb051e1c5c33a80410772126419480e905321d443414059868e1a8c26281b703760a3c06b84a706021c5c2c880830dee1e0c2208049080a04f41db80590ea9042660280d7036e06ec60081088263301c402869d02123002068c0090eb20342094c09b001104260848c04824f11542aa80cc8233087409f8348822f0b441628158822b19d424e4113a09e124a083c73901ef17945a240f5980e298c2cd40ef97ea03242618137024d03a60f881f50abd02ae0558bf680e307ec024807081cf17bc25a40d5897a18e42b987ee81a31f8c82384930135032e3a285da818317e42d1400b8016168a05dc00b0b3d02e683884b0815f41c4183409ba0e20b62040c66d022901ae20180d08097026c605404584862ff200fc01f0101004600884ba808703dc07a40379632010a007c5bd04490036006800e804b0c4c600401b816a0bba009cc0501ce301c0098c0b11162f2c0228449004a005c00c801b180200dc0358bf7058a1a42012cc051816004c0228735094e2f2c445844914da039c60381df004a300402583f103c20b7436e86970fc2083c35a406b980a01a40f086dc809730046028c0b002601145e5888b089229b45fb81e10dba1a5c089804a808b00940738c0707123002012cc0b1796222c0098bfd1756009449687430a7601143bc8a6d0892046417588af13d6092406a4045802630145fe802518162eac4458743125a14ec0358c0b17562f2c44582930f3a011427f85d5101e22bc103406b91d20a740c186bb094e2f2c0738c0718020c040f0864705460abc155806b17ee02bc00981e117fa039c6038c0518020c046058bab1116009414e84a717962fdc48a87fd163e187c34d87630f3a0dbc323820303161a5c1578297007a044c3ab830e815f24543fe861f17fe1a6c3b1832703be0dbc2158203029901ae18085ef094e302c327819f015e05840f9808309ba1bdc03581fb064a02e419886230e6d01166058bab1796222c149879d09fe1754459822e804b30140098bfd0d76129c6058bab1796222c0738c0717ea032c0128a6d0892046428b879d13d6092460084cd00a6030436e87d901d22ffc034853f17ee0b9405d402581ce301c6028bf500262ff435d84a718160f8c347838b0992149c0128c0100a6041c5fa80530992032c5e580e7180e004c08982e50cba188c02280ee820f2fdc155831502c219d2077c44d01db17bc1c640ab864a02aa074cbf5019604c4043812900d61bda073c013075103563b0825681a3082c19a818304ce14e2060c36501d102a6041810c802707540098c050d2e02a460040bd9cfa3a1a059c3cd03f5004e0098c0a80e30f4c03840ab8a421464390404d858a1cba009c04d17ee2f2c6028c01002624543fe80ab01662fca025c3e3098a012a059cbcb14da044c26280d706bd02ae2628bf7071213842f7834702fe19ac60386230ac22e1c30287b11632009c2c3851081130274231832c80db029c36a404d9802004c4458bcb17e601340368a6d180a022460381a307e213642f887e10bbe02ac16e859c8157129c1f1830b016619b4232868e81132f2c0268c0117e630142628605094e0f8c24d406d9802004c1c48c0709c2188c5e58bf3180a222c02684c50c0a129c5c3808f093501366028c010352201c009817f0cd61db416e8088807305945ff4025850a3012009cbfd1802004c026801318022ff45e5803917ea01b46008bf505ca134c02985ef17e61fa40508c0507c6035c01280150a59) (q (ReplayFast.packedGroup 6 0x146c0bd877f06d101366058c0714c2002416281a3003205d42b08081013e1fdc02686b080cb30043348c0501ae129c1f18646808b021437f404198162eac1bd86cc8073147435a40379816034c326403191062ea4232400980122fdc6058c01001b30141f18c0501ae129c323806900710026018862317ee302c00980411802002460387b1170e2c6428881c10ab20ca4006803701a620e407a86cd0c9a0d3443384d50cda07445fe82ad03ee091416e817f046e01141bb8155180a06440e784ab0ca21c1458585831076075c56b80f7039501160098009180e01040068c0b17ee034c3268bfd05ba2e1c018862309aa2c643d880f50d9201da006c0091816301c5c38bf70f62156419480310c462c642888c010bde0104032817f00f62ffc259804506ee1c1403f807b0012302c6038b8717ee1ec42ac8b190062188c0e08045034e1dcc4b8850f07da0ddc0098c0117fe003403285110082091444887a5055a054c0a7815102aa14146028197039e035c1848651036e2c2c260883b03960eb426681ef03ce0b040c08ad702ba17ca03fc737049613dc393877f01120d1c0404045980201ec5ff800d00ca05fc16e80090062188c5fb8c071632302c5c387b10a2217bc02086c9008a2fdc0048c07163200c4311804100261b240bf82dd18162e1c3d88511180217bc39b82451106224403b82bb01fa27a42d284450d9a0b2c1d786eb046e020419e8508808b0d1c335807d0ac213f422586eb0b0602740448045011d01ee600807b06ee301406b803280f700246058c07170e2fdc3d8855912ba01940bf801305ba00c43118b190a2230042f780410d9201dc39b824b09ee1c9c3bf83470112020402486eb0422044402f85a7074101de311824511220aec2d285ae80cb00246058c07170e0104018862317fa1c5403b8bff18021dfc0328c0480ef300403b8377180a035c019407797fa30145fb8009180e2c64018862300821b246008c0b170e220c39b834708fe19b43d885590e2a06b43bf85110bde035c2c586c1094e185426286db0896125c1af82010d1a1a1433a821d00f6082c024808080cb035c2284009980200241c48bfc8013302c0048b89006213bc276843709d23004020862317ee220c38a84650efe27944f1866d08a21e2c5ff81830db60d2c3e74009980a00241bb803109de13b421b80331801002660083891ec6129c01884ef09da10dc2748c010082188c7168bf718162ff44418009006213b42778c010082188c5fb807717fe04dc0a64009868e13141f1807f00ca2ffc7a581b1163e407c22586c9094e04fc1f180830dee117c1108e4308ba11842628fb51f4217bc7ee83bb06be00243428f7707b20e541cc82e7040901fe1f184a7027e300426283470062324427684ef0bde01043118bf718160d940a6832100fe0f04215817505c21e2a03bcc0b1106188c1998bab180e1b3427489eb13d21b6a032c4ef0bde189433a875c808319a460280d71802129c1f186468063004c5fb80410062301c6058a6116322e1c3d885110382156403280af17fa0b7460280d7016a300403b824511220c242f08651017e2a4436681ad01361e9205fc14b06b6069c1564077980a035c60581930efe06b4228807700d22ffa05ac0410062301c03280af17fa004c60280d70cd2038407482411802301408a40af98162e1c1c18ba90e92301433480d70dba3002032cc0500ca2ff42708c0081370ab42d7814f0a0901960188c0718162fdc05784a701ae1dfc04d8a6116322e1c3d885110082220c23f87370cda30041a385ef0dba162c0c286c108a213142b486a50d1a1a140bd846108ba08745ff85e30af60f6c3538064815f026c0188c0b180e2e1c5fb87b10ab20ca45308b190a2201046028c0b14c2092c12286cd0cda004c5c3871517fa0b740bf823704f60aec4478891061219443468685058630042f78687017e1c0c2c1854507d204c42508704813719a460283e30d1101de58c82b700ee1af40b682ac80ef045c15b403180623012004c39320620f7c1308bfd098e3a4c06080131d7e0be42dd83bd0b82135c2eb8555019a115443b87d30a8e15ac3ac87e3208e02bc004809b060a14c4811871d1f7a3ea44348f6b1eaa153c73e8e8680b32fd4064831704d901161228883058d00c60208bf71816004c06b814117fe02d4600803100d217840228bfd01d203841f382410cea12441b38059051d00c608486850d1a02d460084e117fa1aec60588830bde1a8c1a384c51712035c1af8377091a00c416a807718162fdc0a08bff163e02d460084e117fa220c08480d7098a0d7c1bb80eb14f6046203bc683030a101c2b487b303f207ec32583d3076d01660808756808b302c5ff806914da2e2458f8383175203fc1fe870b08ca223437880d1178a2f041a280730a8100c608486970d0a1a3405a8c0109c22ff435d8c0b110617bc3518347098a2e245fb814117fe2c7c06b804101d629ec08c868307fe0614203856902b22e940c1817b00b20f6c2ba813d0e120f1403b8287076e2cc4022803107f610d4090847d06f105662f78347098a06142b4817b07b60a1c1db818d07f6094208ccbf718161c2c05e40eb8d3a1a5c3eb80eb1609042606b8c01098a0eea075c7ff0ff21c2a068cbff163e186a05ecbff163e27e44fe82b4816b05045ff801301ae) (ReplayFast.packedGroup 6 0x109409e85248133131c0028e41044636a404c40c9980a302c5c480d70c7a198a032cc0100ca2ffa00dc4c7000a39046dd8057039a38b42a48bf917ee137c03f83d11b52006a063c4cb01870b5c3cb4097881a2b840ab406d97fa220c49a80970c66098c336806c818319dc60a85d90ada0d7205fcc01180a131406b83ba806f2ff41a3803717e902ee2f38bcb0cf9025e5d588830e86025a05cc6070b0a07da043d0310726021a024c547009102d63e98693004a012204ccbf51b7604e4104408181321452024c08110aa012204dc74d07ed0126024809a815f30045fe811b027603e4106864901a902ae5fb82c50e9a05a431186250632133a02acdbb039a39045fc80cf00aa1b2c4274063824a018c08f4097829204bc08e8935012d02a65fe89350d3100fe01f8bf6814b07347208bf917ee38b426f8549109d023e2a3808e80df36e4129806f17e9027e3ef8088813b17ec05d405780ae17ea04dc4d70eb2021a03bc0771815022612782d2810f1f8c0658087011204a2040c3df0101025e32481fd0f7a237a047c0610eb1015e0e6862b00ad02268238112810f413c05c408588121702040c4090b8d01fe42e81b880370bec5fa8dbb0272006a03dc23f10d9010e231804280e319a43af400998162e244418008806f0b7c01b807080ef2794433407189922ff405282df087618a2035cc070b8a1042034cc0b14c2034c1254065980a1df462581ec806f00dc5fa405b8e9600b2025cc0b14da012a014c05b0051018e053876680c33ed41ef856a80b3099c16b810f0959015600d8e9c8097302c26d88031012012a029c3a30019005e5fa84cd068e19ac00b80a502ee09f2028c3510261013e5fe873b11ca1cc2026cfb507be0aa2024c3df094900a6014862c806f037c027401d840216ca00bcbf505be038c12c401387a20b6c33f841710b500360a381fa8013302c5d5800c800b3014009800505ba002416281a30e263004327823f098a090433a80d70981005609684da801b2774275400598162ff46008005175200540068c04802b301c5c38749070619a460280d70db90036605800514da2ff400a80311802162c4418ba90f3a13dc21e83ef0012129c30c868f0d9a035c26285e307e20b140d1800d0dba0d7c348816901e2104c2c4837d0be2067c2408aa711d21caa00acc010cd2301406b84c5077500166008c0b17fa220c00482c5034617bc00b8b890d760d1c00e800518022ff400b86bb002a1e2c0ba817b068e17bc0098009058a301432784c5051e1ecc22780370c4618040768407080a00d42b68071009212bc1738195090e009a024cc0501ae191c24c86850d1a19d409e80610ea900de6008bfd002e1aec00a878b02f60024602864f051e004c06b845117fe0d1c262844f0f6611640618175003a302c5c482c503461c544f289e3006e1894031825b0e261a140f481f900a21a442368467009a0b9a01bc01718162e245fe801d0e2a005435d8c01180a13141a3878b02f60024327828f0f66035c2288175030617bc44182c5034603b4079834b009100166038a610c9a00dc3a487af0efe27946028b9d174a185406b805517fe18dc23d8967162e16140f187cf0b0602040ba81fb000a014c07d853280a72ffc20a8b0d0392041c56b4051963e0ab42c9401597fa005c6058b89180217bc4418009058a19943418c0501ae014400a86dd094e1a14239405180a230045fe80170d76302c5c488830d06007460287af14f61c2c0ff830108c607cc04b876e80a3004c0048c0117fa005c35d86530cca007460588830cda30142f78b890f5e188c35180510d061dfc06b8451098a29ec3858347058a068c36e80bd06be1a1411486910692039439f876f0aca0f341cc80a70dde1e4449a806a809327945ff87cf0e1608a40248b1f0de205bc1e3834480a3035c5fa80ef00b20b9435f80530d0a1e5c3c8804d8b7a08f200ec6691802301406b84c50775005e6008c0b17fa220c0048065009a007400b8c07170e2984199824b0f5e023c0344017809a007404380170f063012026cc0100ca302c5fe8883001201446038b8714c20ccc12587af011e0134034c3470bde068c60280d7094e13142c5876d0dba07b42f1846108ba0d243428bff0d5a01240e3816f07ae0b9a026cc0b17fa220c0288c0714c201945c3808f0f5e1d24125833318020d1c2f78009058a068c00c821302ea1a9402680810ac200ec35985110af215fc5ff86670b2e17bc0d18c0501ae129c262876d0dba02b422e868502220b9c2404051980a30040048c0b17fa0b1406b805107c61314180864f094e0d1c2f7866d0d721e2c22f817b02ea07cc0fd8083006a012403d810c80a3035c60084c507761a141af800907e2129c1f180ad0186193c03285ef18162ff444181a30e9201dc31186250f360144041842b07de01241cc86f701561ad4007846108ba2c7c0cf82e708961422028cc010bde0d1c0b78bfd00ca1d2400483f1094e13141f180ad0186193c06b8c0b11060b140d1879b07de183c03480510d6a189401a805d015101ee02e816e80ef17bc351805080d305a40738413089501461a3805100d20e64024873e80d3301c180864f094e17bc16281a302de01a410b803507a60f5c02e8755010607cc0bd81670aca0844268856f0b860b9a034cc07087207ec3768565018e)))) (q (q (ReplayFast.packedGroup 6 0x24d400581ed009e02bc7a584171ec615542fd8455083216ec2458e7d109e004a00ecbfd17ea220c2d6801d17ea2ff40998047023e0f1409580c5053e0a6c05381f30c1a0d4a00ec01d0ca6110c2268557073a0bd4041829f0536139c0f9401d98162ff45d585d90be2301c1a384390d0e0f9400e86430a3604d4512835f06a60eac1e2401d8dda0c340b885cb003a07ca009c85b0026088c024c7d30091014e180834701ae19ac03e817d0ac61c443a58051881e00b4029400f80ca301405f8c0b000a2fe43348697094e300426283e3015a1a9c603801b17ee0b14346868501ae01545fa80170b5a2ff444180510c4613bc312831903be020c21580db01420d7c0da86f70a420a6c15280dd0732118438c82f5001e024a028cc05017e302c6008065000a2fe43348697094e13141f180ad0d4e301c02a801717fa2eac00d8bf717ea16b43478301058a0d1c346868501ae18040288443089a0e74041874b03e6016c2de813505ea04ac14d82d7008e058c2e880b30019016e6038bf703e6059c38c87b480ab019460280bf181600145fc86690d2e129c60084c507c602b43538c0700362fdc1a380d700aa188c64884ef063200fc5fe8bab06be0f7433a81830106158422186f680ab30141f184a700ca02fc605800517f219a434b8c01098a02b43538c070d1e006c5fb82c50d1a1a1406b802517fa2eac1ee818306ba04f40858438807f0c042538bf7058a0d1c06b866b00fa05f40bb87110e96133c0168038804b0c0406b866b00f601f40be809b0cea016a00dcc05017e302c01f8b8900360b1405a80650d2e19a40028bf9163e300426283470d1a1a1406b84a707c600940568bfd0e12112c44180090be2188c53d81ed017a1a0c352876d0ad21ecc1fb8421027a0fe201fc0b5180a02fc6058697000a2fe40328f63163e300426283470d1a1a1433480d71c823e8425383e307be00940568bfd1d261a9c384844b098e002c80f85f10c46180401f8fb500c62fd46dd813900ae11547ee81ed06be3d2c20c80690b7616fc26b80870eb215ac2a380550fa501a60398bf480c700fc7da8065163e301405f86970cd200145fc84a7180213141f180ad0896188c60586a7203e390405a802517fa131c749800b11061a3c1ef8fa11ec60d1c06b80bb126a3afc7ee81ed06be3d2c17c80cf0b7616fc26b80870eb215ac2a387d310ee115473e82a0807f019460280bf0d2e19a40028bf9094e300426283e3015a302c353901f1c8202d40128bfd098e3a4c00588830d1e3e841c98f632062035c5d5804f047200fc5fa8dbb0272073402b845503da3d2c20c85bb1cfa190403183d10aa60122031c1cd0c82131c1118da904f101465fa8c05180213141a380bf0d1a1a1406b86a50abe15a41fb8183027a011c031403f980a02fc605800517f219a434b8065180202d40128bfd17562c7c25384c507c602b422586230e1217c4347801b058a1a3434280d707ba060c1ae813d021610e200dc065180a02fc34b8669000a2fe400d80d317fa01443118c05017e302c34b800517f201947168261094639042fd80d308aa00fc6dd854909be3a4c0528123013a09d42d58bf50cd2006c5fe888300d2407c03f8fb5016a3d8c60084c5068e1a3434280d7094e0f8c1ef80ad0e1217c404c86010aa63f740f6835f1e961a4c04284d7010e1d642b58073074d0146605807700a101ce7bb83d907aa0e64061403f817e19a4602800517f2019458f86971802131425383e3007e02b4311844a807f034c5fe800517f224d4032801b180a02fc34b86690fe6302c58f8883048e2e2403f803f180213141a380d7094e0f8c0f6835f015a11dc384844b16622ce453d807306f21a0c05ec0bd0e1501ce039847c81a700145fc8c05017e1a5c60580650cd2300405a8025963e131425383e306fe02b4384844b0be2188c06a401b80fe3ed40028e411c5a0984251809d0bf602d40328c05017e1a5c3348bf918162c7c7b184df180213147d084a707c60f7c34780ad0d4e1c24225901f0be2188c06a8bfd1d26115400d8c05017e302c6008697000a2fe403280b5163e19a425384c507c602b422586230d1e1c242f880d517fa220c7208e2d04c2128c2fd84550d4e407c1ef8fa100fe3ed47b1834701ae179c49a8ebf04d621dc2d585bf1fba07b41af84d71e96021c3e987590ad6033c2a3401b9b76006c0528275013216ac01285bf00c20bcc0438fdd0eb1033e11c85370cda18ea05ac00517f21fcc6028c01098a02fc605866901ae301c302835e80ff00145fc80bf0cd2301434b806500fe302c4ee834d01a6188c35d8bfd019e301c3f98b1f1802131406b837f06be11dc06a407f800a2fe405f8669180a1a5c03280cf180e0e4c80f8e411c5a0984251809d0bf6302c58f8f6309be3004262903101ae3e8425383e30d1e02b4384844b0be2188c06a8bfd1d26220c5d5804f00fe115400d82391b7609d405285ab0132154c024cfdd03da1b9c024407f98162ff444184c71d262c7c2258623019e301c1c9901f013a17ec7b184df068e179c75f848b00fe21dc13a85ab00da24d44278fdd03da1f0405780b481ab13141a3866b00fa17fc285809a81a701dc09840d1853e18b2067cc0b0d4e0ccc4cf899d0f4901561e88da900a90336179804d010d02d67a580b48197301c0818105084e) (ReplayFast.packedGroup 6 0x188c2778319001e00441a3866b02ee0c2a008cbfd1106119400986b88017019460280bf181600145fc86690d2e129c60084c507c602b43538c07000e006c5fb82c501ae002c5fe800900221dac033876e802300145fc8c051802019405f8c0b0cd21a5c25384c507c602b43538c0700162ff449a8883068e01b40038b8900362fdc162868d0d0a035c21c80110ad20d7453d866d0d06060c064863b13f21c2c4048701012e00f40654013883e106c3dc8348801f300460280bf181619a40038b8901ae1aec39b8bfd048a0252005c66b06fe026a003c01b17ee0b146028c01098a0d1c03280bf18161a3434286970cd2035c0028bf9094e0f8c05686a7180e003c003800b17ea16b40148013006a011c0998025053e09da009cc05017e1a143468c0100ca302c0028bf90cd21a5c25384c507c602b43538c07000e002c01d80051c82002c6dd81cd013a015c0078c0117ea077422a8e93180a00dc263801b1c5e15245fb80070be23ed403280bf18162fe43348697094e13141f180ad0d4e301c80f83df1f421c940358411109e3d2c2e583d1013210641cd855b038a201c2df80611d7e0bcc0438e7d0026013201dcbf50bb20f8c253868f01ae07ec00686b5079a0e8c32180c68053153403a401390b6027a005c007001e30046028065017e302c0028bf90cd21a5c25384c507c602b43538c070602006c5fb82c50d1a1a140058035004a06ac0d7830e8017300400385d90be2003c60283e3094e019405f8c0b000a2fe43348697098a02b43538c070d1e006c5fb82c5068e1a3434284390016188c2a68551065e0c6436088850692010c0b480808017019460280bf181600145fc86690d2e129c60084c507c602b43538c070d1e10e400380d7005200147208c051802006c5fb8065017e302c5fc86690d2e129c26283e3015a1a9c603868f000e014c5fe84c71d26002c49a88830be20c041c9901f1f4238bc13082c52062035c392806b082215540278f4b0b9617ec2d9839b08aa0804405880704ea3afc30480130d0e19b431d82391cfa19047b187c1009100a6006839706bd00965fb84c5005218b411a823100be1db411d8653099500765fb8035094e0b1406b831909b2202c0148719004204340b380830e8d004e5fb808d02e222243164011980e302c18c801108220d2435c40119816220c603831908220d52003c0051c823014600801b00ca02fc6058bf90cd21a5c25384c507c602b43538c07000e2fdc3118319007e2ff42638e93001638bc13080110e5a0a3409380408023301405f8c0b1802006c032800517f219a434b84a7098a0f8c05686a7180e001c5fb8623063200fc5fe8883001e004c6028c010036019405f8c0b000a2fe43348697094e13141f180ad0d4e301c0038bf70c460c6401f8bfd1c82131c749800b08963244007868f203e0f7c7d08e2f04c20b141a3872502d2155402784cf0afa17ec04184550dee09d400880a1088236e42a487251c8238bc1308555109e2fdc0b48fb5058a19a42b0808b011a0abc0ec8e7d1d7e00ec42d87c10b563d2c3ef81c50b7e022403080cc80271ad41a482e10ed900460b482c50d1a1a1406b84dd054a104c115822d110d001e0078c0507c6129c03280bf181600145fc86690d2e300426280ad0d4e301c347830100362fdc16283470d1a1a1406b802517fa220c02a80051c823014600801b17ee019405f8c0b17f219a434b84a7098a0f8c05686a7180e1a3c0128bfd098e3a4c0058883068e003c80f83df1f4238bc1308935000e19b431d8239082e15542fd84550022013c13a801c80233014600801b17ee019405f8c0b000a2fe43348697094e13141f180ad0d4e301c34780251c8238bc1308bfd126a220c003866d0c76105c2aa85fb08aa08e41a3806d098e3a4c0058601001e0c041c9901f1f4240c4346868501ae10e41ae8183015214e4053876f08be0d242fe806b08223d2c2de8319083209340ff8f6303e636a42dd8011091639f409a806f002501565fa85ad00aa011c099811f018a0a7c14d81f300b6139c2de818300b101565fa85ad180e0f8c253868f004a2ff41a3860106020b1426280d708720d740c180510e0e0d2404184ad0e9607cc133892b00f20af2028c18317ea301c1a3841102e216f409a80590e1d013e13085550bf611545fe84c71d260f44439884e8083003c60283e3094e019405f8c0b000a2fe433486971802131405686a7180e1a3c80f83df1f42006c5fb82c5068e035c18c802706ca3d2c20c801d10ee3afc15780d8803b00647da86691ec6009c1f983650b7e3f747a584d70fa6023c0434007980a300400d8bf700ca02fc605800517f219a434b84a7098a0f8c05686a7180e1a3c0128bfd001e0b141a3868d0d0a1a942b486c106f20fdc2b6813d021e08d4474803501a2001a007cc0507c6129c03280bf181600145fc86690d2e300426280ad0d4e301c347830100362fdc346868501ae003c2ec801d001e17c460283e3094e019405f8c0b000a2fe433486971802131405686a7180e1a3c180801b17ee035c311854d07620cbc404880300822ff403e817d01561c44028401d80a600740078c0507c6129c03280bf181600145fc86690d2e300426280ad0d4e301c3478393203e3e8400d8e2f04c22fdc1a3903101ae39040298bfd1d2601b426388831756)) (q (ReplayFast.packedGroup 5 0x1e740028bf9166a035c5ff83270856002c0a588590bc5000660283e3000a2fe46028003017e302c34b8669000e136c401880914da2cd4000807700121c2c00a832b05fe2aa2000cc05017e1a5c334800517f2000c0038c01098a0034605802b17ee0b1426d880b000229b459a84a7015a0c640088019003a00d438c802106e20d0418f862d0a3a159c1ac4011800a2fe460280bf0cd21a5c605800314da001c01584db1016003460084c5094e02b45fb82c5063201f40008011005e1892008c4a7012200e40ed400d980a02fc34b8669000a2fe40018b3501ae301c1c7837700663002003c007180a2ffc06b845118010006602800107c5001e60283e28003301405f8c0b000629b40028bf9166a1a5c33480d7001a00ac025852f09b62fdc405880910060b1460084c50022001c03b80090e1621fc3e782450656000417f83190e2619b4137844f014609a4273867503e600bc0168091061500462628c0b0d2e00ac5fb82c50cd2136c4058a6d166a129c00f80ad071e0df460385cb03861a3c007801d03f5003e603816906c602c4209400d980a2ffc25580d70dbe3002005cbff17ee01140e9400998161a5c334807710f2278c3eb40079816301c58b86a714c2259c4cf899d00ee02e2001c00700362fdc1628c05180213141a38065017e302c34686850d2e19a406b800517f2129c1f180ad0d4e301c180800b006a003c2f8801d0c4600345fe80030012106c212876d021a155c0a181450181003e00d8bf7001600d46008c0500ca02fc605800517f219a434b84a7098a0f8c05686a7180e0b141a380d7001e13bc013867501060434011805d076d003e00d8bf7001600d40328c05017e302c0028bf90cd21a5c2538c01098a0f8c05686a7000e0b14346868501ae032a005c00b00ca301405f8c0b000a2fe43348697094e300426283e3015a1a9c603800700362fdc008862309de153418c800f00261b02008c00b0be2019460280bf181600145fc86690d2e129c60084c507c602b43538c07000e2e2400d8bf7058a035c0068bfd0006220c0048c7108361dbc3b6868313ca16cc2e58067061900361bf80528017019460280bf181600145fc86690d2e129c60084c507c602b43538c07000e2e2400d8bf7068e002c5fa80170b5a2ff44418009001a188c2f68624801b019460280bf181600145fc86690d2e129c60084c507c602b43538c0700162fd4003801717fa00243e5843911060c0400d8bf7068e1a3434280d70c020d740c18051069207ec006835f095a0f3c1cc889a8017019460280bf181600145fc86690d2e129c60084c507c602b43538c07000e006c5fb83470016) (q (ReplayFast.packedGroup 2 0x302c0018b3514da00045fe888300622ea43ce847f00e2129c60380070056012c29784db17ee202c16281b50312300426283470bc6126c1be831906ea0dc400e81fb02d2003c209822b045a043c1ce84570106029c05b852b0701001e05f866900022ff46028c0b000629b45d4847f180e00c4253888300e2) (ReplayFast.packedGroup 0 0x5fd8bf3000a2fe460280d7017e19a434b86850d1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000400400000000000100000000004008000a000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000400400000000000100000000004008000a000000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000400400000000000100000000004008000a000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 85, 87, 103, 114, 156, 206, 218, 235] 0x8000400400000000000100000000004008000a000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j7.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
