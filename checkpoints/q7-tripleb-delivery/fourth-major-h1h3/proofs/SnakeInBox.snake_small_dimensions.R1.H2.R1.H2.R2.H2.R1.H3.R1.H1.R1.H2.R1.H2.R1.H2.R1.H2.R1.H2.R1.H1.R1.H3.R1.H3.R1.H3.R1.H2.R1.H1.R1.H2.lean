import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23a4728a9)) (.fork (leaf 0xe21a433849) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xdf5b736c)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xde1ac33863)) (.fork (leaf 0x15226444809) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x110e1a268)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x87)) (.fork (leaf 0x1e61dc39853) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12e82c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xc2d7e23c)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x129e4c276)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xda1ac3282d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xea5cd252)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb1d5c2b6)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xe214426811) (leaf 0x11b62f26e)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee1dc39837) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x103145) (leaf 0x1318b2)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd1d9c244)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x137e6827e)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 5 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 0 4 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 30 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 38 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3d479873)) (.fork (leaf 0xf61bc35863) (leaf 0x14968b288))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe45c1380)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x17a2ec568ab)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x115623444)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xfa1d439855) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xff5f73ec)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xc9d8c240)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13e8cc)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf1ddc256)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb9d6c236)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12363f272)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0xf61ac1d82b)) (.fork (leaf 0x104a07) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10ae0e41a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd95ab248)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x13d673282)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 2 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 25 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 40 3 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1d21c434865) (leaf 0x145e84506))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12789e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x2bd))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11361f26a)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x73066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xfcdf225c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc658523e)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12de54278)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23dc798d7)) (.fork (leaf 0xe21bc35867) (leaf 0x148860))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xee5d5254)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb5d64234)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11f637270)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x7a0d416825)) (.fork (leaf 0x1021e434839) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x108e0a264)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xd5da4246)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13a66d4d8)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 6 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 17 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe75c7250)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee39c6b8c7)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11862926c)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19222424809)) (.fork (leaf 0xea1942a835) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1025fd3f8)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xcdd94242)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xe619431843) (leaf 0x134e6227c)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x110a1f)) (.fork (leaf 0x1021c434831) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf5de4258)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x11d88a)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x126645274)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xba15426845)) (.fork (leaf 0x14622c41803) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10de14426)) (leaf 0x1a233c658c7))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xdc5b1360)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1428d4)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 23 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 12 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1d21e434867) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xe05b9370)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023e440879)) (.fork (leaf 0x19623445883) (leaf 0x2b5))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x111e1c268)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x5702e)) (.fork (leaf 0x1e61ec39853) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xc4581300)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12be50278)) (leaf 0x1ba36c4e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xda1ac2682d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12a8a4)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11a804)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xe615429813) (leaf 0x1388c0)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1021e43b869) (leaf 0x1518f2))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x106605262)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x123896)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x140850)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 27 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 5 6 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e638c59873)) (.fork (leaf 0xf61ac2582b) (leaf 0x14585a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xe65c5250)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3cc5b8b3)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x11762726c)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x18620c21803)) (.fork (leaf 0x1ea1d439865) (leaf 0x14e86c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x130830)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xcbd9031e)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x133e6027c)) (leaf 0x2023846e8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x108a0f) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf3de0258)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbcd722e2)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x125643274)) (leaf 0x1be3746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xea1cc1a833)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x10ce12422)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xdb5af24a)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13ee76282)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 37 5 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1d21a432849) (leaf 0x1448d8))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe35bf24e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee35c5b897)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x114621440)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x610a212422843084)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x9611421803) (leaf 0xfe5f525e)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xc7d8830e)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x12fe5827a)) (leaf 0x1be36c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xde1ac3384f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x12b8a6)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb7d68236)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12163b272)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x620bc1682b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0x109e0c416)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x124898)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b66f4dc)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 2 2 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 39 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23d4798e5)) (.fork (leaf 0xe21b435865) (leaf 0x14685c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x129822)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc728e3)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xe214426849) (leaf 0x13783e)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xf21dc39837) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1035ff3fc)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x122814)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x136e6627e)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023e470881)) (.fork (leaf 0xf61dc39853) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf7de825a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc0d7a2f2)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x13b8c6)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c2884f)) (.fork (leaf 0x18628c41803) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1348b8)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x12681c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x141e7c284)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239464869)) (.fork (leaf 0x1d21c434867) (leaf 0x143856))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xdfdb836e)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xf61cc35863)) (.fork (leaf 0x1922a444809) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x11161b268)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x4f01e)) (.fork (leaf 0x1e61ec39863) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xfadee25c)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xc357f2fc)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13c848)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1b43584d) (leaf 0x14785e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xeb5cf252)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xb2d5e2ba)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11c63126e)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x13e25c0f817)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x105e04262)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd2d9e33a)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xd219422825) (leaf 0x13866927e)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(prev h 5 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 0 6 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 30 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ea3cc59873)) (.fork (leaf 0xf61bc3584b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1288a0)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3cc5a8b3)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1368bc)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x12620c09803)) (.fork (leaf 0xea1cc32855) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xffdf83ee)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xcad8e240)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13365f27c)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xde19c2782f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12c828)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xbbd702de)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a8c4)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x720dc1a833)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10c611266)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x12581a)) (leaf 0x1161ab)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x13de744e6)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 3 3 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 33 1 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 40 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de39c6786f)) (.fork (leaf 0xf21a432829) (leaf 0x146685508))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xe2dbe24e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3544e895)) (.fork (leaf 0x15a2744688b) (leaf 0x63e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x113e2043e)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x79072)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12f82e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc758723e)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x13d8ca)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23dc738d7)) (.fork (leaf 0xe21bc3582f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xeedd63aa)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xb6d66234)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xb215422815) (leaf 0x139842)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xea1941a825)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb212423809) (leaf 0x10960b414)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd65a5348)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13ae6e4da)) (leaf 0x1de39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(finish h)⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(filled h 56 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 6 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe7dc8250)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be36c678cb)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x118e2a26c)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ea1d432835) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xca15424845) (leaf 0x102dfe3fa)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xced96242)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13f84e)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0xf61d439853) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x10813d) (leaf 0x12d8aa)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbfd782ee)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x126e4648a)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xde19c27847)) (.fork (leaf 0x14624c41803) (leaf 0x15687c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x10e615428)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xdcdb2362)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14167b284)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 8 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 33 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 12 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da394668ad)) (.fork (leaf 0x1d21a433829) (leaf 0x145683504))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xe0dba372)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023fc4087f)) (.fork (leaf 0x19623c45883) (leaf 0x2b9))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x13583a)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x6a054)) (.fork (leaf 0x1e61cc31853) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xfbdf03de)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11f80e)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12ce52278)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0xda1942682d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xed5d3254)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb4d62234)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x101153) (leaf 0x11e635270)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1422741081d)) (.fork (leaf 0x1021e43b839) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x109147) (leaf 0x107607262)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd4da2246)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x139e6c280)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 17 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 1 3 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 24 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 10 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 39 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xe6dc6250)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be35c678c7)) (leaf 0x11518f)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x117e2826c)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1322240c809)) (.fork (leaf 0x1ea1d439835) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x101dfc260)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x121892)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13466127c)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021c437851) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf4de2258)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xbdd742e6)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x125e44274)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1722dc1c837)) (.fork (leaf 0x20220438861) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10d613424)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xdbdb035e)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13f6774ec)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(bitC h 6 1 4 (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 29 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 23 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 3 7 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 33 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(prev h 12 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf61bc3686b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe3dc037e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3945a8a5)) (leaf 0x3183304e09011a2284200c)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x114e22442)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x640a813024043084)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc611421803) (leaf 0xfedf63ea)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x120810)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x130e5a27a)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1de1bc35867) (leaf 0x149862))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xf0dda256)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb8d6a236)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12263d272)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0xf61cc3583b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10a60d418)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xd85a9248)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x13be704de)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 70 [69, 72, 66, 78, 102, 6] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 2 4 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfa1b435865) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xe95cb252)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb0d5a2b2)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xc214426811) (leaf 0x11a62d26e)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x7a0d40e815)) (.fork (leaf 0xfe1dc39837) (leaf 0x150870))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x103e003fe)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd0d9a244)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13766727e)) (leaf 0x3c43c8750e61c630851062))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x85)) (.fork (leaf 0x1e61ec3b873) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf8dea25a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x11e80c)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x128e4a276)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x20238440861)) (.fork (leaf 0x15224444809) (leaf 0x15787e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x110619268)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xdedb624c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x14267d284)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 0 2 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 30 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 38 5 (by decide))⟩,(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23a472869)) (.fork (leaf 0xe21a433829) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xdfdb824c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xee1cc33863)) (.fork (leaf 0x19226444809) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x110e1a432)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x4e01c)) (.fork (leaf 0xf61cc31853) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12e8ac)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xc357f23c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12a64d276)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1da1b435865) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xeadce252)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb255d2b8)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11be3026e)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xea1541a815)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x105603262)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xd259d338)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x137e684ce)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 27 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 5 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 30 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3cc71873)) (.fork (leaf 0xde1ac3182b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x128820)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1722dc5a8b3)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x13683c)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x11620c05803)) (.fork (leaf 0xfa1d439835) (leaf 0x168eca592))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xffdf825e)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0xca58d240)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x132e5e27c)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xde1ac2782f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf25dd256)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xba56d236)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13a844)) (leaf 0x3b03e0700d91a83204c058)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1622b41882d)) (.fork (leaf 0x1021f43d83d) (leaf 0x154878))) (.fork (.fork (leaf 0xd216424809) (leaf 0x133836)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd9dac248)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13de74282)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 11 7 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 40 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xf21a432849) (leaf 0x146685286))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe25bd24e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15a2444688b) (leaf 0x2bf))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x113e2026a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x7506a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xfcdf23e2)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc6d8623e)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13d84a)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23dc798b7)) (.fork (leaf 0xe21bc3584f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xee5d53a8)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb6565234)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xba1642a815) (leaf 0x11fe38270)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x15a29416825)) (.fork (leaf 0x1021e42c839) (leaf 0x152874))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10960b264)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd5da4346)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13ae6e280)) (leaf 0x1ee3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 6 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 17 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 1 6 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 10 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe75c738c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ba36c668cb)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x118629450)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea1d432855) (leaf 0x14f86e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x102dfe260)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xce595242)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xe619431823) (leaf 0x134e624c2)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x12d82a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xbf57723a)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x126e46274)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xda19426845)) (.fork (leaf 0x18622c41803) (leaf 0x185703604))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10e615266)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xdcdb224a)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x140e7a284)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 29 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 8 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 33 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 12 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1d21a433849) (leaf 0x145683286))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xe0dba24c)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023f44087d)) (.fork (leaf 0x15623c45883) (leaf 0x2b7))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x111e1c436)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x5d03a)) (.fork (leaf 0x1e61ec39833) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xfbdf025c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc4d82302)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12c651278)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da1b43584d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xecdd2254)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb4561234)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x11de34270)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1021e43b859) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x104147) (leaf 0x106e06262)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd45a1246)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1408d0)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 5 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xe65c5388)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3946a8c5)) (leaf 0x11018f)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11762744c)) (leaf 0x1ea3746a895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x12222408809)) (.fork (leaf 0xea1cc2a835) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1308b0)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x121812)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xd619431843) (leaf 0x133e604be)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1021c437869) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf45e1258)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbd5732e4)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x125643484)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xee1cc1b833)) (.fork (leaf 0x2022043c861) (leaf 0x15587a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x10d613266)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0xdbdb024a)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13f677282)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 33 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(inc h 12 4 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d21a432829) (leaf 0x148689288))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xe35bf37c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da394568a5)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x114e2226a)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2402803004003004)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xa611421803) (leaf 0xfedf625e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xc8589310)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13065927a)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xde1ac3382f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xf05d9256)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb8569236)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x121e3c272)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xda1ac1682b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x153876))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10a60d264)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xd7da8248)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x13be70280)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 11 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23d4798d5)) (.fork (leaf 0xe21b43584d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1298a2)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3cc738e3)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1378be)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xbe13c0f80f)) (.fork (leaf 0xfe1dc39867) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x103e00260)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x122894)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x136e664ca)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x5)) (.fork (leaf 0xf61dc39833) (leaf 0x14b866))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf85e925a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xc157b2f4)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x104159) (leaf 0x128649276)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xea1cc2a853)) (.fork (leaf 0x13224444809) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10fe18268)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x12689c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x141e7c4f6)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 4 7 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239454869)) (.fork (leaf 0xf21a433849) (leaf 0x144e82286))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xe05b924c)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c440871)) (.fork (leaf 0x11e23445883) (leaf 0x2b3))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11161b434)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x5602c)) (.fork (leaf 0xf61cc29833) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x10ca17) (leaf 0xfb5ef25c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xc3d802fe)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13c8c8)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfa1b43582d) (leaf 0x1478de))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12a824)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb355f2bc)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xe615429843) (leaf 0x138840)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x4207c0e81b)) (.fork (leaf 0x10a177) (leaf 0x151872))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x105e04406)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x123816)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1386694d0)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 5 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 38 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf61bc3582b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe5dc4250)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x17e2ec5b8b3)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x116e2626c)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x14620c11803)) (.fork (leaf 0xea1cc32835) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1005f93f0)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xcb58f240)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13365f4bc)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12c8a8)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xbc5712e0)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x124e42274)) (leaf 0x1141d9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10ce12266)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x12589a)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x13e675282)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 22 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 37 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 33 3 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x114a27)) (.fork (leaf 0x1d21e434865) (leaf 0x144858))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xe2dbe37a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x17e2dc4f897)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11462126a)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2102202402803004)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12f8ae)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xc758730c)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12f65727a)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xfe1bc35867) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12b826)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11b806)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1398c2)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0xde19c17827)) (.fork (leaf 0xfa1ec3986b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd212423809) (leaf 0x109e0c264)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x124818)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13b66f280)) (leaf 0x1ee39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe7dc838e)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c728e3)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xc214426849) (leaf 0x118e2a452)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xda1341680d)) (.fork (leaf 0xf21dc39867) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1035ff260)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xcf597242)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13666527e)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e61ec3a873) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc05792f0)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13b846)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xda1ac2684b)) (.fork (leaf 0x18624c41803) (leaf 0x1568fc))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x134838)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xdd5b324a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x14167b4f4)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 15 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 29 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 4 5 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(inc h 12 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3945686d)) (.fork (leaf 0xe21a432849) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12781e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1962ac45883) (leaf 0x2bb))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1358ba)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x72064)) (.fork (leaf 0x1e61cc31833) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xfc5f13e0)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x11f88e)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12d653278)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x10f1f5)) (.fork (leaf 0x1da1b42682d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xeddd4254)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb5563234)) (leaf 0x1aa25449815)) (.fork (.fork (leaf 0xba15429815) (leaf 0x11ee36270)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x14227c1081f)) (.fork (leaf 0x1021e434859) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x10c147) (leaf 0x1328b4)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd55a3246)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13a66d280)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 17 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 74 [73, 106, 10] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 39 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe6dc638a)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de39c678c7)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x117e2844e)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x15222414809)) (.fork (leaf 0xfa1d432855) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1025fd260)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xcd593242)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1346614c0)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021c434851) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf55e3258)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x11d80a)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x125e44486)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x20230440841)) (.fork (leaf 0x12622c41803) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x10de14266)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xdc5b124a)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x142854)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 15 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 29 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 23 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 33 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(inc h 12 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xf61b43582b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xe45c124e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee39c5b8a7)) (leaf 0x10f18d)) (.fork (.fork (leaf 0x19e14427847) (leaf 0x11562326a)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xf21d439835) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xff5f725e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x120890)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13165b27a)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf15db256)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb956b236)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x122e3e272)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0xde1ac1782b)) (.fork (leaf 0x102a03) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10ae0e264)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd8daa248)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1418d2)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xda1ac3284d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe9dcc252)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb155b2b4)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11ae2e26e)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0xba1540e815)) (.fork (leaf 0xee1cc33837) (leaf 0x1508f0))) (.fork (.fork (leaf 0x102145) (leaf 0x131832)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd159b244)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1376674cc)) (leaf 0x1131e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x7)) (.fork (leaf 0xee1cc31853) (leaf 0x160eba296))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xf95eb25a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x11e88c)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12964b276)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xd219c32863)) (.fork (leaf 0x19224444809) (leaf 0x1578fe))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x110619430)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xdf5b724c)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14267d4f8)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 0 3 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 38 5 (by decide))⟩,(bitC h 48 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 20 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 27 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x390a773c3af0f6e223a772c349068e38fa771c3910ee13b8619683331c853b7e6828d149d1f3a3c5b04edd9d1e2d7a76dce8f16b93b667478b5a9daf3a3c5ac4e819d0229c276ace8114dd3b4e7408a6c9da33a045354ecf9d0229a2737ce6f14c53b367378a609d9739bc52f4ec99cde2972763ce6f14b539ce7398a449d8b39cc5214ec39ce62902760ce73147d3afe7398a3c9d7b3a0c51a4e719ce2278275dce7113bd3ae673889dc9d6f39c44ed4e7d9cfa270273bce7713613ad673b89ae9cf339e44d14e6d9cf22682734c9931cd239b44c24eb39cd22602758c8810a513abe43e851c9d5b21fc1644eab90fe0b1a754c87f05893a9e43d82bc9d4b21ec0994ea390fe024a750c2bb0d7e223a74fc76d126a1dc274ec7890f261dc274dc89110ba1b443ed4e9985ce10d274bc7930ed53a562cf85a111413a4e724854d0a813a4607388849d1f2d547268b569d1b06944444e8b80f601c2744c3131a7e0c6a743c8870bf6243c2fc4e63937226ec732c55901162232739ca391c9628ea737ca5714b239ae44481450b9a2242733ca4711a6292273aca7314ea39ee0bb88889d0329947298a669d0b289451189f9119a27ea741c9e71d0639fc7388a1f1d0a27444f089f31d0639c473e8a1f1d0a28845038a0913f227ec4f789df1d02273a742ca11141e271c46289c89d073a0c7428e7113c639fc4ea8e7b138a39dc4db8e751cce39ac7378e731cca398c6898d11128d398e73189549ccb39944b14e739ce625b2737ce6f12f539ae735898a9ccf399c4cd4e759cea26a2742c9e713ed3a0e7388e7f1cfa282c50689f913f6279c4f989e113a63a064e089b9118226ea734ce6912de391c4b84e699cd225ca738c9d71ca2276273fce7d1cf6270a73ece7d1cfe39c47368e69132a265c4c78983130a25fc4b98ded12e139fe73c89a49cfb39dc4d94e7b9cf639e473a89a69cf739dc4da4e79933a393c4cf4e77935639244d64e759cce39c44cc4e679cd6399c4c44e6b9cde39ac4bc4e6f9ce639bc4b54e739ce639d46888d0f128939d673189529ce739944b04e719cce39b44c34e679cd6399c4bb4e6b9cde39ac4b44e6f9cde39c46878d0d128539c673189509cdf39944af4e6d9cce39a44ba4e679cd6399c4b34e6b9cd639b46868d0b128139b6731894e9cd739944ae4e699cce25947348e6b1a12341c49e4e6b9cc6252a734ce6512b1399e7338e691a16342449f4e699cc62532733c95b1ccb21fc4ab4e6390f62522730c009121a002a72fc0091216002a72ec0091212002a72dc009120e002a72cc00911fa002a72bc00911de002a72ac0051162001a729c005115e001a728c005115a001a727c0051156001a726c0011152000a725c001114e000a724c001114a000a723c0011146000a722c88110fa2272721c87f10f6226a720c87d1102226271fc87b10fe225a71ec00b10f2002271dc875001538e6439800a9c6f21b40054e359036002a719c819001538c63d4800a9c5f1b7c0034e2d8dba001a715c6db000d38a636c80069c4f1b5c0034e258d5e000a711c6ad00053886354800a9c3f1a9c0054e1d8bb2001a70dc5d7000d38662ea80069c2f174c0034e158ba2001a709c5cf000d38462d980029c1f16c40014e0d8ae6001a705c571000d38262b780069c0f14fc0014e058a7a001a701c53b000d380629c80069bff14dc0034dfd8a6a001a6fdc533000d37e629880069bef14bc0034df58a1e000a6f9c50d000537c628580029bdf14240014ded8a0e000a6f5c0070a0a00126f4c0070a0600126f3c0070a0200126f2c00709fe00126f1c00709fa00126f0c00709f600126efc00309f200026eec00309ee00026edc00309ea00026ecc00309e600026ebc00309e200026eac00309de00026e9c00909da002a6e8c00909d6002a6e7c4e70011373627180089b97134c0044dc989a200226e3c4cf0011371626680089b87132c0044dc1899200226dfc471001136f623780089b7711b40044db988d600226dbc39d001136d61cd80089b670e640044db1872e00226d7c395001136b617180049b570b840024da985be00126d3c2dd0009369616d80049b470b640024da185ae00126cfc2d50009367616980049b370b440024d99854a00026cbc2a30001365615080009b270a7c0004d91853a00026c7c29b0001363614c80009b170a5c0004d89852600226c3c2910011361614780089b070a340044d81851600226bfc289001135f60ac80049af7055c0024d7982aa00126bbc153000935d60a880049ae7053c0024d71829a00126b7c14b000935b60a480049ad7051c0024d69822e00026b3c1150001359608980009ac704440004d61815200126afc0a70009357605280049ab7028c0024d59814200126abc09f0009355604e80049aa7026c0024d51813200126a7c0970009353603780009a9701b40004d4980d600026a3c0690001351603380009a87018c0024d4180c2001269fc05f000934f602e80049a77016c0024d3980b2001269bc057000934d601580009a6700a40004d31804e0002697c025000134b60028023000d34ae0028021000d34a6002801f000d349e002801d000d3496002801b000d348e0028019000d348600080170005347e00080150005347600080130005346e000801100053466000800f0005345e000800d0005) (ReplayFast.packedGroup 6 0x116c827505787123a7a82ac1ad1111414e734869b1112221423280531d1941460a08888a09f10cc47b842aa09b3bc43b8504b911e0adc25883cea0931d3c3a588a09deb3bd444a5047911e0acc1fd83d2a08b220c06988b3019d410e44782b7094a0f3a820c88b02d2095c1274f198ad63c6281fc46302c610da734ce69207e0a14444503f8d422212734c88b04fe1a944424e8383ce079471f4ebd8ad6162a7b1cf6311293aee0b48f929ce30dc43a9888c9ce7223c1d4843f079d39be1f688909d03391c2884f2b825e3cac4434ead91220fc41f48da10da63ab2733c5c90cba194281dd03b1cce3a047378ec514aa39cc73889e71d7627bc75e8e85140539c675e8e851ce2281c50e8e83146d399e8188a7ea0772a4c548903b1502399c541503b9d8a29447668ed51cf340c453e4ec59d8a39e473b8a1d207639c45044e79946639dc50c8a0f142228c451288cf144539de81d8a0513ce40f675c89eaa0773ae475d89f09d733ae481d903d1cee39e481c8e68a07b398c4df503ba042273281cd039110a2634293898ea07326347ec898ea06f2d1c72b8b48a06b2e1472a8b86a0672e4c3758b94a007311c3cc8c449cfb39f4801888f1952203c6554e7d910e32a42278caaa00732a47da8caa9ea73d4c66a8ffb19a53d4e4478f5319aa400c6694f539ea6225273accf51cbe33da73fccfd1cc233fa738cebb13ea39c48108e7f13a13aee75d8e751cc639f273ad021139d398e4dc8e631106021c4dd503194e640c45398e751116178453a5031910e29d40b68892a05f2ddc3698b78a05b088c107902b810601fc4468781110540a672086e70ed5409e44783a11e39409644481b500923c12811caf7046e2be2810c9c70ada272280fca23144a16bc2d48e44a03b2f0c5eb8bd917922f2c5de88f91769406e591825d1649406628a85809adb22240d28d6d0351405e7228e511c8540561d582af07b1404e6468411191d404639b888ca01f223c3e5892b0f9940361a2833b1c85402e2278e88a01320ac44a50079a9e354c10650059ac2356c1064e999126116474c5003895240067fd888e9fff125c44a4ffd8bee221a73dce7b0bc2222a7fdc843095a22527e6c8850b1e3f347fcc5991c893f7610f8221044a390c19b8fdd113d3fd618d8e89111e0f5c1e78dab1fe93fde41f87ab10693fd66bb8e429fe71a3c13588869fe320fc4474fef9b3a390a7f6c43b088a227a7f5c6d10e8d3fa646182109fcf221c0b18fe5910e049c0d881929fc7088409382129fc3033c06a868b007a221a7efcee91c8600e406a4fdd88760ce418d4fdb839e01c27ecc05511113f5e447844107560f3a7eac3fb07fa390a7e9c0b3016a38fa7e8c3c3078238fa7e7c88d0e6a24ac39b4fcd910a163c704858a9f9722446b78d7d07dd3f2677083149f8f1cc44464fc58f8e223a717c7471c5e1cf27e1c2231c853f0612c826f0ce93efe2d585ad11413ef63f687e90fce1fac72285a50b4e22827ddcc8d0fde323a7dcc75d0ec239127dbc20d117a08427dac44311253ece1f988d707d93b9e773842c9f632fbc3908bf09f5f181c30588a09f5b222c2ee862b0ce93eae372876c9ea7334c66a8f53108e22327d4c88b0d36188c33c4fa78d1619d27d2c75b0eae39127d1c4b106b93e8644886c71c2e1fc43fa88a09f3f2abc5624f9d95ee089c57c4f5b81d62212703ce071eb53e6e39c888c9f33224c1da8f9788b63dfa7cac74712321d127a4c8531e913da63c28f689f2709244454f91882e227a7c7c8891e7a235c7824f8d8fbe24bc3f14f8b88aa227a70cce19110d3e26442827d01d93e1e2e58f369f0b17747c1c5b90b693e061d0888e9eff10ac4494f7d997a396c65f4e2f9c1638ba7bdc6e30ee53de6368885d0e793dde07688849eeb1e5c7854f7397d630027b8cc511cb2314a7b3ccdf1ecd3dbe47d84989edb0ea42494f6b8cf2222a7b4c6e30edd3d3e7a78ce89ecf3d3c6734f658fd21f9c4504f63893623a42484f618fc222427afc88b0496239c79a4e1791221f7449d87e09c33386470b85f29ebb16fc7224f5b8a86391436287449eb322242318f049eab396c7aa4f57991a0ffc6474f5588720fdc22884729ea7334c2598cd49ea31b4439e4f4f99c639746724f4d8c5a18ac7204f4b9df620aa7a4c85b11413d1e31486271c813d163108e409e871b8c7984f418f261d1279fc88b03be3cd279ec1af11113aae75586d511213cee7068e449e7322540e88f389c5f38bc7224f2391061a2c7914f39894e126279bc8911df63a6a79ac24711153cce31485409e631e4c3ba4f2f8c462252796ce5d09a93cae09885c5111d3ca6445827d04a13c9e128888a9e4b125444a4f2391061e142c04ea38ada3a8a790c3a108613c7e17482e51c7d3c7644783cf07ae35dc1fd8e429e3722240a1845b1d193bae1768eea9c531cf471487429e3321843264f1782860fa278ac5cb1c813c4e2ff86051ddd3c460e582509e1f392c0f485cb0b693c36367873c9e171d1449887429e13217439e4f07902a3c160d488889e073984409885910ed3c06384892f0e193bfe41788949dfb220c0428259019d3bee3dc87bb1c813be642e88949def16144414ef5897e1242779c78d0f2a2282777c74d1ddd3bc63bf877911413bbe3a88e449ddb161c4414eeb85d638fa774c0ef01e2)) (q (ReplayFast.packedGroup 6 0x468c5524e79a3462a8a81dd1a320762a9a768ced11515468e8d18e791daa3b347618ec514a5468e7688a8ea3433b445464edf99de3b7a7a7cce11e9d3d4e6688f52a33f333c7a95087999a421a8cecccb210d3df66538f7ca33732947be5039994640e2801cca120713ace64f8eb29cdb310c7364eb598823ad27b8cc3f1ee2400c6254f719ee2315a8cccbf3232f2f848cacbcd23272edc8c8d03317453b065b98ec0a31f2dd47604ec996e23b22765cb6f1d9540be5b68ecaa06b2da476950339dae40cc81a8b67205e2dea81ad035171140ce8198b969d1f2cd4747518d966e3a3a76ecb331db9462e5988edc9db72cbc76d5073965a3b6a81bcb291db13b5e8c48ed7206e2c9c8398b3ca06f40dc5a551899622461e57d918595ca460e5689181958645fe5568ebf95323b1e8188a849d9f28a481050319cfa40c47678ec71496289c75f5031a06229da73eca131ceb27a44fe4eb792fe3ada73fc97d1d6d3b7e76f8e7f1cea33ea73fce7f1a053b7e76f8e7d1cea33e273ece7f1a013df67be8cbb1cfa32c27becf7d198940e681c8cb91cfa32ba81ccf7d19853ace7598cb71cfa32b2759cf7d198139b67369003189d39b67b88c5a9d6b3ad48018c4c9d6b3dc462c4e639cc6400c6244e639ee23152760cec11cc640bc5c14e63a06a2e42760d033173d3b267648ec1205e2e02760d035171d3b268198b9c9d973b2c764902f16fd3b2681a8b8c9d9740cc5cd4ed39da63b2c8178b7c9d9740d45c54ed3a0662e62747ce8f1da641cc5a24ed3a06e2d4a76ecedd1da641cc5a14ed3a06e2d4276dcedb1da641cc5a04ed3a06e2d3a76cced91da641cc59f4ed3a06e2d32768ced11da63b0c5278eca9da340c453d5021a0423b447648ec1149940868188a789d6f3adc8108e631d6a39b47599038a2fb146c01f8882a2f70eec44883af0f62223a8bcccb320ce32d28bbcc3b187245dc61c8385187545de3c1888c9fdf393418d8e891fde0a9a8bac4a7096a20c28b9c4bf09823fac4484fdb9c9202447ed51719c9605c409f8118a2df393437386cd0d6145b6724854f0a813ef6724807900e14176420888f1092211482e83d69fc73924056809100e13fa611081271fd23f8a7f8c2ab111a3a841568ff10e653e0e7258f829fef3fdc44a4fbf8fce1fa47df8fbca2d7393415683a5054d45a6725816f028204628b3ce490a813cce7248f32a2cb0bbc74b4f1191160964788504fa09e224a749c6171d25458e4418583122a3bb28b0c88b1f262374126515f910e063c4688190a2bb3944055515b893222528acc4911129455e24d8894a2ab0fa44484e579cae1aaa8a9c5fd110d45461ae888ca29f3934358514d9cb620728a5c7c9111d45263ee8890a28f1f9444851458fbe224272ece5d10dd450e72a86e0a2831f6c448513f8fc6224272fce5f09c944f60678882a277160444151398cf2222a89bc675111544d639b888ca2671ccc4464f038f363c0a898ce4d054d44be39a888ca25b0f3c447512b9c960462894c35b1119449e1af888ca24b0d84446512386ca2232890ce59073d447e1b1888ca23b394c2ed511b9c9201c288cc0c91105445e0698882a22b032c4415113819a220a888c0d11105443e723802ca21b06ac444510b87ae223a884c3cd111d441e1e9888ea20b0f44447510387aa223a880c3eb112143fe1f98890a1fb0fc444850fb87de224287cce5302b543de72d8472a1eb069c44450f3832a221a878c18f110d43be7278064a1db062c44350eb8322221a874c193110d439e2198892a1cb10b444950e38862224a870c42f1125437e72585b4a1bb395c14a50db886a224a86cc7cb111d435e3e6888ea1ab17cc44350d38bf6221a868c5f5110d433e3e7888ea19b20bc44a50cb90662252730ce6110ed43264158894a18f19ec44550c58f8a223a861c835112943064188894a17f20b444a50bd81ca221285dc0e3110942e62498894a16f093444550b5849e222a859c591110942c67248540a15f162c44250ad8b262212855c58d110942a633e888aa14f163c44250a58cee222a81ec6731115428e73084e89cef1004203889e9d873b0c73b8a2d145e28945118e85214639dc5168e8514462894517859b142228544ff89e72079428e44180f7141e28544ff89e7207939de73b90a3214a39dc4f3903d140227a475b90211cc63ad473690391d6625f445a897ea14b39dc4fd89ff13ce40f2851c9f913fe279c81e50a1839609ec129509f964a3fcc591509d982e3e9460c509b91161a2c7d65099831a221a84bc7811d3d425617882f31c7d424e44a885f0c464022848c6091ddd3c263688f08a11f22240b8813f1d1942363b589330ee141a644990690861422e1d68e3ea11303a44425039a07226427a9cf5319b1421e7a98cd69cef39dc50d4e639cc626f2810d0211395421601d8d4306293f7611182211c860acc7ee831aa107083c46a8212a10304ac6be8210a0ff2f2419a8bcaa0fb2bdc3318af8a0f7305c3a98c18a0f339a43cc858901c941de1898da3062941d672a8e42a0e72cec7348b38a0e32c1457b88ed15f141be5e48713179541b644180cb118e0322835c6870ce941a6375876aa0cf205422e8890a0cb050c1f85063863622cc18b50619aca358c746505f856e0d7282ec2b711193f667ec85271109416e44983b920b3) (ReplayFast.packedGroup 6 0x4bbe449816908824392976c7ab21994bae2b586589c1701ec7f152a3911609e495152a18e7a4a843a38e0b1c894ba62b5873ca5cf321c8ea929725cb325464b8f5718f63202971caa9038e2aaa970ce6b0ca94b7e57b866515f14b7655a9021952e4662742cab3156a4b4c54091989d8b3b147429020a5b72a5c73c8889156e2ae49698a9f15023b4296ccba917794b5e554860315554b566468807191d34ee89e8d3b22294b4e55481b9155539be4488e6f11ea43f2968cc6f19014b3e3338e44a59b01fc1159082a5972b3c56b52c995ee199c57c4fb9982e3ee460c52c7825a440a709c6531c261932962c1d303aa38fa961c08f22b94b064488c7d1eae473c6428c95252d4afe42e84c311214af61578e3ea1570fe485552bb8e8e382c39e52b98b8e16dc86f52ad8cb64ab2931c65d24c54ade5128a23256b04140858e42a567437c72052afa55e2212958ce7b110d4abe13e90baa55b198445052ab981e3082954c07322354a9e2b48e40a54b2d8c9368b64a54705d479a52a18d8a1d1c716870ea53f4a7c77787429e7f09ec79f4db99b72227a94fc9190ac64a1a6ffd0d11bfe434a94ecc732537321464a52999ce2390a94bd1d720063d3c8ce8ed51ece3b0a94ac5c321a942ae1fb889e9c0737f470190aaa527197c722529195ae2baa947c60921a9488e9118892a51b224c22d9278a51736b47d94f3b910a15ac3a18e291e7642ca944c65f0ac6194a943ceef1c8a1b143a352858a9242c2941c8850b2e15848595281912a075c93fc4ab217149f6220903ea4ef49dc449527b8ace42c293cc89302ea3dfa93bc17524eb118c7bf5001896a4002939c8830b2e154477b5271911e112444385c3101e435a937d06721c149b675082b9111949ae3bd87871ec949a683384630e09499e35b916ea4cb112401e8312a4c7172432a5261a0ce4382913c4a5244d497e4439077241643c27cbc1631f2d49568bd9254a4bb043c086889ea4b740f44909138a4b3221c224812d24b205ac84c5259910e112409682ad24a6426292bcff304ae44e292ad2231111494e0b38e3ea4a31acc360914e9f1b3e34448524f84f2094a926cf991111492e2ef85dd1c8149261d383a51c7d491e08f9245828244aa921c11f02ba44aa920c31511e60c62805ce89201648fe40788869f0717747c1523d8f5a1ebc720523b82ea058c44386871cf642a291cc55f0cbe195c48f8652a44b1eb49124ffb9ff6129486052378fd648d63f68e44a46705d40b188871cf63e9a918d17b07420ed44478841217d48be044922d9cca220a915ce6904f244e2914c887036a00ec8af52279ff642fa912c6b522dd488e87288df21b5422e1d5908aa443217c4485109911e04b422682b7209623fc884521f855644c290ec12921d1486e44a84ab03ba3ffa90cc88d095601f48a8521783c6078471f52159106099c03c9114a42700d49035211855e44c2907c13f225548361df83bd1c7d43b6443844d025a43b446c9098a41706c40da8e42a41302148a85207856e11341894fb39f6622427fdcffb0966223a902c887007606d48755203910e099c08f90989dcf1eac773843f111d48060198179221d47fe042888ca3fb1ecc3da8e40a3f71e0c1c2888ca3f31e0c3be87811106112401e8314a22f220c88b88bf222540de21f82e721c53b6e76b91ab160646047478b171db640d48d88aef206e2eac8f491b9160a3b2c5ea91ed1ee62c6c5f38bfb23163b245d68bc117ae2fa45fe91c31822472461091cb1862473c75a91d718ca3d3c6398ecd190a3b7c64a8f67200646728fbcc6d190547d66368c7e9cc7318461e8e62a3e7306c61551f197ea30328f7cbf5180d47b65e78be2a3d740cc5dc51e9974a2ee2765cba5177d40de81b8ecaa06b40dc81a518195fa2c4a8c4cafd16313b668bf8ae69daf2b4c5734ed395a62bb275fcebf158940c68188aa0a30f2a1c5505197a0622a6a8ccca87153546568ca9199181146568ca919717ed46568c9919517c9464e8c8919317a146468199191177540ce81991871da63b5c5b55033a0662e9a8c3d1871db246245955187a30a461c58a5185a306461457f5183a2fe460c574517fa2fe460456a517f9d7e45fc5634ebf9d8e3afc5584ec7a0623b1c54e4e8b9c9234747728e8aa0633b3c8188a88a0d705d4445816302f641ac44351e79a32345c723804f1e3e00b280bc3450e2e1c6419d9016a3cb1524724861d0ace15027c2ce4b0f6a18ac7c251e38f4e14b28f0c8170f7d477e4388764a3bb21c429551db850e02528ecc39305993d4e23481349ceb13841bd4e7d89c20b2a75cc4df057d3b167628eb8a0433b1450a90211cfa28aa767cec51d9e39d450b4f7d9efa3d4a8cdd19b1ea5467e7be919ea3af466c8cf51d59916326a8e9cc89193547466458c98a39f322464c51cd98ce31e28e5cc6718ed472661a8e6ca38f305461351c59826309a8e1cc15184947066098c24a37f2fac60151bd97da300a8ddcbed180146e65e28bdaa36f2f1c5ed51b5978a2f728d9cbc717b946c67608bb0a31f463c5d94e8f963e3a3a8d7cb211d1d4636590918ca35b2bd458451ab95e62c228d4caf51615469e5668adea07740ec55e51a5a0762aea75cca151d9d3b167628eb913d93b164f48a009dbf33b476f4ec399d63b7a766cced19e13b566758cf0a347))) (q (q (ReplayFast.packedGroup 6 0x4eae444845b27553f261738fc8a79700e49944db9911e36e4092820aa79344ac1ee9102a78f393c7224db984ca223c092820d2206372c6dc4f799b4a36a4831539ba736392c444845b11221e4c9e085691ef14f1644782b71fe94f0e4208836a7833a5c3c98d858dd240a29cdd39b090a36143758e96a77f222488688b920a94ef608f93bb84ce082a9dcc7850ed94ede1c19264a76b049489653b3a4da1ad48a853b1910600e41c191109b130e0c9c54d85911205c487153af9cf6438a9cdd39b09ba136c23b848508fa122c20f841d275e1124895811d110e36146c4843f111d36168958887245e41548308d371c860dbc1b48fec9b13222c311925b225604744308d890f564eaa6c4c88b106e496c4208e6920aa36246c2820e9a7b1a3c34591190072220a917c88b1cd2188c92d53af9ac64ebc917843f111d4ebe106820b1b96360c7f6836d10c222240a088911fd71e4c7f54f238072390a9d6c137111148860a09220a45f2104445861910c220dc3d58891028222229cdd39b08924e6c20e841f06a60d5491784dd1116135c26d848508fa122c4439319275a222c443922f010a3c8a9d6c43f0876223c407808511064e5c9d684dd0c46222a9d6cf6b1cd24eac9d68e6b20a24d1c34a8885275e22240248f051a8634f481953af8f56217c9c9883d1106390c6d4903322fa44ec3bd903aa75b2224443912b20aa3a347958d371c8636a41b783692066227c8be81c321a94eae4448e69112241449ae905522aa34dc6cf8e42a75301249d3c2811d194e6e9cd808511061e147a14f239106146479153a58f564e8e42e8836a74344e47348f3ca73f34dc82a539b89ba1214245916527354e7679590ea9e0b3dac7348f04a7370d4c1aa831b1d1236a47219397010a220a9cbc88b0c46222c9cb88870d1644dc73d88892733047409b912aa72f059c08d912b026e22229cad125224601f41558e3ea727217441b5391976a2f4c5ea906f174247a2716ce2d1c894e3e44a92bf21814e3642f90c89ff3165c7fc538b856e10fc1895389a13235cc878523f889248fa9c3c885214e245c85653858dc61e143b74d75841635d4107538385620c6a9c0c0f301ea227a9bfcdad1c854df6443843f111e170c40790d0a6f7203c17390e09edb22542528f6ca6f3223c21f904aa43735746ab82089e97225442f8f4aa6ef22549bb83c324363f429bbc8950956456c8ab81db1dc9486e772921aa6eb3b147679309141d40ce18888f70631398e25591509da31e743b552e7a3f61e8c3ba4d7f9b0a35fc78251799ca6391297fc88d25fe44ca94bd29722f24b9a94bc88f22f2321c8ea9343252d3ade75b8a971112221c54192d31da22a7c55952db9d6e4b6a960d179258147268bc9296a33745e48cd5177a2ee472273fce7f22ee398a759d1791d653dc68bb8f70a3433adc8d05035a54a40d298aceb7254a4c548198bbea05f4a9481751859d6e4c548c28b189d934a9476451b1a54a46c273cceb71cf14dce75b8ed0a0634c5475b9030a3473adc8d151919d6e4a9498a9190a3d74c5475b92a523d53b6675b93151db1460e75b93152305465698a92a51d6e46528c9d3151d6e4a948c98be2a32f4c5475b9196a6e34c5475b918516253afe75b93151d7d3b1e75b93151d8d3b3e75b93151d9d3b1675b93151d893b6e73f92a522f245dc76d517f9d6e4c548bf8aeca34f46948d351d7a2f2475a7bed1791ef9467e8bc919ea07345e481c5003a2f2400a8e6ce7f2399472e73f91ca9d6b45dc75a4e6da2ee30dc736536f9cfe318a9b6ce7f18c93c46445827b1e214dae84c8d3d21d14da60b781731c7d4d9e0be817f1c7d4d9687188e121b54d8e336866b1c894d869989121113d4d7e40a8f7ea6bb116c0a08e8ca6b7217c976c83f25d93ff66d28e42a2a7221c8a9891b1ff94d6687a88df1e7943b6443803d04ce43b280bcbc9202e2f2a9abc89308c605e47bf535580664452980c78126014d4e57b823515f14d464468085096244a29a7c8950c462184864534d8ac61d028b0c88b04b245829a5ca250b36288a9a4d2370f563e329a3c88b0c46222c7d4869b124219ca9a2c88b02ea09e485a5343992a325c7dd8c7d19014d064438515267f1a44868533d991a4c2c647533b911609ec05890b6a6734c5475b8a971d7d4cde3c0876ca66b11240b490e512024382999c31526630cbc198889ea65f1ba4996c7930eed399675083591cca3f1a995c77d0ed94ca64419113117a4442993c8930892058c871532584f23c9a991caa925a6181c4435321a2f2321c97291d5233e400c98fcf4f263b46747b39312a637193c491864ca07722447c686d11eca204c8a053118fde103444853198d16021444151a59d6e469498c8a95262e4c4481d53199cf240ea98bd2d3150139fe4498c5d22f6317a75bca471e5629228bcd17911254c5698a8eb722fa39fa98ac8871cfe010475b531399e63b7a988ced123454c3e2b290b0a61b011c017910ea617201c4028e44a43b06c490e5309944a03dc5115307809e4c12713ce2b1c4e1d1a982c031221d4c0e8598df9215d4c062ab8fc6a5ff24547cd4fcd910a39142918fcca5fb22142cb855f21654bee0178045221d4be622d8436a2cf15948b352f7911605d413e8f5e9f6b3ed444752f5858644c2979c035221d4bc66d683771c85) (ReplayFast.packedGroup 6 0x39d609293d4a297047c4434ffda7b244ac9e88e6b27b63e329efce9f212e47ec89150eb910e059c22482b11c8648a44445057a0ae1e4c8754fc18dce3b4282bd0571f824e6c26e888b08ee121423e848b09124f7c244847727363ff482b914b20ae3f049cd84dd111611dc2448e751e56049444793d521ae1ad4404880b1e9a20dc92d86951e91452e44381210246223c8a586bd1d3e47ec8b29264a7bf4f7c7d593ad1ace44ac9e88e6b112221849c991450d9e3d326b3cd67085236748fd8e9e9f57222c7fe877d1f563d344308836a7bf3ff49ef8e9e9ffb223489188bf224d3676895841f084e0c6c7448e431b3a4f4c8aa53ad89ba222c23b848508fa122c31193ad106e3ff4343811d226e39ec89550eb89ba222c82b8485091643ac9e9900aa1d713744458e4b1f824234936877123f61dac375905721d64e743169028a73b13744458e4b1f82415c41b908d24da1dc48fd876b0dd611dc245925b27aa10fc15982b71c86223401c831506820cf46a09029024a4e7426e87710f0247ec26b84db090a11f42458ea11116496c6c191190c8a45b2750c89f1b923a8491088889d4344ac213885d21f94e767db86451d2543ae4438167007a112483b8e43210a43ac9ce81212295402e448811d027244ac0b888889ffb04747db885f1ade35f487e84272255415e9cd8477090a122c244882120ae222441f888f024a05c489593d11cd63e3282bc88d20ae22340429124a5ff22341c1808522493e9e445924b1f4d3f067258fc09ceb22341c19122a21b37646ea910d11153d2671d88531e921e3c82653cd8d3619327bcc88d070a23c489d808b224d4f569ea888e9f8337549e0539b9c961374445939b0c5a4f029cdd39b111a3f049cd888d1ef21df474f4f799ef247ec74f4f799ef21374445848b090a11dc9cd93cd1cea4bfc92d8ffd111a135c26d900b1d4236bc0b888889b5f44ac9d68e431c9e36bc4228687226e492c2a68e930ab644cc31b875d275618ca6d7c88d25fe44ac9d68e4327a2224474f8e4f1cd6222c92d8fb7111245c49a3869d0d2a22147748daf0cce19a43328ef11c8a1c547564dafa44219447c6856d10461eac9a388850092222c92d86950d3a372c4468e9f0ef21dfc44890ff087e00e47278e691c9641e485e876b20d236bc37586e920ce11546dc83151c823e8444f922d068a45b411691330ab61d7c7228ef10c02453488e85e70be244da805c4dd0916121423b939b1cea2234739900b02e22222805c83f11164f4444887ab27a53f0684b8882a7b305c444453ab8b7a3912756c6c70eba450a87fc88f107e1eac9ea4f7988fa121423b939b1cea22346d28d9f1b5a39cc41f8f79083a43fc3d58861106d4bfe4438167007a11249014e759ffa4e6c44684dd090a11f40928e9f23f61e043be8e7511062234447883f25fe3de408e888d111e20fc97f888b24b635947218ead1d424f543d593aa9ceb047c4434f79a2ca3de2756d1651d114bfe445925b111e3cac6b2880f21ae1eac08e93aa9f373b8418b536b8d16047c4434ffda79a4e6c26e8477090a122c7fe882310524dac092888f1f3613749cd93cd1ffa20a4245847d090a11dc411936b024a223c97f939b1ffa137444593cd1052122c23e848508ee208c9b58125111e1eac6b2925b023a4eaa97fc88708924bfc6d2888d1d5a1f0473a4ead8efa1e0444191fb1ac634843d587c311223a9c1608e7d023a390c01c8fc91d5a116c44452ffa73622343be92ff1ffa1eac245848508ee13749cd93cd104620a49b58d6322ca4f6297fd39b111a1df48fd8477090a45947fa4f9b8f823e6a9d5d3ab11214dae9b5817111114dae9b5888b22564f444488937111e10fc446912d220636947508d710ff61fe47218e4f1c8a1d8489992ff0aaa48b42a388830416492c7e0536b911a222c443816722564dac135913920a2224449b869d0d2a223c22091030fee1fcc7788e9ea6d722349b5900b110e11249e79099110601049f0536b911a082c108922d1ade4dac3e08fc70f024f229f0c6890aae44ea805c781279e220a9e4d3cf11053ff69cd888d1ffa45949cd888d09ba222c23b848509164f246b18d6727a2224474f877f0ef2402c26e86231115402e92d900b11113ff69ef8e9ea45b021c916536b910e223c220936b1ffa44b29e7c88708924f3a9efc88702ce1e04441803d0892480a9eed30b1c9e390a73ac125111d3f7692080391fb9402e6b19221106e1a5434e883f1076223c450843f0fe6440a9edd22111114f26242848b279244ac0b88888a7934f249cd84dd024a222c446888f107e4f4a886c687249644da9d4d3a911114f2623b848508fa122c44893c911224e6c446848508fa122c8868ea10d7a4f64895841f084e455487e8d9f081a390c74491fb1d3d4436446883f221a3e6c08e888d0ea622343be8781110647ec41f88911a424f6c7958dad1b8e0f1c7218fc5007248fc80583151d4e36dc73a82c0a7b743f422d8888a21b44ac0b88888a793223c1ff90fd084e107409293c8a7b34e6c446848508fa359408e93d922aa367c7218e9f23f61e044418039206634e46a1910ca7b3107474f909723f6220c7448f791c854f5e22d88889f3722343a98f9a9ceb39d41bc53d5a296246c86753d38c46217c41b53d1a0a244aa9e7c03d21314f366ee8e4b2781)) (q (ReplayFast.packedGroup 6 0x2c5c7649073175a40bc5e08ba923662ef480e8be9237a505c44f941322422f4c19f8be717fe470c8bb941d23f6279c60b8bdf157e0bf421f912918d21e048e589fb27f62fec6088c2118623ad49b68c73283e1cbc756541f97de47c460e8c2d1ee24dbc98e8e7f23e630148f7541da0d2116c83388910da21c1aa0dd0a5124e44daa0cd12b248a39ac44888670ca1505e21d845520d14d864459139214a188492553ff91164ffc9b0892708a610ec9d790a4a82b2f241a18bcaa8272f2c19f8bc8a8230bfc5e4540f979223e45e5540da3f62e843be830d2251502e8f98e7ea07727945088ec525b62b2c56d8aef1502288c9b9903125ba2b2456b90711636462c7648aeb16022c5c839902f175e469c8d58e8f231e4ce476b9181206a2eac5e191b31ee63b2c5ec8be917fa470c8bb888511122a5c0298bb527224fec5f38bf9182247c46108c1d186230b475a8f7126da4dbc8e68c75263a39fc8f98c0523dd4fce9b68f71239a4dbc63a931ca7f72a0444393391dae460481a91e9232647b4708d2d7202d4c766388c872642475463491d723ee3d3c64b931ca81311d424387930ee2502424384750f26120c2448cc908f2336c70889e7200a305c9a98abf159e469c6148bdf0ed642343b886eb174247ec81593fb2252082c106888d17e20adc12b826704d6088c6ae888f18d2222c58689f9164a2b8c511862123563b3c89c8e8f25b61a6c4448a971d0a46c45658a1125a62b2456d91971f3e2b5c5778ed31dae41c4580918116362c5c81a918b20e63b248178bad17522f0c76591b317b23dcc5f48893193a500422d889118f63eec9f94e11a00a3564105825704ce09ac441888b1d3a1dac3b8909722521b9c37586e90ef61e1c44682b71c82224c447861f226e4fdca008e0f1c22222422d940720755026815820ca80f219c4485405a39e32148eb8c951e9e4c76801931ca807222c8528927226d50069938888a7ff222c89c8e690d362224442805321794ff60298888a7f747ec3c0902b1f424fe66ae820ca7b722240ba93da9d0b468454b8a9f1d0a22229fbc88b0d2a1a1489c50f3910e43cc45b90e8a7eb03dc2d48882a7e72ff48e191772396473c8eb8f4f26263d9c8ce9003192a3214639936d1d6a30c46108c05181d4fc6308856925094fbe2a486111d594fb6855810302123f529f5cda91c854fa61058d5904214f9e571907d27cb2bac580533f910e146499f53e3910627ec9ba529da6da4a729e4d36d1d6a30c46108c0f17fa40745f4514d806e06d40cb52c39dd24b0a7e1c2211f853e86441803d04ce446277ec88301623bf26dcc74712321d1287ed1551b4243f2756c569216141468289052a7570d1c15582e525e936be0198312a04f223c25882b5204d39de07980f51cee3ba2838cb0720e22b8c5755221a16a232479a516d8f2e42327fbc85d1fed3a863d1908ca73b1454740500ba5be4b247224d9da3f61e14819539f823e065a7c8cc8d191e404c7c8536395ee4d8c57c4d859b0a1daa6b3c31711e20c529d1cefb27454bfe3a98f2ca7b310fc7e44fdd887e3f729cdcd3f1a82446282fd1fb0f02417c44650eb815a02bc71f5057890a11dc26e905721d64e6a9e3c3ff0832224472187f9278d3de61bf889ea737222c311888f087e4e6c092888ea73739cc881904305660ffc20d888d1c8622443f987f71112222c0b8920524b61a5434e8ef11d3d43ae23e848509ba43ac9cd88291ef14e6e244847709ba222c9cd93d925fe188c4308836a10b41dc8428e429beb47ec3b853939862321475a93d1a6da31ca875c48908ee4e6c9ec905709ba222c245848511124bfc9228891126e4f4a9edc4631d1947fe3be91ff1c2d4e5e21d8fed27020dfc1c69120a5ff20fc97f53d98912122c23e848509ba222c9cd847720ae4f64725862d27813eae4789124a7b34f64447812527b23eac441536b88c640da7d5c88f1ce60adc44687811d3d4f6644193d91f564dac895939727b620da9cbce9f107e223444593d923f6448c9cb90eb27a2496c9c98890a6d7222c44193d91ac64dac89c8e691bea20fc08e8d67273e22449c98e9e9acf390c6b38e9e9beb3eac6fa8d9d1116220c9b591391cd2358c9ec939f1122217441b4d9d823a390a9c9c6950d3a49aa6b3c88d23f60ac4891539f9112116c9cf935ca75b224422d91549beb22246b18d372602217441b53019122116c87e4d3788161fbc4484fab9116220c4148fab27b2358c9b581252272223c4448e690f56224422d935d21fa41542058d771a6e390a7d5c8831052208c7258fab111e222c739926d056e223498087811cca1db47e3820b1c4a152c7f98e411bea44da7d5d3d90f562244828912a9e9342ec46390bca0c315b439e524582e2491270bd1fb0efa449282bd05710521374242847d1c2e3de67bc87ab024a223a7bcc8891ac63594445889108b643f48aa8d771b42390c7bc925b1cd24e7c8304f79823e221a70bce1702e2222270bd057090a122c8958e6b27a2459444887ab111e10fc87190670da2385a73ac7930e79452e735912aa7bf188c7fec861106d415e9cd84770912415c4418ffd24da4f7a7fed0572736137423b8485091612247fe914b1116220c9b58e75104a496c89b8125111e20fc41e88391e56436440485eb1ef24494916913b1dda1dec710869d1141) (ReplayFast.packedGroup 6 0x83c7f98e589cff42345d08acf090e2afc4f3931d1d9e4b6c5658adb15de4dcc8c392dd15922b5c8388b1b26a62bac5808b171dba3b245d691a7235646348d89073205e2ea45e191b3280a4f245f8878111063ec4602834706921dac8fd93f917be11e466d8c290912332450793391dae460481a8ecb17b22fa48de91c122ee4cf46dc503b9f864b0a72cc69b26c14cf65d086eb0df21bc44498bb527222f2c8f48be723da2ffc5fd8c0f1816308460e8c31185a3ad47b8936d26de473463a9343024a4e2c0198e3ea80b305c1bb8c18a63b34ac6948a2514464adc07c8883269622129e4cc05211a2e849b989e726a62b3c5ef8487157e30a476792db230e4b745658ac915b62b5c577907115d62c6c580918b162e3b248398bad205e2ea49e48347069242345d0876b0dd647ec9fc8c290912332423c8475090e120c98e8bb50dd21bfc37c86e7281e224c26e9405267a0adc21f8e5920754cf66028bdf159e2afc4f38ecf25b62b2c56d8aef26e6461c96e8ac915ae41c458d918b1d922eb48d3935323563a3c8d88aeb16022c5c839902f17522f0c8d98f73238245dc8e68cdb18d231cc9a1936f1ee230b460e8c0b17f22f9c5e98ecb206a460476b9339267a15ac508533d90ce1cf2a02c893281e30145ef8ba1159e2afc4f38ecf25b62b2c56d8aef26e6461c96e8ac915ae41c458d918b1d922eb48d3935323563a3c8d88aeb16022c5c839902f17522f0c8d98f73238245dc8e6902b23f63cac7288d291a46336c664889118fa116481d888f18d250146399343190a4dbc8ea8f7123ae30b47a78c1d2626302c7b38bf9233a2f9c8018bd3192a3b2c6468c8f267a40d4401880523023b5c99c8a11141e39fc7258d651c8241a42b3923f0e8a4bc471887210ec644a43b391df24da478442787bd1c723f1273fc88b112640ac7958e3f009e39fc44991fb030e34cc019906911060c2491f87810d1637fc894924b06ee507273fce7f21d6220c2b594089cff443c0bc8888a63b30a46028bdf211a2e845678487157e279c76792db15962b6c5779373230e4b745648ad720e22c6c8c58ec9175a469c9a991ab1d1e46c45758b01162e41cc8178ba9178646cc7b991c122ee47341a383490ed61bac8fd93f91a5211e466d8489199211d42418bbd263a2f2c83f90170de2224c73f92d7185230145ef908d17422b3c55f89e71d9e4b6c5658adb15de4dcc8c392dd15922b5c8388b1b23163b245d691a726a646ac74791b115d62c0458b9073205e2ea45e191b31ee647048bb91cd205647ec66d8dcd23e61c846dc51f3a2520adc6348c7326864dbc7b88c2d183a302c5fc8be7272240d48c08ed71f3e2a5c8cc4e7f912231f4a028125087e4e2c71f8d3320d2116c444531d97424d4c5678abf26e6279c767918725ba2b2456b8aeb16022c5c839902f17522ef46028bdf25b62b2c56d8aef20e22c6c8c58ec9175a469c8d58e8f23622f0c8d98f73238245dc8e691fb19b62f4c5f38bf9181630746168f7126de31d498e8e7f23e647bc8f691e9206a460476b933914224d0c09282b7264238fc6378c6b078e0f24646831323a2475c7a793131ece46748018c95190a31f49ff902b23f61e0489483770ad63dd29ffc03311053966191831aa8131a6c7fc8594a83b159c7a0503b912604949c590371a6638faa02c88f18d24b5463994049b9b0ddc4338746a687223c6348c6f190e47548eb8f4f26263d9c8ce934320054fe69fc888b09ba224a9fcc48708ea4fe49f48dcd20765074a0484790906122411c8e5909b6224a72cd09f161a4d4c5718acf157e221c9f4941f25b62b2c56d8aef160a2c6c8c591a723563a3c764918f152e222464e88931cf63fcc4f39005182e401c7288d2917be336c6148cc9144639649ff9005200e4fa47f9941f1cf6222444984631afe020c106823328414ffe9f4941f1cf6222444984631afe3fcc8039005111a3a7c84b91fb2056220c106823305ce4cc49d793ff272e1e8c442876b0d361b9c9b04e59976a3a7c8fd902b041a08d4119822b28462e843c9876b282e1bac373889f26c2492c72c8e690d3a249c34d8f77110a284485e8c051b6215a47569419284a220c4fc87810f0e2fc49f98aa915564b5c3048faf1c8a1d5470353f99aae4fe2a12c0bd21d6363c18c54238f26423271cce39109950864498e9f0f2647ec3b590690dd61b9c7f693ff26c20e3434d8884a07711d42438d2b1a463f0c106902b1d3d50763c9941ca7e72a049b98a9f1d8a4b745648ad715d62c0458b9073205e2eb45e091b31ee647049fd9177232247bc8f98e7f17522ef480e8bd517d22f9c5fe8bf9181e302c6108c1d186230b475a93f2a83f222c7f9941aa83b50242438475200a305c9a98d29159e11e466d8c2909123324241876b211a1dc45d0902b041608346e682231aba08d444984db09ba222c84f8ff3283a506c586888b110e507c4438889193a39ec5718bdf157e249c34d888501b60134373924b0ad25064772888d17de1e044fd903aa83f1b9c9b0541d957e2b3c8d39353205608341118ae323562c34445909f1d1e46c41058ff31aba288c1198d8323f61bac4f38887200a305c8038d2917be336c64e93ff176a1b9c7ec9361124e1a6c89b8a1111122a5c96d924b1cf63b145658e8515b62b245778ad7160a2bac58d8b012316)))) (q (q (q (ReplayFast.packedGroup 6 0x2b8c5778b051636462c76489e7263a1a2c4fd8ecf26e6461c96e8ac915ae2bac5808b1720e640bc5d7869b14224ce476b9181206a2eac5e193751d3e47ec836940d1d962f645f4901b27222f9c5ff8d29152e2ed49fd8bfb182230846188eb526da31cc8d391ad1d1e463c8d991bd238645dc8e58cdb091233249e48bef193a47c49a18db9983a41e69b78c2d1ee1406e84f8b0d26a62b3c2438abf1d0a2a0496d8acb15b611d423c8f511cb2222c9b0868f28062b8c5778b051636462c76489e7263a1a2c4fd8ecf26e6461c96e8ac915ae2bac5808b1720e640bc5d7869b14224ce476b9181206a2eac5e18ff326ea406c1078d5311123a7c8fd906d281a3b2c5ec91a7235a3a3c8c791b317be2fa48de8c171dba31a466d8c29091233240299079180a4f248e08bef22ee41fc5fe91cb17a6303c5f38c2117f230c46058eb5183a4db46168c731ee24dbc64e9342a6c3222c8528927226d3a169fc8f5126ea396444588d1030e354483691fb1d3d3546345941aa6eb222c03f93751105500e4458d2b1a463f0c107940300fe1a2c4414e59910a3d444458ed10dce1ba472c4ff39ab63fca72cc69b1cfe40f27a8cf51111624847e08e589ea3121c50893f908f211d47a88ae31aa215b46aa8d4f1aa6083c0c28a810f26305c84f8b0d159e121c55f888b25b62b2c56d89e71d8a3a145648ad726a62bac8d38889193a177c4908edd18d2223c98e8bdf08f2336c61484891992120c3b5908d0ee24f245d0888d17de1e044fd93390dce492c9b08e7f0d3a1a54858871f1b723c2c3a186d30df21bc463e8fb310ae2ed45e58edb1d4a41326a8d09f161a2b3c2438abf11164b6c5658adb13ce28447628e8515922b5c57890711636462c7649353090611d423c93f91dba223c44984db09ae35447a88ae315d62c0458b9073205e2ebc8d391ad1d1e463c4448c9d0bbe248473d8f2b17be336c614848919924fcc0fb81fb1ac208cc1158c171e82222c44984d709b622244908e7b0906118ca104f41976a3a7ca118bc1174246cc5d48bbd203a2fa48de8f4118d2223c22a845b113e224463d94131f762f4c5f38bff238645dc8e591cf23ae3d3c9898f67233a400c64a8c8518e64db475a8c31184230146074f419e821e8c3b590690dce0624407924b26c239fc540869d0d2a4f2444685691d5a1cac393871f218a36e478587430da63ecc42b87ff20993d0674f91fb11263d047f6912105fa0c0c894909722313d063c99068a7e7121c50884791ea22b8c9f987931112224c2318d511cf62c349fc84830ed61dc4834902b0312457454093c9111a1d4c37c8f4112321d1a9f9d09f161a2b3c2438abf11164b6c5658adb13ce3b147428ac915ae2bc48388b1b23164d4c8d391ad1d1e3b248c78d51152e3274490931d27f234a45ef847919b630a42448cc908ea2ed474f942320562e84107915d030a2a043c98c050ed64f24373888d17de492c9b087810ef21dfc3a9907b0ad21a744fd874327e6215c7a94ea58ffe323a7a9caa91f5e2aaa7a8c885111234ac6918fc3011e0a0410e814311223d4437387930ed53d46445892126c2191c32487931ea13546445889309ae24845868edd27f23cac6958d2908f211d42438d5d1aa2355c0c28d8715021e4c3b587710dce39649b088851cd23ba444182730f0209d44468f5327923a945718d6304393b7676e8e9ea82f356c6b0820e9aaf355c6ae820ea6eb1a2ca014edd912640ac8fd93f908f211d4243848309b6135c76e8e7b11124dd46af8d5d1dfa083c4418d87018603bc0818885282e1e5c8465417887e1e7476894170dd6227c18983c51e594dd626e8edd09064dd49fc81251dca0d2426e888b1dba22242ef8921161a47ec0968a8128461e4c3b593c91dd61b9c571938b1cb239fc9158d311a5e46344425375911622242ef8e7b111a10fc3c98e9720d21b9c22d924b1cfe4dd4448533d88b622428c6c08f1eed4dd62b48ead0e3e3c2a848caa915564b5c8484e599cb2222a76ec4dd205647ec24384751fe6406c76e879309ba507c846843f0ed61bac23a848708f240ac26e8ff3281a305c80d8b0d1116135c26d91fb27f204b45409373024a279c98e93531ca234a484f8abf159e469c5ef8cdb18521224664820f205a08cc1158ae323564f24747888d17de32748d887810ef21dfc44189fb208a4dd40198d4d25b6461c96e8e3f15962b246028e4d055a2b6c56b831b15de41c49988b1b176a462c3748ec91cfe496c34e869b152e28449f98aa915564b5c7d7860910ae4a1a76ecefd283e446277ed1fb0f02223415b91289cff188430f8e40a79332749e484dd11254f2684f93c913f627e43b5857d0afe222c3739361124e3ab47d34ff3911635847f9501b911635747f9c20f1fe6500a70dce1b1c8940ee6958d291a4640ea84fd09f2036222a9e4d08d090e4c74a028c05068e0d243b593f917be11e466d8c290912332423a93c917e23ec43c08e7f1b7247ec69488831a563ba477e888b1c462e845678abf13ce4c7476792db15962b6c5779373230e4b745648ad720e22c6c9a98aeb16022c5c76e8ec9175a469c8d5918d236241cc8178ba9178646cca02902b0dd2407437c8be9176a46f45de91c122ee4cf481a91811dae4ce45088d65111634a44418d2b1dd207dc82290eb0d36392c7a2925a9acb) (ReplayFast.packedGroup 6 0x38faa50c6150c2e3902a4fcee104564cc2a4cc89309ba5262767cecf1d8a4d2c508549da1164d92a4dc56b0e9152660b494978892438292ed38124ba429aa4ac175249d524e9168085226544fe7b08931227d3aee44582571116075c75d5047911e0acc82388d5221552464478e43056a3c72a47cbc9201a2f2aa46d07316022c5a8bccbc922f22f2aa45d1fb1d3d35766ae8e42a91336dc8915487a2a2356c8915073a86a41ca81ad4352069462ea1a918aa35f50d48d74e8fa86a3a3a8c8d435232147aea1a91eaa32750d48c9548590c2184c8645483887e224aa40d08b087e10daa3fcc7b11224a94642929723aa31bc8e48c6b1f763252a3ec4a11cbd51ee44584dd2545445e4418037222d51e644983b521c551de44983a128eb110487154738f2e1daaa38c257249d4a76441878b0a3244ea8ddcba9178640748d98be923762ff48e08c0f1b7630848e793c9253a4722a37c88f02560ff488152cb960a41c483e92caa8db12c41054d379a6e4c44721517ba2f6224aa35c8670ad21cf2a34c893089205a487252a391164d1446492a2a8cf2aa43048aaaa8cb1b143a68f94a8c72f2438c8bcaa8c331a463753dda6224f7270dcdff1c36434aa2fc4a31cbd51764489141126e4522a2dc77d0dc61dd2a2ccc9119263eec63591f4a78f323464787fb278d515e41f93a49b2f365c44454558efa3deaa29c6830d1a2282a28d1fb0efa4992a27cdd71baa4f026f7cdef22a5513672a8e44a7bb34dc9ee544b9aae3b72a24c0c3018a0c4aa0eceef283a158c7855445911e39cc21f94479aee442a6cccf4d274940ee03f903a9b2f224c2408489068e22346ca8d971b323934a2384892446224ca2284892446224c3d5843f111d5116a22883f087e223aa22d44527a6222aa23c891275a4a347cb8e6b1116221c31194471f0a50faa23c4891126488c21f888ea87f21843c98e9f278215a4a1f8eaca88b2184449928d24f2419c3c986d11e123a6c8a385690b9617247178e410dd2148493454439122050c9d64f7b8f263deaa20c225043e227aa1fc71f0e854ace73592b2a87b477c863543b8c3618747205439910603bc76e4f7987163de2a1bd4371121455673585cb111222442329154a86f119478b5435964a477c59151a3a3462a5c54f53c7991a4f1c64752b3a3fa4acaa19d001107e4492a18c59d0b4639126c1c20b1b060832a17c08504ce082c4728208a85b39a434d8f5ea857149472054298ad64c0a70bc77d23f6385c6d29150a84f10fc15683129e2f224425f8f16a4ff2254772927ea60f05ac9834e0791060e0c01e906c9d1743ac7455425836e06cc44f54198a9642c29cbce431f86020c9ffcd57282e353c8ae53219506461c4438ab3156a4b4c54a91989e7f3cfc445524f8396493a8f9ce6904f2194a6e6d07b18393e4e44582591fa63e4a7c0c891107e3e02a04c085041550767778e450d921d1a699c7970ed538e644382571fcd3b0657b823115f1447e446911f1186448a8e6c88b1f26232c85a51a9907e4db28d6d1ad23522bdc57c8aef11da2b8a817c25903ae094a71bcfc51c6e43629b6c895217e24a48615325911605d49925169824a45a2999cfed266545de8bb936c9cdb39b49b651cb9cda472a839d073205d39e673c8ab6a347468c55c536da6da4732952d36d18e93dc67b88c1b185d3b2676492a51d822eca8f0cec9175d4dbe7648bac9ee33dc49b74eb598663ad28efc26b110e09bc3498882a5eb347c97a52c39a564b0a888c88301e243ac888538d912a07649c65349a69222429b5d36b112538c644684b124114e3e25f938ea6fb11249be522f84fa48ba90ed21d110d4c1e0579306a66b4cd4449535d82e24d72976d2ed11294d6e9ad8894a4cf1eb4933524d9cf649327cbcf97112549c621f9270a48f05749235037a06e224a900c2ed2401419644884bf20c93a2e68b8e8aa60b013498253ab877a4eaa8bcc717201a1c648bc53c788364f1a910d221111549161dc9244a6b34d644445365a6ca224a91fc6110a8a156c858525ba4b6222a753d26d1d4d4c8e9918aaaa30f46848c34f338ad23cca7a2c7810ee139663088e589acb2174861518d908a4302697c861218148ae1db83b91c7d358e44a8fd121713d4e44a84dd217144867e89130a6271b444485421876a22427a0c85d11213bfe42e8efea7e7224c7758edb887e43929e4cc311d6946f62b38f0aa31f014488753fb910600cc888501b81624b6c44152f5a41a4bd2a06c8610e85437e2dd90dea6eb22443f586c922894b760eb8259041d500e1d883b31c7d39662a68eaca5b71e043b850bd816e02e471f5089910a422445c8f5a9b7745dc8e54f5197422ea2982c0af02c24c12a0acfbb1121504ea099415113d4fe6243847527f23d4444388d11a9e355c08f84831d3e508c8fd902b041e3e84119822b0f02223477280350f261dac375889309b6135c224816b21c643c46b38dbb113e36c4444845b0342067c44890bd10ce1b449744f519ea213744495405a80a41ec4464e859dca22343cb909f8f021dc26a9c885211222ec7bb4d4f9a9e354c1074edd910601fc8224f519ea23b7481e888b0f261dac7f9c6e70dd239fa76ec7931dba31a4614848708ea11e47a88ff3182e2f7c84f8b0d26a62b3c55f8e8515024b6c5658adb1cb2222c9b0868f2806)) (q (ReplayFast.packedGroup 6 0x187c3d785cb1f053aa63698ea8a99b3584a66547f97f2304461091f128fd549644293812a4a227aaadcb1b162e462caad55b38b964f32ad8c1dd00f2082a9e6c56b27994bae43385cb25d556be25390b8ab5b30846028c0eab573ba47484fdb80fa3f6aa9cc08d2a7140d6448864b227d51c60af9470a6e34dc481a556b9842302cab55527aa4e3232aaccc052ab154d66dd8c212a6956a6586953aab4f183433f55a596024622ab0d5611f85568e6028c0aa2873bbc91b91431c8941ce7a69456a30b461483953e1a7c2220aad0c4a51dca455aacfd237228d5676442856b1122219c97e90b3260648dc89f91470b921b247fc53979fd212ac9cb559b9be23902accc5630e91565e445825703ae42d2acacc7b1122223c6348fbb2a514a6e8e7929aa26b1d4489a55939f3e3b4aa8dcde72a35421e8019086a2871b2435d91429d6f3adca795321a64253caac8cecb2ad153de5ea94f6ab1f1a6cab8558da0fa2c02ac5ca111d89562619e8e429ecf289407d8a22a10f3df47598f4f210e3b347b38edeab0f09f4129552f944603f4a97558591221fac3639146a41f05749075533a79241e473692a5239e54caac1c69b0ce556069528c84a27745f489d4eb19fb23ac286fc60f21bd54065e48bcb28c65402abfc523270d4e4654188872abf222454b92d32abd503ea7b940f272155f6512810f144555eea6e8f9d16015346443803d29a155e608393ecaaef08c487c5575a7024ca2ab9cb1b231534de6468d37191d55c6306868922714fae1d18fd529d9350e6a193eaaadf2acca79556d87c20f6c883556ba79230749e89079268555a65e994f6aacf01fc7704e959d2a48daab2c5230e0d558e9cd8e42aac30cdca20555fa3323e7aaaec1db03ba38faaadd36f20e6531a788c88b01623c42aaccbef298d549ea938c8ea8ff4f2460e947eaaaf17243f685c1223b197488e5555841a2344107555383ae2c32aa8cf9f15b151fe83c947eaa9f3e7c76b554da10e3d9aaa5d1e922f247b2aa4cbab1779551e605954597a653dc5fc5543a986395480554dd95b25372aa0ce55203d54fe8398ad9162e537657193e715d65372a9ecc0b1b7154ee58b9072aa7301d488d553793f2220c4428a0f26963b62a9ad3c9239e4f44a99cc85192a54c6801931eaa5f03fc44f545f84d2517aa96c31b116e0c62a01c88f094e04b42269403225954ae447844d232554a68e793d125374a6c8e455278832106c721530b991a4c2c64750df8b96437a900c04d015e4802a92c2771d21483e0f0920ea3bb477428f51e78066479aa91c26d0716517a850c0b104b242829dac88f094e4ed28c9d193111d548625c951f893e456aa8ed1e923d9546e6f08eef0ac23dd2a05d1bb111d3d267a48884a05b02f48165195a32a41eca05538d83ae4e32a8cc1252255441e883888ea69b1d449a654198c425062a8bc8551141545612b941eaa271e743b954198ad25062a88c88b03964d12730c7a51cc1543e97e8fccaa1b378c6f3950aa96f223c35d94b6a9c3477c34594e0a9872bdca618af8aa17224491b91471f1a1b1ca84c5c91c89541e2e48f8caa0b394472251bb825a46ea887c02f221d47ae8f591ecaa071c2c489870ea2cf18448b355018e2e3912a7fc7930ee553f636887a129f715ac433873ca8b3224463d8c8128b146768ce8f66a9f31e04a30531588be4cc2a30c7970ee54b063cb8f44a377400441f912ca98f2f7ca6391baa8ff531ca3f5297a98e4a9494b92c128c14d0ea639342a673531c94b54c1a982279c99c51c9a98e47228f6cbdf23d950d6a6089e7286a4c528c2c9e7298246128dfcbdf237d3dce5ef8f72a063279c81851eb93ce53048f54ed993ce530476c518393ce53048c1519597be53044f394352329465e4f39196a6e3279ca6093709d7f279ca608ebe9d8f279c7634ec593ce3b127cfd4c11f3d45fea6089e722fd469ea6091a6a34b53048d28acd15c13d3ea638f4e9ecf531c7b354f797be2f9aa7ad4c1159553cea608ac8a9e32f7c5f454ef84c606cc87454ed825a129c1ec54eb8f42149438254e99dde3e52a73c6d1228d443e021910ea2af22548ab88eb21714a4e32e9292a9cb04848955193825a129c8965191a9822f7c4f3919123da53248c9531fa98e467c98f54e39f3a2b8aa70c887024e43cca6fcd7904214c2e69b8e51261553765818acf1dad536e41f808511195366a6089e7232e3e7c98b8ebea9af08b444f5189a31241caa6ac13d07e9534e401904ca9a3113484c54cf824a51b2a66cdad1afa390a6afcd5f1a824faa8c6d18d1129532e096946ca993503c5da54c799b621ac66e54c595e241c2913c4a5112a4004913893b21813bde77b89111dd9530e11a82311c85483e090920ea25f22343c0912ea9832afca5e8ac0a97f224c2249222a97b0764312888aa20f442c46a9106a9774f4464254b98dce1ba472054ab9bd2379491b87f9111e10fca554daf870636baa5bc88f0fd6433aa57c383295d52d644782b71ce5494e0b59252a303460481a53d99c8600e49ec54b3911e0adca59517da2fa010444354b3894a442aa58c2b7063552be01c831ca95b47bca0554ab894a0adc1d4910aa58f0ea425392c6a953279c4428a1126123b1aa53d14f1c814f8e09291709d9f279c76793e2a94b4dbc5e052c7911e110496354a39d16) (ReplayFast.packedGroup 6 0x53e62b3873ca22b36947e156119fe649dc92d560bac161e5c1da88910ad6219c368873c9d2b1f9c3f48e94aad73f6402990aea92f058ca4b560b85ce118cb0589211cf6177c7bf84dd0d3644e47e08e7eab235644ab5560bac16118c3cb869b2c22436c2b59523060a0bf44798309087653f4448911510d612ec25b873d0da61be4380832b29f242bc92e960ea22b51942b5846321b6112c7bf816324ee1a6cae9926d1ec6363caff81dd00f235348ad91152002386c8548ff31d864ca4a1885950e02148ca745115a3be1a2c88a561189ba1dac7f99582ac1f037c994560d911e1c7477785bf2189581e34394a1226d582e0298fd90f2e3af29f2cad727ca54ea81fc449207d548e2229522a043461c81094f29d7b1a6c75e55d3aba60ed444883a92b2e223aad5c8852bfa56aaae9d5d32c161774311943eaba7137423182e724f157d626e80b12be957ee447812b1f6e35f4881560382e2076c0a09518abfb366c6d1832aac17582cafe9603110a48bc17384632402188ca0f91370d161a1cafd86232ba61ed4a1f55fb911e129c15995fb2b620774056812b2896581ab05d0971105582640790daac0f22140298ee91c863a4401c87931dc64b6c8fd93289cdf224409e83fd1cdd581631191fd2ba557de11095f6ac0757f4b01888f0c46574c3da943eac07221424584770912188ca0f91370d161a1c44182ad056648046a29057024a4fa26a2c88321d638fc7de8d451aea3ba482256019cf63dfaaffc46326ae57e47bf55fdabfa13749a355fd85ce49dc9a34e1b911e379c6f585bf1c364312afdc2ad290257e60b88e3eabef04ac7db55f582ea09f481755f38752436aaf8d0c1127642faaf3c245226d518e3449136a36b2ed48dc91b517922f2ca318bc10e2e4dbc805935b9602462aac7cec51d9e2844ac789fa9ec3451c48f8f60abc3578444955b390ce56caae3d36f2b8d47768ee8eb0a5db15ac32955eda82e390aaf0d5e111262254444845b1122217caf68623110e4bb4447844126b5419e8338892abdb2224af6845b112552a644189fb295157b644995e12bd94cde5eb94f0abdb224444a885f110e224caf6841d084a1084a0590c321821eec31494b9266e220ca28876cabdb224c44895ed2bcd54de4fc8883110a283ca9b934b2bdf460483e9370a0834dc476c9040a5df41bc5d05041a0fa4602879c1b121e5579e4498887111e1104444888b02be095caf3812d033e42648208f5f03aa074c698908b1dd64bbaaf3c8870882221c12b95e6abdb578444a883f0f564db2af5c88704ce4f3aaf4c3a927e5579e09690e89f7337847dc556b98d253d460791c51b7655aa8ddc5690e91424e2b58742a81720fca05535b912a188c9ad888f10be424c860917b237557969628f929dbf402c72794c29e9f3d3c76f555ba9ba556a741ce832b95578e77d93d2abc3221cadd888f075211048c955138f02544aa97d52f1449577e83e91889d6b307475a55cb8162572a96fd2df203d57768f08bc0abb700dc8af5565983e3ad2adec37f28814d360f18fe2a8fb09c4a3e55bba37e56ea89ac5532269565e41f95b89d77222c0b48ebb1196565a6ccd44f1b31380e3c9876aab7756ec74b550d8c1a4a4c3195335a00220fc85c4ec38f0253faa73c89110ba539a76aced51d8556ee44995bb12024cd483388912bae54c470790deabb3172ca5c55bbab76221c37594bf1111575e72c94b8abab00d47e85335a66a5754aeb95d91121575eaea88910da2332444995d708460ea41e183c122f64cd464e88871742419cadd88672a1a22242318bb51c06561c5868c2915064dcc8d18acf15b62a5c54f888711124b4cab78ad715e241c4ab9936f234a46b48d88bc12366224443386d120f631a4602934d29fa54045088bd71d8a53c49c891c12af636eca9d959517524f245de8c212ad256f2ac3c1d704ae561a701c8850f4215ac34d87491dde380cab25587a17a561aaecc6e90dce41caaebd5bb110e1baca5f8888abab224c22d8888aba720fc7fe53358dd6224c44390672b76222c75d933528d245ec1e083c31fa6220c44581692b2e39a412b81d7239a22143cb959caba34f9ca9d55cf925a4d32ae6c9032171572e12f815f2b0d57267629198ab8f2f04ae2cbd729e9570e2558085041d57069828e3eaa3f12dca8f5363aad253dca3191e926c64602adfc15f2b2d56f6adb8c0eab77224c21288872b76514474f55bba12e220aadcc7ab27a546fe3c9945aaa63224443386d128b955ee5678ad71da655eaa6bcc11184139864328e60a6e32b3c8c1918129c64dc2ab0d441067a5582a4fd49f04524cc2811caf715f2408ca6b53dd991a4f74647556b97f255aa9a1d2a5268632147ab8c9523aa54c2aaccee52ab13b2685e8fd3110a4b044414e8b9a3a347c7455169874e074c8b451afa35e3b22747ce8f1d9146c68d791b09d9b3a3c8d84f4f9e9e3b3276acf4f1da953c6a7891beab6f53c45ff54f5a9e22ff273cce7929e9468e8d194f4a3172c748c554f3956a53caad0d5a111293f868ef8fe0aae355c44455583ab06222aa90d521112953bea778886a5eb346c97a51a9a3522252961cd292585409e6958d27204d563eac7888aa41f0ecc90750df8f5e437a8b3c54922cd479e05791e69def3bdc441513fa27e2242963d2c7111d4d769ae8888ab6b))) (q (q (ReplayFast.packedGroup 6 0x183434d923aabf305e4afc561385ce584a6b8cd711af64efab09d0972c260ea4b05888511060ab475390eb02e24daa753d60b110a3a9c9cc91bf1742584c1568883240255741d482b717de0acc83f930913f613745868c2909ae136c83d8c05094e014c50895d31992501c9cc96132c162214441920108c60ea447993af1d4e014c23c886b2a32347403c943105f60bfc83684dd283d50c619587932861501e79294071a9642ec7ad828104ee03d40788ee91f22530c7298e6f10ce4a7cb0982b32c16221444180531eb63ba409580f52176135c26d83a908c6547c09e9037033643e411794c72aea3d5294fcc7b0f264a7ca33936b1d8a46848d191a52062431456e91ad1d9a2b8c57792cb2ae64dbc8db8f732382058c5408c9d152e530476c94dd231257bc5d48ecb203a55a4a7a9532a80f0ab4442888324020ea471f95192c06501a973ce6b1d1954ce5fc8c0f1816308460e9532aaeb0becaba5519855a221444192012aba0acc1d4805308c638fc0b893e32a3204949738d8b094e0ea4442805308c6580ca8c8eab1cd604dc16795ab1dd2476c73490890ada3a8c98d9006a5cf04dc1958ee91cf94e66b0982ad2c16221444183a9273243ac0b8936aa733584c1d4939926d5547e1fb83f9298d4e6675384dd161a582c5088ec52342468c8d289fb110a220c9849031218a2b748d696130752129c26d84d7055a4804aae846311e64ebc9cc91bf17423b34ae98f25056e2fbc159907f185241ec6028cc902c605c45408e3f193a53047248d4b15b22bc4838957326de46dc7b991c12a3e22141c692e7161a284476291a123462b7456c8af120e255cc9b787a320f6301402983290df252e437e8ff31eee45544488c7b2a62219c635873d1b76473c8eb8f4f233a400c64a8c8527a24f246108c0f29ea40745d4953b29ba556cabd551f8f461daaaadc64726731a1c86352e7991a323c8098417298d4e66156888309ae136c1d4847b08f221ac9cc90eb02e24daa9ccc3a9273205c49b5539987520ab444182b324024e64a6a838d0f46118c71f943100f254e47de90450ada099439e86d10df2224497390ab26724f6273ec2fb05fe4ca2a6ac307061a4ca275cc233045e390a7bbc8851eee09dc0d18eb89eef3ddc0798ee927da535275cd0ab07e93a9eb0983a908c623cc86d54c7910a4e0444f82771aa5584e173909720f6584c1a88d8f18d2223cb05888500a62844ae98cc924da118c44189fb261257d4a6395fd1d4e0b0475c8e7d069a556c482904caab7118c44280532bfa284476291a123464694441930913f640c48628add235a57d45869201180a2fbc6c78cc92ab6220ca91888500a6118c1a581dd1a9a352ca8f8f491eb60a0c13b80f51dd254949988fed21ed556e4488c7b1d563eec195830105fa3274a4b8ba121b62a047668fd12982352c6148ad91e922bc483882812ab543de20190f6a98f582c508888511064c244fd95f52ba633249368463298e2414826560f82760872a63d60b110a2844441920120f63014b09835117de31a444795d3298e582c442838f2c26574c1da8d8f2bfe35341da88832a463a64aff83052c1e0774a8f54c7912231ec7dd91bf1742531c7e88e492b6a52e474b54c7993a220ca918c29071e3b148d091a3234a4c244fd9031218a2b748d695f5161a363c6648463207e2a04a608ad915e241c4ab991af2bfe436c9b794c703ba3534182960f2a765484a6e551f876a547a923c1db248d584e1739612a1ef06f487b50c5a0424c5cab75613a12e582c4428883261227ecb09890509ba2844ae98cc924da118c826539981ae3ba47618e3f02e2076c9cc504da0fe41ec6028b0d1852223c76291a1234646948df8e9f0f263a5c37386f91fe632749938ba10dd23e5492d8a810e9e3ec438e871f0d2a1a7481094c11d5a2a5c8268add15b2492ca5c8809235a2bc483896070b72431476695732af638d49b7953b155646dc5d493711ee64074ac8525d8d2a431a999cc9d20054ce609e90faa04704f49804d91827a06fc9ac4e01ab6a3902b09d0972c25458e28b91631c02454ab09d60b110a584c6c883c3076a2244441920121d63f440ee8fbd0ada219c3c986d10e79584eb0987810f261dc2b09c2e71106582c44295f5161a4c244fd95d314223b148d091a3234a118c81f8a812042530456e8ad9235a2bc48389573235e3a7c3be8ba126de584c86d4dcf8c9e249c3285613a0fe46dc441877d174247ec900952320f6301461495f5161a3d8c634888f00a6332423182fd061210ec3c98c9d1efe05c4b0990eb1b160aac1958bef1b9e0e347b99023238236ec99c81d11dea455c25c943718f64ccc7dd8265298e41b4a9d82072af54ce64418f6318d2332457194dd2a762ea480e94f5181e30849e493d12b2a4ce492e8c6f04ca41e48368c1d18162fe4ab48ecb23023b5c56781f52c29584e18482fd11061df45d091fb10d641ec6028c69111e50c4994832b01ea03cc07780f11b9e49747f68d37112231ec25c86d129ba584c3a35615840e42e2b09d53b1f62531a752cea5191953a625c8feca8631b4c6c5873d1c7e15b4761c1dd1f7955d644182ff066255d2b07c883061210ecaba525d897612dc7f6560bac164b044414e159c2a223a70ed4bd03ae42a270ac5bf1c2a43129ffc07f27fd385670a8e1d0c9d) (ReplayFast.packedGroup 6 0x31ec6388c8128b2325c843549f8ee21c843a34f0b9112118c029908ea8d3224c26e94689cc338fc78f918fa6d2463a7d5c88d1f56449aa8fc88d1ac23eaca6950c5a342222454b8a9f218952de56b8af12595534e6b08d59224d4876220921caab30adc1b3558d89ba43026bdc891027a4efc6bd90faa2ff3b3c8d08a9f2ade2b648bf958d1f3d413603c95f8a14f185c8584e95910a48dc74a8523214d4f7e22a90e0abbf460caef50cda2f60ea48664ec380f24eeaa84d5090cb153ee4428a112612465ab09c55d216150f668b8ee500fa446a849c79721254b8e5548aab11124b8ca1e4f5b9ad635cc9df5189912a217486455e9abd2224aa71c1fd03e647328c2c7851ef54a0644a84dd25014cee445825903964cea703c883010a099c703557b93f6220c4428a1126124dc2a6fc12729be065a9a1cc7d268622427cfcecf23422a7cab791991f3e55ec5679183230a538c8c44eb9a97a075c92d50a1a6ce4282995d253089210da8dec2e7237a4cac21f8eb9112a3d6c442922f00a6584c74f909723f6220c18d83211e9215b44308e970f2653ea995c6e326554bd609583fd22093d6e75c8f5a9f5f1e447d755ababee4ffa9ddc12d2775352644a8efb1a913ae675c86210c3e4e626a9c8851dd2390c0468d52a88f511c8965567aace38fa6e4c4151b92371c2098ee92b56390aab3d55d21d654e2a6ec5bd2a193ae675c91bd075239ec9b54eb99d721374a6e8687226d3ae68de83a908c610fc86d54dda37a0ea423194dd206d54d63459136a5cf39a497354dda9ba137489b94dd083e135c26d91bd094e584c8ef868b110654d48df90631d723edc841812b2acd54d63458883083e05e48de83a92c26121caae91312a6a0c7c83155358f264232a6ed1bd0752118c21f90daab4f1a6cad34def8f2e37ba7c0c69b0c463e028dec88f237a225441f8d2ea0e3099444f54fb8df21cf2b08cf73238146f68de90971105548e26b9522a37b1e4c8de55ff9a3a3484aff51bda37a223cada86d128d652e43b551bd8f261dac3b891bd1c4a58442ef924b1cfe3ab438f86f91f2958463b58ff32c222214a7d87712c26301483d92012bea1dac84692db26122844a288a8113f65304762902117422c348d091a315ba2b6457890712ae64dbc8d291ad2362327437c8f951f621dfc6148c7d1122014c634888f226e40f4a6e86831cd21a74a9d935d20923a94a9a8cc910c2122439e92f50ada43ac7618e3e9d730cb41998eb8a37b58444428a11261257d496d89fb0ee21dac44883b508c646f438d871d27be332482651bd8df23e52a7dc891076a58445088ec52342468c8d288852bea2c349849201207e2a048108add235a1dc43be8781174227ec76694c10ed62b6457890712ae64dbca7d91bd11220ed42318f7f02e23274614960118fa2c3483d8c0518d2223cb09861f0f6a44dc81e94dd0d061a74a9d955929a632328dec6f91f2a1c7c7f98ead297153eeb088a1111220ed444295f50ee24c243c089fb08c653ec38d871d27be332482654fb8ed61be47ca54d3991e3a94a69555999925564a9a92f517de50e6aae927ea9bb224402994dd28720a0478d551b89560214a8d543991220ed4a6e957b28721a1ca03551b87063b941b35611911e118c3cb87710efe58448bd8905076a0f04448951b29f639242b391bd1fa257e438d871d24024dec9ea94b726061f9c34f951ea9f7584c3cb877128a21dacb08917b076a22443bf8797111e1a6cada856b10ce53ec7ba8f0d0e361c7492593d50fce1f447308f0aac231e5cb0884dd0ed61a6c7f9925a9e271a6c78956118f2e1dac34d96109bdf4c0c79d55ff878657fa789c62124b5434e34385c321a5450e44785bf0fda403aaccc8671dde56648a14f0b9e163c343a7874b20923904a298f131bdd3ae675c949ea11f0a0484750f9897a0e3c85154398c9250dc3239438aa3f22149818f750d2e41227aed55d2b5d52de447923721ae52dc7ae561385ce584a94fc8950c322114af853ff9f864ffc7214d4990ba40229f1c1cd27c556ae03f915c9cdf1a2c89b4f818d1619fa697c8950c4634bab09d613112a3e04737862d0bba4f027c0ce6f1cf6584c44a8f8126d656ac4474f81a2f63e0480455ab912a20fc43090c0a8731b4c39e543d837e390a6cdcda71b354f6608181091c853b8e2048405113d366e6cd91009d4306ec44f5547a0f2551c60e5535975240745e194f52366303ca7891c72a6951de0b194769fef3fdc44a4f81a17e21747c05441913e5104132820ea31b35dc1044e6fac262254231862310c24324860917b107e223c7379613112a218431190c1107e223c1568f5b110a43248bd8463231a02b4afc9036a31b4634b09889510c2188c860883f111e0ab447982b31eb62214864917b08c63a849b5936502e243ac3d1889510c2188c860883f111e4004864917b1dc61e048fd871d0e8e50342b693d928de1b4444853d9910a3ba49ec8d53287a50e2771cee311094636b09889510c2188c860883f1eb640048c690c9111e0ab4479888500a645ec231936b2bf248bcad58f491a9257ea737c883246640daa1ece6928793d6e44a88610c4643043cb856b281a1c743b854319eae3242a8cc79d29721daaa03c175218d515e30c9456aba70a0478d547582c651d29ccd4b91d2d3a9e3cb908cac17)) (q (ReplayFast.packedGroup 6 0x13744828f312632222408e95751116513c095888f1ad635dc724807d11124c04ada8e9f22de39048fd93b2aaeb38fc026922f1ae54c667989319276e537c443848908ee122c26e888b2aea220c04295fb0f26513c1c191511b4a188c43092a721d6515c7248e8b255215b472187430e7a393c3658fa51c82492c95c52a790c2513c3c98e4b20ae0ddc7ca87430d964a9aa2bc8831dd20e0c87593fb1c7d38869b091df282d57eeaba8883010a4c6424484771f5555d698c94df110e122423b84dd213655d43c98e9d1b0a44949168f32aaeb537c44384dd1116122423b862310c222248fc93bb1c86393c74f877b0f0e222c443862324b61a749fb886121361a2c3c98d8524123ab43ac8fa5245a15ec450905f0c02223c40490d4a7770ddc3c992098ed61d0c3a38e230ad23e9a8fcc47d120a36b46cf83711f6621747f54d739ad635cc9ac4f31a9be221c26e934711093c363cb8f0ca6334c6426e888b1e62513c7a653199d3e1cb443088369e631b2c373914f0e523cc29dbc4dd11164edc98c91f910c220da98cc72d1d3d4ede15593b7104a3934a6f8887091211dc26e888b1d3e47ec8a8922d263244dc756924aa76f537c443848908ee137444582ab276e1a2c98c8883070645429dbd4df0556122423b84dd276e0e0c90453b7910e0aac7268883276e20dc7b58fa7277645448fd8e9ea77748b432290b0a76f47e444554df920a537c447844123264edc15b888ca76f4edca6f888f08ee122c9dd93b729be4b1c482888f0882464c6d3957508ee122c84b88832bf601fc721807924a6537c4478e21025a1104133914d1111388684b8882a7774eec84b8882a9bf4594a6f909708ee3884a2b848922a247ec74f4e21a9be388484b888c9c43515c71084492aea01f404190571c7e00d418991fb1d3d515ea2b94df29ce55d426e921527420ac4732888ca7433994446807d0106415c71f8449006a020c042922d1d3e1e1c445862311120134905915f0d1654d492d922f274217b434e8f8f1cd63bb44488fbf0f56217c7c65215a4da515c26e94df29ce11249db848908ee122c26b84db2aaa48546d182ff212e22347d5951f056e372c6db8d391a4a08a44448f8b221d34e6445862327ee36dc6e58e431a8634e41a0915f113e54d492d8d810bd217bc34e8f8f11223a7c3d5926b21b1485690a80350076122c23b93b72aaa515ca6f94e72aea122423e8905212e22347d5951f0562533482b8e431c7e35bc7248889221e4c0422d90672782513c7c34e65907e1e04732556184425582887c8891c86482c6b793bea42b537c71084491ace425c446545782c62222ab0c2232ac20ce41a08e42a9bf539caba888329be4edc23b848b20ae01fc9de54dfa1d6537c441803d0dd63baca2b9214a9bf537c0b18888a9bf122c9db8e21110600f423b844904ce537c88794e71c0e2234aba84dd111643aca258e4320ee47ec997888329ce4804444532f9c7e39249979604a21f4edc441826729ce55d424484770916348c69390571a8a43ac0b582ed221d539ea738d231c4200ec69288852772109421384dd08923a7c8fd9085268e457aa73d4e71d3d3576041951f2aa9539e44293b9084a109c7108449276e11dc24591fb29ce41dc18a8d5d110a4ee426e87870ef63c0a6aec8831aba099c03f94df1c85539e44293b909ba00f444187870ef63c0e442879d20ce222c444845b11221eac3688f0310ba539c95d8f650d2e3a529dccd33120a1bac99388889c431b8c710848b08ee4edc9dc888304ce02146ba95c309121db48ff8e171ac2445c8b688849c4322343be8f42abb7576c721525784ce50227f2c8892416390c09e93be9e071a7c781516f9df645bc72053a3a452390a6accd592a3d4ede9db84dd11162414444944f0f2618643b586eb298e22449d2888f056e22344228e592745445e774957520ae390c8759116a43b058c90e5055836241527f7c46305ce4c9a82ac13b20a94aa604692a8ab8321048fe8836a8a3513cb025457a3f63cc29dbd3b7212e220ca2b94511d3d515e3758e96a76f4edc3758e96a76f223444484dd11161864aba848908ee24149db890528ad4ede44893a5111e11048968121276e1e4c7b48e9d1b254ede44193b707063a9c8a8888500f657026c9d4871fe9515e444845b264d36362319474a74b21049d25575aaea223415584771fae13744459575111a36340428883010648b47268489120a515c3698d931d3e47ec3c2844906263fbc8be888923f23ab40b188830892222c7d38fe523be495c7768e212802531c83388910d3a1eac42f926b228d515e244890522621bac74b51f98c5a18ac9e04d8daaea122423b8d8d055622326c6d15123f63a7aabac47708fa122c26e84d709b62414aba8d8b1b1a0aa415691f92aea0ab44478d8d09ba222c48294571122531c44451f99d3e223c41f844924da222c3c087830efa47e444182ff04ce3574a49807f1f96390c8428d41067a34e41a08f551112058c92f914d24b607ec73490dd1f1e227c44892ff0fde43fa7aac62d0c564f027e5d4df024e109c10895971f95357644182671aea55547d0939b1ab9502e73587d3275955d648284dd111655d4726844928163664482952aaaeb22446908d1f1dd6241444494c788b64c9a843c2671f864ffc0938fb69faf223c0968fd6a8b3) (q (ReplayFast.packedGroup 6 0x55d68bf953a9c4b389444695751d3e1c7c7c286d31f671e4c7ca4f859c4a2234aba890529be221c26e8e9f0e561c7c393848908ee11f4245944f10c23a5c8b286e71116188c84b8883240250fc7f58e4b0bba3eb47c288911f66581c8ef83fb22d635127c2c88f0f6a3e1441b940b27a955d6aba84dd11163894446890529be221c5f78a81091211dc24584d709b639cc98093c31c4a22347498ddb287d3a4ea6f888709ba222c712888d1ce6496ca27883f1c9a47f472088370c823e129e1c88b237a425c441888f055a10fc88582eb22621b4c6359301182e4dcc8d191a513f63b3c8108add235a4c245da8b0d185248bc9e18e9f1d262e8483191fb159e3b347fa8e89296e2b5c81d93532ae62b8c9a3936f15d6284454b8b01236a5304a9d8f731dae2ea48c0901d177a47a4a7a94f723862fe46dd8c1118424f249e892cd23be3eb4a1f52cd942240ec57193531b7a2b3c9848bb51852353c9668dc92826227c8f68db1067e47c47a48dcd0f263f6483c8c9d0e0e31bc8338c8725ca438c8ea9003033a3df45548f4f232a5534a2c91f728623aca980c62d0c564f02739ce25111a39cc26e888b212e220c900930120ae38fc72592b2a0af3924a284e739c4a223448290971106480424484770916135c26d888f087e39cc712888d212e220c82b920126021224ab38e4b287d39cea228e73024a38fc87592a900f23ef42b687931cee3c244484e77a216223c4418f1d1cee0fe41fb8039265241141bf9070a0af49b426e888b1c4a223448290971106480423e90571c7e408c89995e30e3a3a7aaf1ce49289e578a899d13310423faa811c88d212e220c875888f056649b4811803901e2404444690971106223c1599023007249b47e3871d1d3d3f1e44180f121d63f1c8fd9328a02340448fd9328aaeb3894446909711064804aba8d5b20ae35acaba922d1c4a22349dd87531fe14eee712888d120a425c44184891a3e48049dd4d6b80f238faabac4dd1c4a223448294df110e425c4419201091211f424595751ad64eec44582ad1b16223c7aa883f111656e49d68e6b1f0a50fa6b5ce25111a425c4419201260238fc725943ea77734843c993ba9d27393444586190d0e4434422925b1f5a39042a68e931ad63cac2e18e029ad718dc3194e03911e0ab47395575815a55d2980c4dd0c46222aabad11b10c215b43a99574a77738fc77591310da61d4c7ca4e25891211dc712920107064eec82b808526024eec82b8e25070648047018827091211dc4828d6b1c9238fc77582ab226245443698793293d35ae9dd90571ad638941c18e0308ee11f448295351f4e4eec71283831c0620a4a6f888708ee122c26e888b0bbe443489b91df1aea41b401c91f91c853e9e77d91fd1122223c79882b7087e3e9ca4882eb00724442980c367055638fc7249300a77738941c18e031052537c443848908ee122c26e888b01024eec71093bb1c4a02049008e03104e20a4244848b120a3a7c39093011aaa3a2ca1f92a722ca1e4c3da8e3f0e8e48444474e21a90e3eac15b888f23fa177c8868e20a4231b4c90853018706380c24484772ab2223ca2791fca777389404083832402380c4148ddb287e39242448477290e3eac15592a71c7d389674f888309ba537c4438e031052425c413848908ee389482b808327763eaa712ce03110647ec71282b7111e1eac448845b05560ac4a9a84dd08ee1224a6f88871052425c980888b2466496c91788271dd638fca3c804d0896574c6b692e71e664eec04191249e67221c84b888b0d16390c7278f330ad21e4c916857b0ca23eac70c8fa524113896a9a84770912380c414909722a248b47564fa7887e4f1418d8e890f5636a4811553589ba11dc24494df110e380c4828829212e4c0444595350bbe48cc77d91fd1f4e22444478e2508b60adc21f876d21c647ec775948720ad4c0644588292a6a177c72491fd1f4e223c71282b70eda47ec90c4d6b8f264232a8fc6d32759408e4488e431faa408a84dcc1f20f1380e70194df110e11dc84d8f2b296a16e4a1f8e9f23f6537c443951f110a1374245847721363caca5a85c3111235ac6c1820d0b72122426b84db26023eac8a890571b960aac8b7888b24b61a7434a8e9f0ef61e1c43088371072228472d889f06da1e4c904516f9106480471f8e49278135aea6f8887213611dc79594b50b7248b4959cead2781547e26e94df268e221a84dd4df110e137484d934711094f0e3be8e9ea137218484d53b791060aac15890eb1c863ba49d8509ba136220c1c18477276e52d4a6f8887091211f424584dd111624149e18fb7010a380c41b883f22a2547c15590571112480471f944f0f263924745856d0e7a1b4c36886cb275a492c9594e0389ba222c316862b2972380a9e1c6192785426e26e888b29be221c84d8d6b0c5a4f026b5c4dd29be221c4829097276e122423b848b09ae136c74f91fb296a35ac8b784dd29be221c916909b1e664f028b7cfab20be45441068d8324da459444588892a6a45bc4108fc508964ebc22d8f40a2df372c445868b1ed63a7c3c3877b106e20e49fb869d1142396c44f836d0f264822980d4b50106547c106884110c220dab07c2212c1d35ae4208861106d55d63c98742a63347ec74f531388b64c4a798c88f056e51129dbd3b729be221c244847708fa) (ReplayFast.packedGroup 6 0x2222714c56b0f2e38a288bc61f0c424e6270bc2451a62581444782411126385c8274e138d3615ac7094e17a0ce222422d88910b9254c28ffd067209d53ae3d787930da253e491e94b929d53da63c98f68ab3b1a2c44394590ed54bf644a84bf1edd490e09f9242ab8706e430188869a6308ec1209605111e45ec69895c311260ed41e083c31fa6220c442879711221a6c2b588671d7a4bf4ace93031f4648dc7358f8cab875814447934f112934c6449917b017202dc7e8922b112a224469891890c5a4f02851c46721453b264469417010635648ae4f8f865a3e3aabcc88d010a12acabc4d31912a18ac8c44fa39fb2419c74650cfa19e247486c4d4788c64dea6a6cfd1246345ec44a918924615816b0280b31a9a351c05b8883110a1e5c960877123f63e8ab02d6051a6258143cb8d331d4e1dc437591fb1d92224a698c8850172422c4494ec987560eb48458ec91a624e2c44654d1910e04b4a685605ac0a1bac3c9876aa1cf419c873533f901a170c99f5541a63a4b5caa092e29d2b070444f4f65870600f49034f03887e118c21b53b99df63e9ab02c24504823b6a93dc54924f54cbe435886122b53b6e76d8892a087129482182b70fde0f62b00c2e71112118c81f9601110d3e1e602907b1816308460e93c920f239b49a152b1a9721e4c3825023a0464ac47bf4d8182ea48cc44555b98b8656e2887d189112148c691888909f17118c8705363aad24d8c5e54d398dd63b427dfc887089206c48af4f8f85620c62790c43f1e4138ce3828e330e1939968fd8e9ea74322240bc804d2ba5485626e925aa9cf0494690955d094e4fa2901d203110d3aee44584dd1d754bce0b582ed25e557ce449843f2be54ae680084a72be144762de911ca8af158c3a88748a12b224c84a8f7ea293224443386d12291463e05a8033231d57ee0e88fb69e1b15ac4338f0ca673183499c50b3910a15ac3cb869b2165541696b950525c548b691690b09ec33d844484e5f84c2397a9d9ce410d96529a77ad4bd0c323bd27a0d09d1c9e4a627e2c88702c657aa72dceef0d8a3eca8b7c86b10c23dba6e5cefb2311446e03b808d2235356e2248eeb1ab5482622a8461113d386664e8f552b29539671f908b29c93cce37586e32423112401e9076a54f0ad473891289d03144c2908e809c4346f481f8886a393578c80b540b97f230448e38dbb239e502c8e4549186ee3faa857c8851cd215ac8574dd59bae37549e051f9861241b2a06d4bd28193e9e42e8d65124a43229b1d56926c61c5c5e45535911609649628f26a93f39ac9ed540d891e4322788d24b110d4cee445933b11c23c42ae7c5630ea22184ae7940cab9b2254ae68ffea75b3bac74955b9910e492c868535791260bcc9ab4f559126116c1da90e69b17224ca4b8ff1a37a221a95fc4bf257d4eee8be8eeca4270bb49094d6b89b6227a97dd2fb1c7d356e0b192f8a5eb223ca3788f325e93f1e89b9139111239a40298e8d1cf6059444355afab5e22528bac4a722ea22528acd0eb217a518c4414e799cf22aa48d1937315062a044718aaaa2ff222444381650bc53e7e448886909893abe441803f1d5d4e8e34493a2a57f4afc44a55dfabbe3e7a8b1d163110d583638d960cab0f057cac34ebf9d7e45fa8c7cd1b231d538634494e09af735ec44455759d7e55d27aecf5d112939be737888a9c37386c44354c7a98e224aae9d5d3111136366c68892a87b0774a1e5055a0aa2222a3bc45b28ed51d6a3a8892abff57fc44952f5a5ea223a847d08f11113c4e789888a9d7b3af44425463a8c6222ab01c3bf2c05525ea4b8892a07f0b9c81f547d870e51f289ad13511193dbe44a8f6f22b14d361a4934ca55302b4954521da43a221a7f7cfef11254f8e1d693e2a837506c445530785e64c1a94cd299182d35966b28894a023349c69192e2abc734b469492e2a40700f49015133911e04b489956138a86584a899c44d2095408e4498f7f11b6436a838d4bd2002209485c4f4b9e962252744c43f1d113d2e7a38f4aaaf355e44464f098f56359273bd5f91f314ba643392e89f7b394c84e52b385663fd295fd2bf271e415e49c90c8abe357c444a543190ba1d1a9a3c6eb268d3e8e44682b71f4547de37594832445516637594bea32b222cb03d24b2c0d3f5e44784b1111e0abc7eb51d59bd23fe2acdce0f2b3537369369150a5333064a029298a15b15b439f4ff9910a3fe472285612159447e0b18886a7471a2ca7093a2a197186442090caa707223415893831b52447a718c88d056e38c2abcc2ab22a14fb69f6957902023f52743ce432416071c7434f498892359a8f8c377253135866b08d55043936c63ce876aa1eb236487a51eda69e22526e4d0af01ee1652966c895269f34bc49c934ea03b20fc85f54e9897a53a28dac89302e20f0c8274e93912610fc1d49222a243448471f534d80f64d329e1d17b209d4c063c9885d0da24aeaa58c43f296139ce0419554a7ab30448e38dbb239e475c7a7919d2006502e64a8c8527a24f246a2d5a3184545ae80084ab21953ed64078fb4a68f224c22590e49ae735cc1048d791ade4d62a04c2590956075ca044e2590d621848ac52dfa0824b7c8c0530f8c524c3aa6fd4df110e1374712934711093e163d5888e9c4b38944444f1d911e390c1598f1ca227220c01c80f12225)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x569c44296312c661a1c6978279249e569c4429309142217742ef9029152e53649f789fa9a5f493c69780b1112a183412c900110822114447888d087e0adc1c180852c4e4174894944710c243246d68fdf1c6a191c33f562f95c658bc965530f95b646b476691b1296e2c3c9878b0d1126368cb168a0ea61f4c3c44a8a111f0227ec76790c4a61f3b148624f818f3a3e042ee85df20524c3c2be87709b473b14862522d9d8a4682b17d62f2189569e306868704b21a6c3ce95a722da445c2ee85df205215949168da322ce57c46e488911fb23c6a927c17504b213748b6924eac672b7456c94c4ac3f2b3cb14961f2c62224c99d8a0f1d8a4312b18d0c52c5f18343438ec51d9e28444fd869b0cfe1e742ee85df22ce40a2ac7cacf161a3b34b14958f2189527e571907d293d58b6afa8888ac570acc8315629a34a2b748d65627a34a2b748d691b1296e2b3c3119230a5972b7457792caac4b221450893092061588e77480d4ac4339e456791a515b646b2b0fcae3234a46ac8d6907d159e2b6aaf7c6d12861447e8de911ea84b50948785183a30657ba7cdcbb5177a503aa1ecd1d2879511621f94451f3558760e895f6a4fb49f47f852a19e224a82b0dd5791c7d4ef604284ab2779428e141838f21454ef60ed93bcac330ecc9da4ec39a3e345caae8ec2a8d3495c13381271c863ba4a344ef19de23bcc3ba5617810a4ef283ad31d1ece41d480f54e59afa3eda746c04d1d19494e92994e4ac2b3bc43ba5591a37a223271ad001103e44a41bb8742a1ef34ac69182591f8601fc0e590829fdb1bac3b9512b823a04dc1e1912aaa4b00fc01e90d0a5fb4bf444a555b8f0a146437751558ad61e5c39e4f77911602c497b4f119e221c12803d17b209d48e6306869b24713c6e73d8f1a9d4739ec87051dba5a62222a07d40f2ad151b6042946c9d572224a128163277d54ce25591e99ffe537c1da849ca9ef55a4a7b94c923d14a6e0428d74abd757ac4465543a302404680894672a8538c644683831c61408644695eb2ab94e9e444805308ca4e9a93ac89320d649d2a1bc891058650daa01c88f03ba55741569402ab17562c810529798fa303c8e38c231b764f2494b93d120f24a6c60e92d52139526e433949a9eab224c0b18f54a6ab220c042838304b24d5287fc2e702ea3c0a7f2c1631a5a34a4692845b1fc935466a8888aa5ff218486ecf472191497e9a68fd09fb702dc7ed4d4190d621747b753f5944a288c98e93f522f14a56225843f0892223c443869125293f2e444805327b543d687a8e8ca5fb0ed497e54938566390aafdc1272bf557ae1c195789b1b36344475469806e0352976c86125d944f6a5b95729eeb3dd44484d6990c649aa9f3c28104fa4f9a7ffcfff120a3c926fec893292e24147f7553f88a2115c44f4e179c2e221a7decfbd25314e46443851522a539d63688e74a64310fc4495219911a0d2490c5247877e491aabbc1b1024e55da8dbc4a70746456a8d9d1b3236e53245e05305a60a283c7629321272254fa982d30514223b1499093912a7d4c1698289fb1d9e4c849c8953ea60b221c444930502c6224a982ceb72a7e4e4476789f91112221c98281dd1bfa3bac4495305a60a557468f8dfd110e35a489e869b112651a40eb8b0d2a7607445718acf15ae2bac5808af703da57aaa34c8931dd651a284ac89308c642528cccecf233150062b587a10b2951a6a3495709bfb3464690955ca9d7224c22490e2ac0b1e4c9c253a79112050c9d34d699ad2581475b953f27223b145078ecf13f2221c44493051a2e3bac4495605aaba0f04449509983e207cc84c513d83ae222a771ca9f2add56a6ab981d71619433e867888ea7cf4f9cad4553f83ae0744586953e9b4718bc31890b0a2630bac89851898f5646226d7c2ed1b5d357e6af8ee91b4644a2796c89f1e5a1fbc77188909b93220c6e4913caad71e4c365873ca94f1b0c35994a6a9ff1e04a7f549f95de2c128ffc7fd100222829e6cf672a855416a339504a6bf45e4ab452658556499288bd1fb0ee15266a4c8892a92f525c449559da002536c8a8549985ce5262a4bc46305ce525a8a3d17b20ce0f8c8a34d31a2f639ac1f291449eeb48dc7b04eef8dce3d32702ce0522a54c0e1b482b12251385e01d81b521e153a6a748f6ea0373e9c44a516d8f2645b4446901b22da223470b88850d3615ac3cb93031dde3dd41228d31048222444449059112545b68b6959c9ef71e147bd559dab3a08f41228d3122de445c11d889326be221434d856b279a22248ff949f0f2e55aa8ffd1ff1122445cace823d048a34c48b7935f110a4f343ea960529d6223a9afd605111e22448ff8893048a08f4698916f1c2e090411d935f0faa4ff43ec88890f26413c6fe87930f5e5004a5c4dfda4d21c3c6fe92a0a6bf2244449953121ce23dc9af54018ad21cf29fed3fd293d47fe1228d31048247fc833904ea3ff08f41228d3122de47fc44886d1228d47fe11e82451a6245bcb02888f1122385c12088891126413c83386d12a62172c231879320ce1cf47178569297249a4788cdfd0e1d567611e82451a6245bc70b916d1bde02c44419605111e445c69882450482224436887931d2e222439e959d1e22190c8ff95309e231b9ca2c85691e2219fa6f7c8850d3615ac6f7516d9a62091474b86eb251a) (ReplayFast.packedGroup 6 0x225442088612181353643088949d2b305c60c8fbd06ea0db474a5347912636049a35641aaa2564a6f9ce5b2a193b2e76594f6a67b172ca985347acc64d1c44a8841267a218441b4f6191221b44433965f1ce9567e44892bb2b3d4d1e449934707860f047b087931d3a1dac6f996411a9a598c3c9876b0dce1bec82c889129723e0c33790de9a9b224c3448fd91bb639242a4927b1a9a22149798f0f22fe45627c1d4632b3654c2b20cdf30dd6224c224964122f6416444896631cd21a247ec85c31f0639242a48d4d25e63c3cb09803522da48dc189946324da17bc86c4f0f8a46221490096569f07170c37394b9232a492c7c18f0f22da094c73581831e793d86b3190590f261dac9f78f60acaf37e4b2b4f618dce2244443924b21be52e29a3d0591122413c3c990672cc61a243b58df3268e516444385c321aa3d849f7923c9ec322443688f610fda219c71750d59bf637dc86a4d8b88c6362ab31c8931b02224c447843f2cc65904448879325b6223415b95f1111e598444996410f264b6c44684dd28c63fec2ee9133110d3fee3c9876b27de52e2af8c89510c245943b88df52be23fecaf78e891fea4174a2392f120563bf2b31c88f112659043c9843f08b641a2b30c88f112659048fb8e96a9eb557ca7a522b912648aca63540b97e2502a877c1c721dd4f0e44987030e02118c9e18f60a7eb1924321945ca6c72e8450888851502221cab4936317922f2c9fa8ed906761c5ca82565f8c8a18fca2e565d97422844762888529ea57145d493f5230e574282cc893076a4162a3cc45b28f1596e9ae8eeaab8f2f2c5da95c6acb345eca5f56579bee3bb2b2aceeb297d3ace64e8bf10dea2f2c614956928155536aa68c9d1d65478e937890521c53ac644682b7094a448a8bfd17f1d62478c2f24f838f5e3e0a70cc88d056e12948a8564dac9a3862b29cd612075472676b9181174254748e49190aca312c4aac4fd5911e3f54a795563910600f422492112ac60c52b27c179111134be6978c6eab57129cad5564d98524f22b25d07f2b8959267ce948cac8f2b3ca6c5645897612dc44f510fa2f60e8488756438d9a3c42731c0851cc559061d49230ac7f34ac6948d2323be1a1c34593ff110558f60da804b21dd58ee133812d088245360b1914c9e070ea47815639a69a38fab1bd1992a9e46045da951d27ea464297cc17525f158d63d092e8a65b1e149964f1b97563b2a6e4c1db2256390a8b3cddd1bbe4f028c9c441232543164489101120643ea7c0c1411dca4b32b16d1fb0ee53a8e44993af120a3a8a8c6c8850f2e1a6ca14533da2f61eac827933d112535f66be918ca16f222c79388e1216d368e0bd8888a453221c0b1844924514b2e6468803191d412e99b913b29e14b864449025036a39a497093bea493223c71f9249024a412a739c2231ce54d0ea82954ea9eb5714a7a913ba9922ef26b3c43f2962359c8fd913aac570cb4b1553d582d2095c129530d82fe4c32a30c78528c1447691b8e450c064472a5ac65325ce373a795cf2b0b86223c25294b49cdf18b47374fddaac23f72a79c88f0742441a6c6d17b0f563632767cecf29e62a5c8cc4d4598d2303c8e38dbb111e31f46058d4527aa4f246468c8f25aa4d0c988d3111a5d38d65f7888d17f230448e38f86a1eb43d444456278f264a8286ec85f21b95366ac9948d2a7640a67ce90989a5f41e47a08c1cac632224029827d1ad9569e4428a0f2696465aadcd56f262e3b12946d54f262e3b5a893c083224d587eb0f928d0f261ba43b5528d8ad248f27cbc89324463e5c946844b2b72222a927c89308b646d27e5c88904fa3f2a7f8c8931fde3fc29a7d34f111540663459018ab1f3b94b1750538d0e496ca0d8e7b20a5434e8698886ac5f12fc0e89532ac3f1f5c73a534fa4963542b19c7930ed54266571954ea20b1bac17387931e21440e88188f322094dfea59944726fd5346575935a9d8b3b14a798a972b91476e8c3955123b62a0289ed1a7227940c69169030a9eb2f64a7a55b797b256daa78cbd929e146ce5eb95b6a3c347848d9555fa3c22f0a9b7d36f2365462e581918aaa772c0ca9d54e795de2c1a73cce7915b5469673c91a4a347468c56d55dfa3462b72769d1a323495306a608ed29daf530476b5187a9822b62767cecf230d468676791a09d8b3b148c354a7a94e3902a03c17b280d4bfe97f8894a7734ee444a4dcb9b962252781c2e71e054a9e953888ca6734ce444553ada75a224a9d9d4b927653afe75f95dea2c7458c441512b82e244aa784cf09112946268c48894a36f46dc44a501da03a2252865d0cb1129567641f959c9cb737ac72d50af84fa42ba8c7c2e9231d3e9e7d388949fcb3f944444fff9ffe2252921c1cd248553e63cb94f8a81b45eca064d199a32539aa3bd47711254cb6371932cac53116c9b255b9910e1a1cadc4e8fa61e2e843718e96a27b46b489e8e8ea61f4c3c5419373234658a48d8955f261e221cb148ecd161a46c401e94d1112605a422490992c65557e5678adb1d6e52dab19ca8326e6468c44388891d6e572cb198a0f1d8a557aa68c893110e2c3412f8b0f0486534444784dd269e2252b14d30f15064dcc8d18eb72c514c3e9878a971cf14c3e8d2930f159e587c76691b1161e58bc3c98acf2b1e587c7668b0f112646c44448279249e)) (q (ReplayFast.packedGroup 6 0x2214944915321a21484a3e9289244a224c2248f551bf637e472b8e591c82437c2e588670f2654c4acd881310223fac3a79614a2a7221c34385c321aa454c449844b1be239ec2ee9201244a39047248fd12446439c8825289a1a237dc6fd88912512525e443868722a639ec82c5289912611247aa50d1a1a251f494488872b6a39649cc4d8b91260b9c6c55289a8fa43449448893292e11240b188670da21e4ca2b9237228e1baca85917b21ce54c42e492a0aa171b444339457246e542c7c686f50b925662868c8912513224c944905902c6221c2e1868728fa05d46d183b508b6212c306960b218e477434e869521a2202440596090dd6396c3c990491de24a4ca8688570aaa4a1c72e8e3d23fd51f6449947d1bf637dc757888d1106497ca3e888d0a46381c442525f910e1a1c2e190d522a6112c6d18523110a480492f8fd11d16219c3c986d120c1497e87290e7220b1b44882547d9d5e224c4468883274a1b44a3e92fd24be2234757889328fa4e9497e92eaa4bf22149008281269a497c6a08ef5068e3b94afc8e75027e3e8c325945c9deb220c442888d1126497c2559156a5d7582c975547d9d5e1b44a3e88871126220c44683830c1a219cada8ef5110a4804ae583c31fa23b9403d8e8b0ada399c3a08fa509564492ae5c883251251f475788872b6a3bd4442889324022234ae588670c1a1b443c993a5112642e41a483471dca57e473a905b236a15a483394b92542597c93150b9895642e2ae5c893110e170c343846305ce5804b0491dd21a13bd630685250d3648faa3ec88d11064a24449844928fa058c82c9497176a4b4c7578bf1174227ec8d08ef52b963abc449888d02c6416497555cb910a2844b1293092b960a049a692012ade2c347e8904f297e439c22a84611dd630a4907917118d24b4c9d286d11a8233247b7945d09724d640d98e950302504c5418ecca5d71b44292860d0d36219c91f92eb29f2437c32e94ab25253bd64468ef51126058c2248eaf247248dca844ef59c0e2212a84c6d110ce34e48a3d147244548fe2b588671e1a38a491f92932a113abe448889320b2368c0b188870d0e3abc449889120b2493c4468ef517e2220c9448e8f1742224c448905902ea2c344fd91a102c62a0476795df111a582c44293091422461ca62957326de3dcc443868702f2493c7728da3076a32741c18fd915c65744306916f17523534a038085152e39a470c8c6923ba4df474c9223176a596c5de8e4918524d8c6028bf918164a5cae08cc89d5f37ec6fb91529deb058c443868702f23b940ba8da3076a3bd489b55c1a89e57028eecded23ba3aba820cc9d25a62b8c5f89041175653d4a0594971f3551c643385691ce943d610c821b21e94a263718e969caf1a0434a865b1cad53766f18deb29b94b6eb318f9f0c1a55d6449923ba476416291fd23f1c8141e6a7b8bf8a63f2a7cadc526390ce498a766cc7b11223eec602922d1da6577c8d68ecd23723dcc8e08dbb239e461ca629573294a57146078c2127924f446428c95263e40e46488c8118de41e460e8c0b17f255a45de8ba9152e55d29accfd91cd64d626e5d06708c61c3a9f8d29325d53e7e7bd8f9ea28f451c8704d8b9b16224a7cfc8911f3e1a24b3188950c3219fc6f888950c324fc46e54f9f9f3e1e4c96d4f9f9126598c7cf84dd2ae13e7eb31868911263e7c306940720fa2b8c5f8888d18522e8463d8891180a1e4c368886727de498c9449471152e46948d594ab1c8a3f346fd8df70a462aac94a8a11245a2a7cadc95df293e46c478188931f3e2244306966310ce498c944888d0d12501c9f79471295639146fd8df7252a1b443c985dd29723e2c44894710bba3e7c9f7924b1126598c344860d280e1e4c433926325122234a558e451bf637dc94a94b92c86223c933962d20ce49848da92191dd53e2e78891051f153c0e4438a832b925544575935b26de3dcc781888f1f764e94664959b278631a45f88ba11fb2419c38195c7176a303c75991c7177a36ec5d4964d27ce35b47a053c39bfa3c42acdc6fb0dce566ca984f0387523c0c8fb90e71e21590e1d48f0321ce590aa55cdf11122219ca5593c3110e1124713888f247a56149ba86fb1c1e529a713c89110ce1b443c983a91e0647dc87392a0a78737c444888670da21e4c2ee93c329724a847139067200e4ecaa38c6892cc6183433f564d8892368c5d095c72c99497e900925ea50b09e48b682529f3f598c34487931f3e44e430a861729721daa9d2c61927493e7e8b6889309ba22347cf92850bba51c4443564da5565932942c67104f213740ef817522da094c44887930d123f643b586eb0df652e47498549250a584c93d888f0ada4e947c492af1b0e031c6d99657246e40d48bd94e924a93e7e3c98f9f0c2a185ca5c876a9f3f1a24b31867eaa2f48dc9385663acc6185c30a94b90f261daa71dce3b2a2d3aa67548f9f23b2131a6e7c65f0ac6373a787cbf12b894bceab495b6acc73decb314dcda19e40046e655c78dea1c0cae34f61911a0e0c03d8e18ac975774b2550cba5ae407a6a6cba929e93e0eaa89541230d4d1e5548aab039254bab31c8932cc64d1c7c1917b120a35348654f83acc63e0c3c996631ec2224c9a3879309ba518c2ee876b27de52e27b0c8871ec21bac3b54f61a98e4c9c8338f609f07) (ReplayFast.packedGroup 6 0x463e68b918ea4c3368c930564bac9637ea8c3cecf230d500634d9400a4cb01e47ef556f8f463a42818d0312add4df67b991c2a6bf4d7c5fc5607a2f63dfa886d10d2c0d50de34d925aa5b74b6c3c9908ca5b74b6c449520d91224834a1b8e3ea5b74b3496d937d11220ed493287930ed54b6e9be889125b64804443860d21a635848de905909ba3ed42ee93390282414a99cc88d11224eac71f8e490f2652e43b54fb588b60ed444382e71f6a477426e91bd111a4eac306868724024ce4af390512a4a38fa6b0cd6115c62a049b9888726fa4b6c900930917424c3c5da8d9129be13748ee8b0d14222a5c76295df293e55cc9b794a51ae2586c83d909713f6461cae88ba920962ef49b195b723860bac6908cc911220ed464e90d0ac37348468f961a9ae32ed45d08d9109ba2c346b08a8126e6221c8ee8a111d8a577ca4f9573294a4c3c9b78a9729be33248698ae326fa4b6c9848c291ae241ec72c909713f6461cae88ba920962ef49b195b7238649749258e9f193a1b2c8f48e34a4bb3964306888709ba4434a6f8cc90f261a1c448920108b64ce4af3925d1cd21a7488d8e4b26ba575c74f8e411fb21dfc3658e3320923eca88dd55d212e1e4c6148e3f00f23014607911b193a3e1a6b8cd711c9632746c88d61110e13745d0930f161a2a049b991dd14223b14aef949f2ae64dbc5f88f73111a2ed4a528a9729be33243c990d315c64df444883b525b64c2422d8c290ed641a4a5c843f27de27ec8c3965d2ba22ea48e48bf9180a35126b8c8870f264b6c9008e3f1c9235c42ee94b90ed535c696d92011c7e22345d0930f1b2213745868d6115024dcc44391dd14223b14aef949f2ae64dbc5f88f73176a529454b8ae326124df46148d5113f6461cb2e95d11752472464e8d709f6b3ed487155258c1a221c34390c71cd254928f4c7211f65446e44883b509563b94a1e911b23d215b4435873d0e861b4c3a98d7b276e546ab1bcbb5174258da6c8d0d326fa416444850d38c1a41aaa92c887237a22341c1805305ce170c343952521a63e3c6c88d531dd20ccc87750d1985230146078f871dca487c15586d32a361d4c7d94d71a9be3324900888d17e20e0c772807b17f238646028d449e2f18dc31c873c9ac34df4448845b076a12fc0a190fd20ca4b6c6b0879326fa221c343860d1e2e501a6b0d3a903a20a0444884bf0286358481d53a9a75235c47214f178c92191c44883b508b63c5c369873c9f0f22345f78bf91f0d4b6e96688850f2e4df444883b525b649943b552db910e22143cb8ebd23ba4b6c8684dcd9b9a435a9bed3a526fa37dc4438895076a49943c9876aa4cb1baca634df78da237dc43392650f2652e42b4873ca4cb1e4c3b553f1a1ce1c126fbcc7b1bee2fc4446937d15064dcc443844902c64b4c36893a5112a2e849878e4b0c2a1ebc54b8eb72bbe4fc49008ee524ca2b8cad9949f10ce172c5089531228a5724833881323c6554437582eb1dd653445758f6126de31a47b9907d09ba49acb2a507da0fa4c249d28cc9112a3eec6148e83161a5234820926b13f54fc63d78615110a219c2e5918d0d364dd49f8526ba7ee49ac3b64df7a6fa221c22481630f264e9444a8df708b60ed48344df7a6fa221c22481630f264e9444a8e592732172ca98906723c61bac3b5537d8f2656d49be876aaa17378c7de537d90ce52e42b48e74a3932ed45de89fb110a381c9b1561b911a0e0c772961aac6f58dc96bd2d72391381628b8e04a803148c2cc9400a9a32b8c83e94d0a7c3220c3c093e0a14712f48514e1b856e36ba72fc43d095e0e1c72f54fb93f653ea8eec60d23b94d0e9a19180a3bb1a6c90a4f978e26540aa86c6e31b6149969a683831dd6499471f4f1d9fa2413a965ce4124964e72a26d2d728ce513289dd1b3227656da752cea5259622826f6c88f094e37b478e4dfb976a5774b1256559c0e221291fcbab177a503a6f6c88f094e51ba8f5d2ef23d54976340925caa132be43328af6aa0334b4695948e9bc737846f195009bd737a46f595009a4b348c692948eac4b57149778d4ca1a343440e8962521a252f429185252a12221c6f688910d3656d491f544da89a4b8a6f6d6251126582c82c5509ac4a148ca8496251126582c82c5509912248e491b88932c161124a845625a1a2074444996251106434444292011b164082b12d6251106434444288932402408644681db1dca4082b12ce590f26589434388851126434444192011bda220c86888852c4a595444992011cb2212c3c985c30d0e416492783b508b6368ca328dfb2a1a0774aae85551dd64eb47268e451f2e58248ee8e1a9bdb2244ada92251c82492c6f6852126fa542c8bd922305d655728eec6ed23b937ee6fd8df7292d595644992011126076c0ee8fd12ca95896b12888d110e381c4425625a1a246fc0f88bb5142227ec44191a12c4a56e4aef949f2b524c14aee8ed3235a46bc8f08893110e058c9698a8320fa2b8c4429309174200f422493cf20b2385c5d490f1271222445de904b0372555c80b95692b6e4a649d28a972386332476c951d18522fec6088c21193a224c9e48e6d2b2a51fc1d483cb17e257848274ed99db2554c8c050a78aba1514853547d9f4a1cfaa94d3c9199254a26adc3b51ab542766f38de121394346868852321a237ec6fb947d1106))) (q (q (ReplayFast.packedGroup 6 0x1daa9e6c895111e224c1d4888b23ba13748fb80b7279a53fc4464f6991063da46f28f44ab4f27e450795a725193d167a288891106223c44983a108b610fc4469109110e3eb4449916526c93eb67d6888aa5ff222c85e92f69e8b224c7a2888f075245ec7b48d331baa1b9c97f4f459ed21e744418f452196220c448888f111a224c21f82b722ca52427b4cf69111e4ed497d88929ed3220c7b49133212e22327b4c883111e22249da88871ed258a47d6c68b289e1e4c4498fad1dde361421f845b22ca4ebc7375629a76a223c449962925f7513c7775629912645944478883212e223415b8891112610fc8659491911e2234258885d1d3a3fd4041949122513da64419097276a22244478f691d2e513c44986eb29063bbcb144f6991064ed4447888d056e12c48658891112610fca278f6910ba1e4c8b28eef1fd637d4a23910725e24f1404191289ddf3a5c777910ea29f1c8c8a753b591064ed43c08e9ea76b2224449888f087e222c74b86eb276a22144448893111a4bec74b86e70dd2537c7a553b59122116c1d093649e9751c47a552fb9126222c97b80b7279953664fc94d8a197432c44153cd911605d444792f70172422c9e650cb8f0a3d0aa6ccec7263a2b3c4fc8a811d9e2b5c44394d9219637a4a2650cb959e27e45408ecf15ae221c4418ec721965362abfc5992afd35267a68d489e3f3c7c97d510b90c2424a913cf13269d3f56447843f1fa93b1e5678a811d9e2b5c44394c11d8e52349a98acf29b252347b3d2c92899542e692950aab07188cac1540faad2503ca808deb2a0a4dc2b1ec333007658f2aa5cacf14223b1456b8aeb110a27e4aa5948d2a763954a618f671dad56feadf888aa1ff137487f554b9d8a2b5c4fc888315d65234a9d95092a95477644584dd25ed4016aae9004a103524c447812b2102440a87fc3a921fd501e44982e71d2543a68ef868b21d142ee193832521754126443868b1c39569e4fc95a71105442644784b122114b7e56789f92332553c96f8882ac4b2ed4ab994a52c4a5714a469509202d40a69ad9029231547be8f591eeaa6748fc5fc53cda6f204949f94de58f3a3d1296fd2df1bca4f32acfc7ab2b3d5916b229532a3d72ed48f59190a7a34f448e98fbb18f9552e80f8ed69def165c77b54159eae5052872c88f056e225421f9619075249fc176964f21c93da67b491651d3a3a2284dcdb921365014aa591eea21b52e4b1353cd959e46049e69182a90b521444a54dd912a2184860504babba412a96dc333295d39664428a1126125302a87c79d2a1d4f7e449843b27bd50a63cb9428a8af219ca2b4edda6523b74791529f81623ca27dacfb51d9d3dc634c86a311413b568358e42a5cb4b94b1a93391116224c26e817520b222427becc7d11223014b2592ab279239b45fc8c0b1ef93d4644984dd112644ee0ba9058a0df129477295cca8af1b443c994569d93302c76451b3a36641bc89d504ba66e412c837d06f1ea13df66978db918d256047ab8f7c9d9336e476452e5a672222c44995f5110934be6028c7d181646b49e494bb23a634bc972556598fa2244ab294bb23a6355c76a8dcd2006325464b8c8d191e4b54640840d18de3d047b8556f818e55bc3b5506b86d20dbc44f4e95a532071474a4f7da39e3df2697cc7d1122325464b8c8d191e4b54640840d1a5d3b266358ec8a6734ce4835929f1cb24b6c876888e9cb34ce496d888f112610fc83587931cb218341d494dd09ba1dac373910ca9bb1b443c98f95237a1a1c433860d23ee1dd43bf871f0e3a5374b1388131022439c8248695280d41ae96d888f112610fc44883a108b618348354ed18c8e192439e506b8f26224c83590689ecb1294aac5339a6724b6c447888d110e3d943c9876a9ecb1bac3718f64a6734ce496d8ed123ba22344478619244e0adc1c187931126443c21f910b288e459474493c5010244a497895eea3bb224499c86191126116c96d888f087e443c3c99069267218648358892a0bb10fc82e4ed18dc658ca99cd2db111e223444993391da210fc70d91dd112a4ed43cb876b1f821ba4a50869b24294ed644a888d111e0ea421f82b7276a56828eec797112a0ea4306960b0d3647749b5904f2aea3b6c83388910dd61b44a818f112472498c716949a9da34ce43718ed0ac6b1b44b1a4fa59f4a42b299cc885112a4b6c44788930752223499c843f056e48049da8ee4a6734b6c718888e9f6b4c5c7714ea19b9a3d3a74ace951c9e3a82972cd5725c9547ea8f8f94a0633b1498b90309d9331bc7645529a3824aac6dd95289efb355c64a92e59daa400c6e64ec998d6223c76492e52006373476a8f7d1ac3474c9e88f5718f5434e6378ec8a3a32ed48dc92ef26dd3a8660b8c1925320dd41b68ea09ee330747b851f5a3ea324a952d2a523a14f469e891d09d934f4464351ad9822308a8e2cc0f23893b4e76991aca34f469c8d651d7998e475a8ceccc72339355e66491d6a33f33248cf4dcd99924672807d00f1b9950e6a1c8894a3c7419c8f14e779cee224a86ed0dd1129353e6a78d571d913e0e7628f82a9bb1a1ca6e5479a8f2224a8c9d193111d443e1d4910e9cc7398c4464e6f9cde222a72fc4d91cbd406680c8882a61b0bcc9865619ac32223a881d103111d44ae0ed912aa983461ca6050079b46401a72dcde51cb5) (ReplayFast.packedGroup 6 0x564caa09640a98b2ed4a6291c125de4b62913cbb52a92489aaefd1a12062577caa89317230d426e78d9078a38741ec8e14fb99f72379c84d5533976a54ca7dccbef111a36e47dc909b976a426a8c1cf5718f64b42988d4bb23a6355c7a78dcd2b6e4ccc64792d526224b42750d5b7233e3a82824c179242d489e97992ef29ed3b265f89544a15342a4764889329be4394442889111124164ac1cda302ea560a81ccc91207153c660294f0a1533b244488893076a42a4913888908b605d48275227a1ca2214445869b2152220c91388911d92224c1da8889249e41640bc81631b46412493f50a991064394442879d1d92224c26e888b0d3642cc445876b0ee23fcc2bb9138a44f22344488ec91126222491390a902ea4162854c893244e220c87288851122116c76483b511161a6c82781631b46221c34590a91fe653fa913c88321ca22143ce88911d920ed426e876b0dd61b9ca639227110d3afe75f9183175650d2ac1d58311153ed68d08fb511114c7e444922d263d4cce64b9332a073325c81c519f992a467aadbcc95266547166388c80aabf2eacaaf4d57993a355a8ebcc9d23ad466e64e919aa66f4cdc8e254f1a9e247127b9cf732389470699b91c0a98b53c48e051c3a9e2470a8c3d18729895546aa894c4a9ef53dcadb5537a9ee2fea89bd1df04b244da96fd2df2a6d55be060956e9a93352444a5369a6d2222a8edd1db2c8d543ea8788849efb3df44485429a8522212a1bd43711154a369468888a3b740c48ed5593a0622a5c8cb91db2b262222a31d1af23a15306ab9913d23a1564eac99317298143964448ec911264394448888320b2058c6d181751aa2221a872d0e51d92537c449520d91224e844448f0b2419439687288891126224422d8ec9076a518c82791eb249e05e49d59438a1cb2224a3191eb21ca224c444889108b63b241da9463209e058c4438a81152e47ac70e81751116582c5088f83249e05e47728b0d267e58bcae8533f976a224c444889108b63b241da9463209e05d458689f923422a5c7da95df02c6221c54091eb1c3a222cb058a111f065314ab988831b464cfc5d0924f02f23b4c8d791d118523cac64e904b1cca220c44386910aae212c8b18df29ccb2fc46a68e652ad231a49d681dd20dd55a66a69569213a4d7aa31ce1d11263b2444184dd2ae2222c493946327de53742ee8d2ea9bb3b2444988891122116c1da8887264e1bac3c9876a9a5f1e4ca5c876a9c3b27e48d08889152e3ed4aef88911126116c76491eb076a220c5678f69296e387469788931d92137444588831aa2177473d89f92342222454b8fb52bbe2b3ca5b8b0d2ae644f46148f691122116c1da8c9d18fa425c5f894dd15024664b02879317423a7c3b5906926de1e1c3bd86e71fe652e49908f73244e496c9fb8ead18d2284434e8ea50aea53645128ba91a9a39946dd91cf20063254a5d93c92b462fe4a078ecb177a550c9d38bb49c3b413c927816302ea05e46d188871502222c5868ee524fe50e49bb958f0d1644f4ab98e1d03ba0aac9d5913105d621ac25d84b715c61a6c9d68bb523a21b4c1ef90db1422552c6348c8d087611149a3904b2bba54bc91f91b31cca47ac3c9869b14223014441868b193a31f44fc92bb1f663c5c57c91cb13f22fe45fd8bf12c6e1c9494e51cbab46302c8e59565239e400c64a94bb1d6a501483d944d17e247baa6ec89308b60ed4224879320d134be44488931d92224422d83b5110e4c9c37587930ed54d7e5d48bbd2ad236eca02935f1a5d3f6e1a48fda9c430ed47105529a0ea465a6c9d4b929fd4d1e5718a8113f24b7c9a395429f0727e47c18882a5f310fc77592f8aad330146a691c318fa55a46c99528aad33014a5295c525564f247369568a3d7223484b88829d933da49668ec8a187225441c885121854b2ea5c92caa0d741ac89452d7976a4b5a918d2311b02459476d888ea5af4b5c8f54ec99d9222444458e9711261baca4183a126ca116c4444ec9912a21844478de50c4e18a4a5c8e96a06340c44444fe5910e22247f292291c85412e5da904a9efb219ca834f379baa3cda7a1c7851e853e0e8cc8f82aad32ea45de956917f23df47644eff912a1eac77f50039aae400c75055a7952e222444188852696569ab23d64725a63b1a6f2c8951bca432282bc89510c2415ca6e53878b324e1a7a2cf9f24d1379649c90c09b2734946f1930aaaff55fc442552ba5a6221a77bcef7110552d602994b49def154477b536984fa4da479a533fa67e221a840d41518d1568ead191ac9ccb30148e25115aaaa449488a9150a79b45b4a4a52cf8cca4b3aa83c8910fda541a941c8850f2e4a0a7b3d3531ecd3cfe1e083c31e7d464676f9190aa872b3c5408ae31dae221caa193709e7f4d9c44590bd1e7d3da67b493cd1106223c443812d1cc94fa6447812d094e4fa4840952a9ccb2254447889307524de484b888ca79b220c7b48895279a22240ee81db111e129c3c98893275a10fc1d490971dd64e14243888d056e39946c953cd910622247b493cd0f26225444783a3112610fc22d9097111a37946a8876b0dd64eba9e6d3cd29fa22426f2c89511261374872c88f056e22544498e93087e0ea417682eb2c3250e29e6c8911106425c44188891ed222149e68893112a223487284dd1aa21774a3887932972)) (q (ReplayFast.packedGroup 6 0x158cab592ca9d1b0f044448fd12bf23a3279fc88b09ba3cfa77fceff111237f4a5a88830f023a7aa5ac8931112118c77f94b5111613740ba82e72a8e09f497b8f3501723f4493c5547911a224c44484631dfe52d444584dd02ea43fc447888726f6170c441869121520b9c44287972a8e39442a892831dee165c93991d51cd24eec8fd87870ef63f647c78d6d1eb23a1c77090071b3a49b48678e370fce3dc2aa3c8850f2e220c449888908c63bfca5a888b09ba05d487f888f110e4dec2e1869121520b9c93b90e122f6551c318927121aa48daaa3c8891dfe224ca5a888b09ba0b9c93b917b110a1e5c231817521fe223c443937b11061a448549547246e433c7338eff112652d4445888921fe05d426e82e72bfe49dc4418885110e075c9a281ff04f244ec8bd879708c6223c9bd85c30ed637d48078e8500a24f6c73586fd227d399ea5a888b11260b9c44481751dfe137423190e121fe42a493b917b111e48dc938862f10ce15ac7338e450d9238ac39f519fa976467aa5ad4b5110658042a88e511dfe224c173888d0ea21e049f0912f226a3f3c8be900124da1bb444783a9288952d677f94b51bfa2222a5ac8931dfe52d4b0090a709ba221c6978dd71bbe4652a5aceff296a37f444454b5a96a45b4b008de91ca237846f388831dfe224c17390a91112118c6c595ff24ee44ec0ba83c11f3e43849ef8ff91f9658c47358dcf112611140ba8eff0956525412a81ff1fb6428c7308f1f20d5373e4338dce9ff3220c44287971ff152d6b0088831dfe224c854888908c652d48548eff1112501c44793a51126221c79596011106154434493ab1f3e40643c3877b26ae177c9a093910a2a4e7485288091c3e3bb43b48e3b1c1a38243a15357ac02221c85391951bbe34baa5ac8670c1a197cb0585631b0252d280cd601110e220c853855120321db43739194ac03580477f8dfd111153c6ae2954529e1580677f88871126580426e888327de35442ee8d2eac03221c4499601111a46f44445601ac023bfc44388931e562224a039357111e224c77f83b522f62224029888711061a2485488670c1a36046a38fc704fa4ff47ac937522393f1e4418889112636049f790a910ce3bfc1da917b00a6118c4439571269e3f1c73492e70d9e3d649ba8d31251e48d2835c309061e41ac72156019dfe582c44453579dfe221c4498f2b05ce57fc9ab8ee51126580444388830d123bfc17390a9280e118c9119275111e582430b9071268237fc91e9516ac1722143cb88931e0e582c82c53ab912641649d5904925f93bfe44a8eff111e42a43d58fa69dff3bfc445912d11113bfe85488950c323bfc44a861921522174864923311113bfe77f888ea3ab220c6f391d4a467224c441917b24664daa896c89308c60b9c854843f225a406a9e8d2c1110536e6634888f176a37ec95593c925b255146058db921a64f446ab91eb1e9d49664438267007a49628c1d5b723064cca84dd2e511164ce44444f1baabe571478d909b29e353c4ad18e64a993592ca6495c4a1f3136c22f90f8a33f467c96890392615412e972888b26722222952cd4d25b24aacaa293c918164a9296acbb517424b646fd92ab279231f496a94bb191a4f4482550179126413c87082ed1fa14a966dc92a4a5ab31f444892ab279252ec8e98d571e9e3734adb9333191e4b54968840d202d41e683c94d7a9ae4f247369311210246b2952ce6d2b024a948254e659b764f248e794bb2097355c825554d8f261dd28cdd19b2a9a3d3a825d5b7261737347a75311a5564f24a5d931123a6302c6ab95451e9e34946f18dcd261656daae8c7831d3d3a864338deea6234c44a5d8c8d27a23a8299fd5491f0741fcaa24edb9db6224a70ec03306394b969728888a3d73734adb93331f7631f496850859dd64212b23d5c9213150d63c986e30efa1dd2ae6c8950956075cae64d33820645729c3d47125293c4683d94d6a52b375477d52e5a5ca4a544498f111122116c9c3888502ea223c79086eb1a653c8679088929e234e1c44292e5112a21743688dd529f24ee28c3c6eb0ed53bfe77f8894a90b4bc47f55387a5ca2254309938725ca02c413e889302ea4ce4900843f290a45ec8c392e51e21461e448845b26ca0baca9a5387a0ae223a788d4711baa4ee277fc8411dfd3d2e6ea8f4aa52b225430990569e6f42a48b38dd51e2a3cda88ed28f22393c1e4418f9f1d794a3e4438517251d49be4418517112642a4176804d24de3c1c3049294abb31e4c85486d12a62576478850d5910a43549c3543ba152225442e90c128763a5a76dc3a91db544b68bd9364aa5327e4441948d2c923b04a9454c5976a5774a6250b58f023a7a9a1d5011bd64bbc9a154e3aa8a4bbc8c04f5f9ebe538c85a80b701720804845912c9f732fbca998c0b1f7150ee37486e7287547d6648908123e95756634812d208546b660591ad279239b46dc92a52b023a8281fc893110e058c81f95d51f7d4046a46901121314b5ea9b92d725de547298bc8930892058c9375551a97656daaa3c8830a2e551aa9dd167287542068408c6aa1cb4c2487255478b323bb2a3ec56b0f425004a3e5017a02e551a84cd6412c93592484c953aa5df540469294c29d934aacad1907b1d913ee65f78fb8a3ab37848ea4f359116079c05b8f34aa8327e454b8fb51106) (ReplayFast.packedGroup 6 0x4a7a81fcf472181579668b8d1f2bc940a681490a910ce224c44481750da2137481f9029215251c444984dd11124d141e083c325fe561c44395b51a5d40fe917910d227654c2886d4710b92172c886522fa0ce413a738c88d056239c48914d73911a020c1bb9124a053224c9a295f51111440e734869b24414f3612c93cd25454d169a294fd11094dee26e913aa68b2224449889109ba44ea942c175250a4d12ad2cd4d2b4a5712a95cacf2a55569697795a4a6cf0f049b3937a9aef223c6bb812b22054cb699688829e53225431690c8a98352dca604f8582fa223444a883f1f0a074c12c8f291c9640a2794c88501623ca44445029912a218486086292a313e1644688951c963e1431693c09f0b225441f886121813b9e85482e71dcd43ee99c90fb11254ce699c9194a1f7118c87d888500a6188c6968d2910c23e1423190fb110a014c0429029095635cc89594df0956221c133812724ae058cad8848f21293e1644190a91ed236047c2918929be58c49178887207e06c422481dd27463c12917d22f1ad935e66bc8fb69ae7188c9178d731ada39ec89b502990c2188c6f290c9111e45ec0959378a1f743ec8148f691126118c441869b0c46394c4308d8123123e14a6f94e11d72077481f54e1a9c23ea4b188deea05343ec34d862310c24ce404290291f0a35d46c6942f0f56223c449921d05e60bc49629436a85f4ce431180850d3640a443090fb1f0a50bc9c68887024e082411892ec9b1b188c99c80850d3640a443090fb1f0a35d46c6938d110e049c1048d6f1af94e36311869b205235d49c694369b1b188c6c68893110e118cac19437047e581a7c2c4b11f0a45aaa17c221041e08240e58127286e221a6bed339010a049c6c6916b1afa50bcabb92eca1f742a499c8085112204f4232869b0c46218481491550da643ec1fe8d7d111e12ac6f250fba18a43ec8bd90c8a053477c12c9138aa573d9ca959028a7cb3b7c9f24e11aae62ed4a5296252b8a3844b205355a6aa34ec962944b1c854c960e593249ecf2b3c9ad8f672051480e443816324053dae7348f6aa407221c133803d0892480c9c4908522bd474e8e9951d295a4712761c4a71d8535de6bb94e4a58f4b1c6d39192a38b471499991f523354ce6972933911154c5ea3890a8ab5f0ea4ad75659a1521b447b49659262e57647ba5393ab6e3c449c95195a32a223444187810f261dc28cad19521523e9c9dc8893120a465477f91329f4f22547d3917b0f5644ca77fd195112622240b193b9120a11243c98eff298e1bac3b54eff9dfe220c44984dd111655c4b3193ef267a478c3759216a67b42a4368933d25614ee69dc9195112622240b184492152220c7aa91671baa54ec7cf82571e0e075cadf8ebb268a39a44428f1923ca3c527cfceff21523754a9d888b1f3e4e949f8888e9eab22248ca88932152220c7aa825703ae3c1cadf8ebb268a39a4442856b10ce4c6c2e48e292a1d3d56445860d11064fbc8ca88931112058c2248eff21523d5491d93f1111e48c477f8793232a222c749888327de2224306923b2c16224c224816327e2223c25590a910ce1b44b16870524d238cc98b8813236a405c1768fed069201f4a7f87870ef64e548a892ad05620bd493392e11f664b2c1bb8fbf1c853c1e0eb9195112645b49ea827d2c153e7e91d888aa7e31e4c85486d111260ea48fb93f09d27220c4458689232a224c4448eff0f263a4c44781d125fa3e7c3068f072152219c44981d125fa11243c986d11da239d481290c70c961bac930945ca04b222414090a90956224c0b184490f261b44441962d0e0a49a498b91b5202e409482a82ed069253fc9bb939523e245ca965d0a9110656d496552318dd652e48f1933ca32b220c4438691232a48c43c988932152220c26e93851f4e22548bd87ab252a21748b29379111e15243b8943b1bea359c9c582050256080c77e905d1a7e5212918d231277342a46ea888327de4ee2918d231232a47348548eff112622240ba83a9087e439c43391f7056e075c3c986d12c4e4ba42e4888504fa3d7c89d945ca39b473485488670f261b4495d51cda32a2224449913b111e48c40ba87932152220c43393ef239a459c6ea8f371c82419c7259348a39b220c449913b03ae1e4c85486d1239a07f47a983c1078655fc7224f53a152219c449913b0956075c0ba904f1ea64ba48338349068e2214a2e9369229642f2722d0a910ce224c8bd83c107863df497f8e451c5222128e6d0a9112605d48e6963511094d262e5904f26920f04abfd2ff2afd48c644991952152220c91884dd112a3e9c9f79294a46322249188893232a22240ba8eff0f2642a43688883214e0ea421f91f721ce1c1489d8f9ea14f46544448887214e222477f8793232a220c44988872152223c89d8f9f215e05d436893ef2c1656d478092b1259652e48bd922524ce49447be962d243239149378fd0a14f429c4418893111e44ec7cf90a92ad6220a749c89307521e4c8fb8e92a32b221c44192170dce1ba49f79194a42f1e4c3b55231912642a44418895274a1864918523b9126220cb31923b1f3d3a4e4498e9305d60bb490b83a921521b4444195a125fa3d148da4f019dfe220c9f790a9110e56d4a5c86910f261b444498f9f25963c0493487ad24a2413c7be8e451b463812ab5c8672b6a)))) (q (q (q (ReplayFast.packedGroup 6 0x4a8c9bb4f6da5463db27b1d2a31ec53ce69518f389e8f3d1c44a515ba546456a7bbc7b9112944ee31688949c271eac44a4f25a5463c92a6fc62b112956bead78894ab174dcc8d194b72c6a562a7edd5452a794a8e9518892a4cb38fcab39264aa7b301483d953cabdb35d4af65623a1d6588a951d2a31fb6537c31188611c25537e7ed88850ad6218473a88891116537c89d88909fb72224a6f8fdb08c60b9c7bb888b23ba02dc05c8fd124f13dde7bb90a91ed243ec44395b5224943ee4448dfd1fb53dde7ed888929be3ddc87d888d1c422224a6f8f7721f622347ed959705ce223c1d4927c9c43388444850fb8f262224a6f90fb1c9634746909125112239dc3b55125a8e234baa33d467224943ee7ed88892672021425594df1eee188c87d8887260e3b94a278383212a39240ee80ad1d8654e4a34888f286647f47fe50959fb643ec44393071112058ca6f8fd1212943ee7ed82e71112537c7bb86232bea3f6ca1b91bd21f6014c43095fd0f460214afa920107064084af58ee51cc643ac71f953905623f7c724943d276e15b4070934f2ade388c39e55fd9112537c7bb86232bea3f6ca1b91bd010a43ec255805308c657f47749201070657ac8758e911fc23daaafed5fd070644a46d48d9f06553f6e7ed888b0c462224a6f879322ce22441da876b23ee223ca1f8fdb1e9a22248b38891076a537c3c9876b08b61bac811959d1116188c7cc8d81249e48048fb888f21b63a7c8fd84ab010a3b948fc8e6306ce51447248deea87f2234a288ddb287d459e7ed8f4d111621848b393871baa51c49e98e751fd639042b68e4b11123a7c8fd871d2af22234900955d29453d3644494df110642a48b38f4d28e24c0478e934f2cb2221a7edc8892bea40a47b44fc3a136074444392291e663f0a951d2a31122459c7ed888b22264cb44128d98a65b4a8c4489167213607447ed888b22264cb495188910da21e4c768532da4b644e444391df265a477caf18e970f26366474f908d111a1bac80094db23f615fc7f48e732ac54cb6443888921360744a6f88831d2e4cb484b916524521124a2c888d272e3a7424693829e17222478592012c714b1e4479339094e07441d48f6904ce1104963812d229a421a889c88f0752537c74b91f711113f6e7ed888d254622443c9911328621d4caf75113a12e220aa18cfdb111a50c4442909b03ae4a8c4488259267602c481d95e3212e46fcae89165111e444ca4183a9094e587495993fe9fb750c444292a31122537c7ed8ee72052223c7b483a92142346c3c98d969dcf3b9c4445367a6ce5822773c793286222147e58e6b2bea537c0ba8ee725463a6c37e876aa86350c49a292c111054d164469345095650c40eb94df11124a1412a825b04f205d47b487971fb640a417390f927a2118c78596311e7e45b46fa9095078212347308f1f21c24f7c1849123290e3b5279fd4311ed23f6c8148f0b1112537c0ba8f3f212950c612c94df28625254444543183ae45b4a3d88889b2f0e0c04284ab1a42365caf582eb243e0aac36983670ea650c2b1fc88b2c7e4d8284dd09b23294a8e9518888ab032fbc5da8fb92b02474a951ce9729be07447a692a3289e450c447845b097e0ed437586e728b23e648da888702f2563c446907328861b4ca6f81d11e9a4a8c3c993cd1fb93d36a6f88832276459c6ea905911163d346c05143876a537c8fb8e969fbb188c768925a9cef1bac73b55bdab7a3f728fcc30523f137b61da888f087e37b2abccd972af1514e4089452ac3f587c8a14def86ae1d4c89086d31f65384e4428e131bdd57eea9888672219359631d863d0e793bee44a8efb1ac94f2e07893caa29f453c3a34fc39f86099cafd93fea8bf111ca2f4fe784ce058c7f395daa843219ca108e249be3506c89c8df11cfd578e9128dd520e5348e6918d291a564ffaacec259283d36964428a11261240c2af5c88d1dca57aa991d323111150cea198da52b39570e0eb8895297a21846f254679b4a398a991d3231125402644a94bd10c240227bfc86110ce508444a532f82ea13740eb95f5095622143cb9103265e3cea991c7930ed64c8c7bf92d3110e519c5558aa92b861bac37195e3111e362426e95f52276458475088909b1322546c4917b1efe4c8c37586e32bc6223c0ba92d3110e519c5558aa92b8622548618861259a415c9b6940d253e488441e88851cd23ebc79d4d899b12419c22d889110c21e4c368959e9b133dfc99186eb0dc6578c4478175209e415e26e889520ae189c31494b8abc722341c1933904b22aac55481c32bc636242588e5f087e0adca58803326a2350c6db941706e60754904949ca6474c8cb1a90a8a6473c747b492d321522aa455588870c164c8cae784dd112a3c2441e88391de61dac7b490a9112a1eac6ea86e721b9573e4428f692152220c99187930da21dac37486e72b9e44ec74f90291f9649dc37e8e6b22f645046b4913eab9f3da485488950f56437278ec6eb0f261daa7bfcf7f11061e0474f4f7f95524b4c4438f7f112a3c7469595cf28993c7696988871cb654127bfcf7f2bea22141da94fd11213dfe8b095f5110a13740ba916d1b6240bc375819f1efd45860eb84dd02ea48848b0819f016a02cc78e503f90c240fa7d7caab15521e7c7d74f9388c605d426e95ff1efe0f047c9529f84b2) (ReplayFast.packedGroup 6 0x24148999031110e4b1c6e9503188b656ae0b195aa9ba71374586904b159e425c4fd91a12346220c48291331ba64c245089031296e55cca6084bf2886050c0e882812ca63e749fa91bf174241ec3c98c69185230147ca94c50ea236ec8bc8db91f623a7a8ddc4dd111656d48dd54438da61b44a214dd3910a3f0469c8dd3298e22226e9cdb1110d4fd684b89fb1502221c4418b0d20962b3ca468e59258f3f046d8c88b1b621ba473f51339122137489988870da21e4c7688d6524b546ee26e888b0f263a7c368876b1a5e3fcc756871f237544ce26e888b112244cc44492c702c61b443c989052b56419c3b593f51fe6496a899d13311061e4c26b84db26321dac01e88891ba63f0c24f94249ce73b446b2903ca26731ec448904b03a21374586890518522b3c5da9605212e2e844468bf111122a5c93c84ab180a51c46f1888715063adc91491331ce6558496994c1296e3eec4fc9573233242646fd8f732a2a2244446888722663eec22488670da231ec6148d2f0f5e383c6ab95d522895456a8a8fe9291e4a649524de3911635442ee8d2e9aaf2ed4a528bf11bf64b647b98d571b7634946f18fbd26215586825888d010a1e4c25581d109ae136c01e95552ac23d24375876aaaa331ec448888f18d23eecaa855ab88921e4c8c35177a556535c9e4954522ee540469293112b5631a287dd3c92a8a473c87d5337a79245dc7ab51c1a3824cdc83d8f0eaa9331ac9139549266e4242aa4cbb5244e552476450919b764f247abcc6b111e224463e8f572aa13dce5f88c051ee54be654088871d9e466497c52bda77a3b0c95e52a9911a4ef477292a91c7d447ea698208ab570744ad55623ac462212699d2b50af24462a20ce1b1dc9404e80993c72882088c699540195023b3c84b89faa0174ce45678a8126e6468c9cf94b6a5ab4ce45678a8126e6468c9cf94c0a8cb31a44478793237e41ec602889117de30a499c8acf15024dcc8d18dbb22be12fc5719465273e52dc948957325aa4044a4691992b92402c4fd94011421457e99c8acf1126224422d904f02c62a049b991a31ea22c34446915f296e55cc4488f5111162234449911f02c62a046d18b0d26722b3c84891992b9227ec508868b20ee544a848c893111a41ec5f78c05111e31a46dd92d521322aa484881992a3d457e449889108b6413c0b1939ea0ef222c34d8ff3218d4e7e5408ecf212e27ea73fce7f286d46ee43391baa4b3221c92c9192a13f220c3c9909e9ba7374c1be837f111a425c4414dd38f26374c9cf8dd30f26425cb02888d010a42a436890770dd61daa83bc88d010a42a404189052266112426e888b02c641dc18a91e324160cbc19f931722be1c3cada94b8a73f220c1338079010a01fc4469435273e3ccc3b5539f8892058c905939f032e3bac09395890629374e2248dd3212e5814981888d0956076c0ee84871dd63eac6db8314a607137444593391ba6425c44684ab260611240b195551ab24e049d181271f7e506c92b85dd215251c46975303a60622326acc88d09564fe46ac5381ac0a390c19e83150dd658ca6e9cdd11ba6137444584d709b6220c7d0810f270242ca80ac163088204b4a7784ab202a0abc7e882eb1c0e487c9148da12c0a5224a2f84151b8e449c721545f9fa2517c1c0920928e9517e220816328be0c6c9048dbd1ad65202a44c37d29120c6a75dc163267212ac0ee807d2aaa3aec1d48441025a481415b91d71f553aee99c84ab03ba3ffc435807d2aaa392475d8bf1159e2a0c9b991a3234e058c9698c29111e31a47dd9469110627e47678fab089248a46ae86d1296e44543688449070236d48fd876d1b8a3aac43581630dd652e48f185cb28b9445688a921915c60ac4948920b1c86530c9ad915f1ca638e48d79411061a51f45868ba1142252349b78a83152e3f948ca8c7b1e35475ea6694eca8d34ce41c192a89d57116c1f384bb1d554aa60ee92a9015a01f4255946728d1355e5f894f0aaa3473caa8919ca84b221c1338163007a1124a1252f9a52240429b3d02909ba4d9a7c9c89303ae3e4a8b4d16907424be2af5cd1b1a4257aaaf2cd1d2bca222a804c1d7201146768ce8d5723ad461e8c390e2a4cb43ac9325355a5ca4d5276ecedd1105443648f910ca32b465496f4fe79fce221a6f8cdf1111535766ae888c9ab7491c6ad5325a64a222a6bbcd771ed14f2e9e58882ac3f587c44753cd83964f32a10d42123b9476e8ed8888a8bf135ca2f529fa53e222a951d2a32b994a069519280aa4307449519520a5bb4b9496e4f839f0654caa95d3392a554cfe99f9532a1ef4b9487b5409a5ca502277dc2eb284d35263688ef91baa4a546a48efb0dce453a8cfca1101b2283a7edcfdb233d46768ce8f4ea1f754f48cf5621952e222499c9620a4f32a5c4449339159e39e2972d2e52329412e82591949b9b42a47dd8f68a33b46749518dccab5f4a8cad7519fa546467a81fd03f112947764308894a9af4a8ca6b5079a54641e2988d2a3262136e69518db8a54b4a8c95252d5a5464b52a78d2a329e13c6e9518f1aa52b4a5444a51ada54646b26abd2a31aad560eac18894a217442c44a5439a54650e2af7d5ef11294bf695192fc9fff4a8c7ff51b7a54646daa06d40d11293d769518f5ca9b7536c44a5157a546455a93fd2a324fd358e9518d62a6ef)) (q (ReplayFast.packedGroup 6 0x425c4fd8ecf296e44f4ab991bf17424dbcb088dbb239e4674adb94bb279256b49fa8d4c9ef33da44478893087e371c17582ad2bd60ea48838f791b7a46da7bcc4db04ca3de46e38f691126223c21f83a9055a441caf582eb236e46fc1898dab1ed2224c84d888f094e0ea46bb803927f2390a8dbd1bf20c5371e4478f6911260ea4253843f117a09941368dc7236e34947b4909b236e425c63d888f11260ea42538d77110a549c774962a9b8f2234718838326f20adca598349024a44a471f8eeb1b8e593c019831d1b6e36f444f84db1db53496a7e8890abbb222c44991bd111158ae4fd8f69110a4c2484d826704b22c345088ec7150231ec447889307522b3cb1588892402577472d8edf23023b5c57191331f6157767b48259237e2e846358c29180a41ec586909b159e099c5409373234627ec76794b72ae644f48f094c51b762ed4aee888f112610fc1d488bd244e56b49e48d252c323ee48694d25985234949d89580ac573da412c82671116224c44391bd1111549e7b48259161a426c567826715024dcc8d189fb1d9e52dcab9913d110a4c245088ec723c2223c449952705ce46fcb155527911e224c21f83a90566441c6d58f692a4e46fc8315527976a57744478893087e34ac69395272a020ea47b48c6b18520bb4b0c8bef238237ec8df8dbb2b5a2e848e78fdaa36f223c44983a9087e46dca9f83f929662234823889327ae477a823d0971ed2426c44788930752129c6bb843f236e54fc1fc9047256e52cc5f7888d29e6221477494d51cfa2f228dbc4db097646daa9fd53f2a8a3da41bf888f112610fc1d488bd094e22347189379056e0d24092912924923bac6db8e1caa8b55147b4953f06fe426c44788930752129c6bb843f117a504c5f7902726f24f64092909727f64ec47728ded06d65562aa2c89308b62222a09cf69111e09b413294132a7e55149f6837f2afa224c21f83a904ce221c84b89fb265242ac6d18ea3206e0be469c8ff4a1573da412c941eaa8b3da4abe909b111e224c1d484a71aee10fca79904727b2477caa2553f9ed2426c132826d2826223c44983a9094e35dc21f953f215652cca799047111a2fbc95b91df110a3ba4aa2d09729ab3da412c82671116224c44389fb29aa3fd48de88889feb31ac6148f6904b22c3484d8acf04ce2a049b991a314223b14a5b9573227a3b1c8f08ba11a9a3fd46dd8bb525b2551478893c92a7a434a8efc88f1ed209644458893075210fc8ef869b0f3a42944498da3230d591e54b931f110e2a0cb2352f9a5f24ce444452f9959e4be2946cacf251a476c96c94e3267d4a564fd8fb4ac8f222454b92d32c8d3f6e96c93c91fb558ae21f962a9e533ca4a3892949e533be43c98f291a9135869e4953d21a731ac44790d31ac2460c8ce563b911e0ea4b1d940327d136561e088911a3634846ca8b0d180a42a484d8acf1a3e41ec6ad926d1b1e464c540912126e63b949cf91a317de5304b088a971122116c4458b0d2be651927b1d61128c936563698d951ec621ac8aa5193a4da0f0417588872326221cadd93269b1f0f046c782eb237a3e4c4454d8f9fde221a936c3c105d6347c93682ad1b1e223c7e284631c9a075c7f8888a9c9b39348de888b28f61374afa817526ce508499a8885220615ac3cb94291c2a3cea726cfc507823fbc4434fc5855a223c154902911163f14156888f1a3e40a41758d1b1c9a46e48dd8db1112222149159339159e2a049b991a326120ab44479029161a2ed41558bef18d2393483d9097286a30a44fd8ba11d9e52dca609573237636c463e8a111d8e4b64a49964b1b7630149884fc5a452221c7e281271c8601fc01e8267212e1e4c98c877120da4f2a8dcc2eb0782488c17e8bc9176a0c2c5d0930f237252fc6c78f63055a223c8148b0d05562fbc63482a920f630a48059573294a57149be8dbb27262c348059573185241ec99c8acf097e3014a008ae31b72396c9f25393aaa24f2460292aaaa67222c7f98b0d159e2a049b991a31d9e52dcab98bb51d8e592c3bf877924b61a7434a8a971d4a550c8e7953327264672b1fc085070607740ed8eeb11d24804aae8ee5055637bc1b3529b89564a6aad6d07b2b59524e6a6937ca38330148e04ff5a0f64df29bfc0f1021642cab0cc88f056e0e0c04284ab2c323b94ab3937f1ec940b6042838301a94f2e69990b2a1e7221c09390f29f2b223c8768f68ac773da4b1d888ea0771b443c9909f20761d4c7ca504ba0b651c4449904b111e0ea484b84a703a235dc21f909f26323a7c3be93991d2e392c2ee86eb2796223c21f90eb055a509c8168ff4a7974f2ca4984a703a2427c87b963ea927524c7fa505ba9fa22127fbc8931116072c7fb947b11113ec682581d1213e22443688fb111221b4483d909f20b6301482581d10f26516ca918ba12a4230a49e68b0d1da2129cafb93ad1e7256bc8fb88671d8601e425e91730692352ca7f92bb25aa402c3a98bef13f6404cab9961118f62244602904b176a58d410a888514224b0c9848ec7291e4a92768c8910da2074484f8793279a51ec44792251da23e54a388d652bf61d2c3a7924b218e204ca294fb1910e48a413393e902c648bcafd505ba7c605c4447905b209e419c98995fbabf62242b29cdbb1ba74aac9e49550a58f3904a5c8e80a79b13749e6503189ba) (ReplayFast.packedGroup 6 0x224c1d490a90882410c444816306920d1c9fc955d24a6356c735922f2291438e70c8fab06fa0bdc1b9920921c534666d8888d2136020c2538d191dca447a9decdb1111a426c0419259025a129c13393bd0062082477292bca4b3426c09684a724b247ec819902b2436426c92c9033205647ec0968db111262234253878520be3bf490983472009486e441826724364462819d03324b247ec6d8889308820ea444682b529da36ac6d68d9d26a2220a819d25923f636c44498441025a22240b183a9111a482c0cb8267110642a43c282b72066481c90c86eb1dd61e4c368912b201a372c8c352bda57a534a92cc7930ee136c684f888921da36c43c9876a9b6349e484d8acf1b622c3454b925914224c7c444888b112646f4a608bb5075252dcab9888526125794a0a8c290dd61b8c37386e917425294700889118fa116c602907b212e27eca6394fb1d8e2a048fb92d9298a0f1c8328ae32a86396c97991ad2a3a54da8fbc8891b62222c44991bd29060ea484d84a70dc61b9c37491f71c0222447619259110a580c63e920109ae2e843759279159e2c3454b8a11263e53045da93092bca5054ad888bd04ca4a945f78383056e52c477296512c7e0f646de8db72c8956c6444909b1b62224cb019259110a48041d48b0d159e49e454b8a11263e52dc98484a72b6238fc602926d20f6425c1ec89fb07fa41e44499259110a222484d963f28d941e6ac98bef2c4a3b1c93c909b159e2a5c98f94c1176a52dcab995e518524b64a62907922ee550aa8ed51d2a024642952ca8121362b3c93c8a9714224c7ca5b9573294a57946148c0520f6425cb0889fb1d8e4b64a6492a520f237aca82957a9c035794a388e009b63496444288892bea224a92cc8930f3a222492c84dd0ed61b9c6d890eca4b30ea444491f71d2d3e4e7c9888a9d93301476451c3a3863dca954d09b111a57ac1c192a8a99b09f49ea54fba9f6220a7dbd129024a3edca6683d8aa172c3c8b68b0c9d933b24a8592aaaa3354646ef8db0a48f112492381631dd651e27f3c88724163f9a761c2b307f60f62af2d09b2bca221c447889307523da47619258abcb5794b1a8f31111a3da4af288931112516c44591bf174246f45da8b0d20f630145f7941f18d6426c5678c29110a28449849201245a58ec8d18a812b163b14ab994c1294a58446dd8ed71e62223444488931ed25794a2d904b11153b5e5719291212e27eca548ed7251a56946b0545babea58d444255e59e6222344448891112657948de845b076a1e4ca2d8ba11ea2425c4fd95ab21362b3c8d091a3161a2ed4446907b180a2fbc6358c2915023b3ca5b94c12ae65844a528dbb1eae4f249558d4d2b8a4bbc9fa55e5911e224c7b4888b09ba05d4af291689ac356b46b04f31911e224c1d49379024a0adc21f9107094e3cc47b48383010a507ca598d1b05da00cc70d831d2a1a36acb1154b3912652cc7ae84db111e426c1d49379024a0adc21f9107094e3cc47b483832a460214a0f8ee51eca36b48988d1f03ba4994af6888520b600e496093ed223144c67b48383010a223c44983a926f204947728f6529660adc71f91310da61d4c7d94f5d911e224c1d49379024a3da41c180851eba223c4498d172c9e57a27aecee51eba3d9468f82eb1bdd46465679505232152ce4478f691c62426c7b48085283e223ca598487299e508ca2054b386920d1c4478893075252cc0ed955d2c9e4fcaa59c88f1ed2426c042941f299e510484188930752129c21f8e31070652cc15b83491dca44a47bd8eeb006653349cd831ca883224c7b4888f087e5104718541f9ed2099c4438259283e52f4a1b8885111207bc449888f094e380c900955ca5e72b3c979934329ed507e7b482591116224ca0f82e71b8e02f405f909b111e0ea42538d77087e099c443915b1dc2456ca0f8f6904b2222c4498267111e221c23c8e31237a2222770cfff27f23b8418e82b7111a46f4444515b9ed2224ca0f82e71b8e02f405f888f087e0ea4132826d094e456c98a8f6904b2507c13395dd110d4c5644695eb26f20adca598125063a3704a1c93151a6a10daa0fcf691b8e02f405f888f1126507c4488f9720b643ac449843f05d60ab4a2a8312a1d743ac725889128e24e6282dd05b11213e5e447843f07523da444695eb1c624de415b8349024a1b4471f8eeb21d634d46d7831d110a478c3718f96a83f3da412c8793111e224c21f876b0dd6507c6d194791111371e4478893087e0ea42538dc705d60ab47bc915b266255b4af953319ed209644498dc705d6223c156843f0752426c7bc95eb266246fca248a2317422ed483d8d211a3649fc5f784a722b621ac6028e0303ee35dc1338a8126e62b3c8d18ed3110e2c3445e8c6b1852224463d90971a4a562c7f58e7513f62844a54957328c61d443a9856d1d9e3b1c708961122ba4b64ad68dbb291e4f1c87d53319ed2223c44983a9094e371caf58f79087e0ab4883915b1b820bac132826d237e418c98a95f29ef3223c7b48893087e0ea46e382ad220e129caf582eb04ca09b426d8f791ffe44c46e083df1b423aa499891bf20c53aa626d91331d513de67b4909b1b8e57ac83d834717de301412c889309b6223c2538e0303ee2bdc21f83a9055a441c567826715024dcc8d18b0d04ca09b46358c291ef237441fc8f9118f6))) (q (q (ReplayFast.packedGroup 6 0x479e8f391d12bca43fc85488872b6a1e4ca3894b90ed547468f3888323a246145d051d1a1362b3c93c8a9714224c7c89e94b72ae622248f388930892221444190a91bfa47445da95fb02c627e46968d27253257946958d372a0239548c78bf124b231a461494a5203e49646348c29231e426c5679279152e4c7c89e94b72ae622246fe91d12a022fc45da94a52b8a3dcc6dd888d056242a4255889305d65574923834900fa48647ff8fab06fa0e046e18c051d56374a923d09b159e49e454b931f296e55cc4448dfd176a529489e91d125a657946958d271a6e54048c78bf1112649646348c291fa2491c7758c7b248653c457192d9252254a280fd1e328f254c463d85c929e2407c96c9593232e4044b235529a91a5424a9455fb91260bb4449888902c642a422491e30da257946fe94792bf5479e8f3888511262224900906720fd3e068c788931112480495451e7910a224c444846320fe05e48f3507fa31e223404284ab21fe2224af2907f07060ac489483711b3e36b47d986d111223e04862507fa31e223404284ab0706519a75dd18f111a0d2444988891d76221a785d18f111a224caf58f0a9ac7463c44684ab11263b946b1518fa31e221483f9635112141fe83f8893076a463c44288891a72531ca8c8886a0ff43fc83f91bf17422ed484d8acf24f22a5c8c78a0f263e52dc44983b511121e4c442937b161a55cca5294c108b6496461491b5209e058c0bc888728e61bac75e94fd0ad61bdc3798d950e7a2f2ca1c886b2382457aa39d18f28e622128c7d18f0dd61e4c3b5518fa31e221c83f909f11262224afa8b0d24b25794911939f20624b54927922523754e7e9cf8ddf1bba34ba9cfd0ff20fe46fc5d08bb5213e224c44495f5161a426c5679279231e4e7ca5b9573294a530457192231502221c984879324b231a454b95e5185246ec63e941921fe463c44392232376376c2ee8c7d21fe41fc8df8ba1176a427c44988892bea2c3484d8acf24f2463c9cf94b72ae65294a608ae32446221c984879324b231a454b95e5185234bc725861f20f6425c7c987712a3240f496c87790efe53ec34a869d25e63a948e18dbb239e4674adb94bb2b5a4f22a0ccd2f283218842b490b113f6466497c92d925e6470c6dd924f0ed61dc4a8c872f14222fbca99524f9112493c83dd0ff11260ed4443907f213e2224afa8b0d20f6496454b8c051ec6224c84f8889240258fa7b1cbef1ec558feb1f927ea37743fc449888908b60ed43c992592bca1b44ada886723764934b04961f28d64b1ca0e5223a31e221c44988892bca22448dd922321fe579444892252b6a219c449909f111248043c9917b1fa2541c724941d24964b1a911d223089651c487f907f237e2e845da909f11262224afa8b0d21362b3c93c8fb1273e52dcab994a52bca224491288872b6a5304a2b8ae30da22a04984879324b231a454b8c29249652e47208d932a9a3a044fd923723324be4b0692d929364bcc50891c32a8636ecaa893c925ae568a7d8d07f11222a0484f8893111257d458691bf24022e849878bb520f64964634909b159e30a40e89133050230147d8958b1fa255cc03c934d01223f8c9b794a517de11fc81d96112c1e523cb29518f912622240b1907f089251e444891e32bca1b44afd507fa1fe222444991bd1bfa221a7c9c893110e1374586909b2a322844763909713f5546644984dd1e265462b29d5c52ca543fe44588892bca43fc814889305ce3e4a87fd0ff213e223287fc88b26462c3c93c8a971112426c56790ff20fe224c26e846305ce463c44189f91f6a52dc89e9573293249dc7a895ff15020f0497f9199110a283c84c934b23c24dc484f888518f63734441925918d230a45f88f1b17421b8ca30518fa1fe224c444888b02ea13740eb95f5231e4884442937710d64554849873b0e0242ba87fd5e52052222a92cc8892bca224c92c888b21fe40a292cd5e524b2221c88690a92b6a1e4ca3894b90ed544368868db1111a224c1d48889087e0adc1c195eb0f264864afc9067230d44366d8888d2136021488688930752129c21f82b720420b9c1c18e1925b63edc772510d9112224c0bc910d07524daa886d10d11260bb4444817908b63c82886c89305da10fcaf2888902f2224436891e3221a54c2833c8892bca419c22d93132bf5496692c80351a3249646d888930882426c44483a9111a129cb0283471dca5574895961711060adc01d94ed1c8636aca65834f1e3a4614a9654cb9b62224c1d48441213622342539605068e557477282b729da3464444912b24b200ec72184131b5a103c1a4812d2996360c894826906fa0bdc44f920909b64caab02cd1924b236c444984410752223444482b7007653b4b028db11c62220c44983a90882223415b94ed2502222c68c812d1112058ca5e81dd03b65574775921f1b42482c87491390d3622148719014ac0b58146d888930752110444682b729da129c7928dc11eda496468c803b27d62224175921f1b423fbc7545605ac0a0bdc90c8eb11c7e36b46e456059b62224c1d48441111a0adca7684a71e4a37047b684d71c62220c940812d1112058cb029489262e53ac6f194ef2411438e98b8de29a3349646d88893088204b44448163075222342538083056e00d468c826904c6438c92c93bd006a426c0968db1111a) (ReplayFast.packedGroup 6 0x34a4ada947129721e4c3b553a1a31e22349d08892a11f224c444845b231e223484793a1a742563a694cd29112242a48c7909b1126222422d90f3111a12ac8599201204256746d195eb027a3d6c6bc93beabd7224c44883b521e642a48c7909b2bd634a4859959d1b46222422d904f09b6530c5679279152e4b2c9718f8115024dcc77194b726b657d4586948d227a47844468c0521ca548c1c1808518fa2fc4af28c291c863ba401c80492ba62b8c88890ff215256742ee8d2f1d3e58cc7f9857d1d5944464fd9111276246640a0935d2a9e4efc06e91811d2a2844aaf96111d7e53247c194d6ab3b463c84d88931112480481095f5111a0e0c04292cb2b3a3544836929b1e4542ce69490a9231e426c4468383010a43cc96590ff110a42cc34d8eb9256a224487f90f3110a22242ef8f511f8239fa95ad59d2536390c95a80391a7a462ca0d4d29a1e634a444890a9231e426caf5889311121e4c92d92012ace34746a793f91cee1daa6a7cd29112242a48c7909b2bd6496c449888908b64804ab3817102824efc8109523111a0e0c04284ab1f56353c6b9836b04ca59146df90c50da63ecaab3d18f111a3b94ab3525b910a43fc34d90a924b643fc85990a90af23a7a92dd25b231e57ac4468383010a4b2c25590ff22da09649aa525ba4b63c4c30f8d2ea1e74b2c8c7888d21fe224c444888702c643cc44388930892426c8c7888d1112588456792791d6e52dca61935b235e058c5418bf124b231a46148d33299a2c34a4691e11fca501460296111b764c741a493f91bfa419c80b531da31e223484d8083263a2a5c7c089f92332533458686d110ce224c22487931112058c96984ab17e22b3c6148d5d1f5607440ee81db06ee2b8c775873f2a9e15ac8c08a112abe3afca648ec9279251e4aa84fe5910e3e044498449111248a40b192cb2bca390c7f2912b1d763bac98b91e32a62172c6974d33ac6a2212879d0a9010a099c1c18f81007a43cc8598d331d3d533687f88931112075c26e916d2999351e4448dfd110d554692c9550a9874b2c4498889298648a487f909b2596530c6a3937f231e22340428fe72c4249e47ce8ae329ce54ac8d78e4f26a64b8caf292c927ba3b04a848f411dbe2bdc5f8889324b231a454b8889159e30a4925889118fa0ed4602932f161a0e0caf58039239e224c44495e50d721c44371955b223207ac0fb924522223a9c44251cf97424dbcb088dbb239e4674adb94bb27924aac6a696252c9258f454092f92b9227eca858a10a49751c4af290ff2b6a4b2c76f924b1bb21eb435993b2a497579487f95b525963b7c6a3924b1c82391c7e886c910ce463c446808506923a2c78b87409fa343fc44992cb2986393c44495091a8e463c4468fd1265e4dfc04283831a7a506a986c46320cd3c5e8c7888d09561d5c7d54e8b83ba463c446856d0ad63a2c4424d478f26351c44988892596530c91490a91dbe1b244338af91e2e1cf431a925a9a8f43fc44988892596530c0eb84dd22da351c231930d236a43fc3c9916d25963b7c85486c910ce530c7279509231e2234255943ca36b46d46b14d47a05257927f3d2cb2986224c44495e524523f9c26e81751a8e40a27f3cfe71106224c44492cb298648a422592ef08c60b9c7518d50a5df2c34b10927921363e7457194e72a5646bcaf2889311124b2ca618fe7245220345d0936f110627e476095091e824bbc8c78bf124b231a454b8c292c4a569ca858f7320ea28446dd919723b630146dc543d869201f4a1e8fa51f553f9e87f88930896588493c8f9d15c6539ca9591af1d8254247a092cb29864bbc9a9918f111a2fc492c8c69152e2224af28c29010a4dfc7f3880d17420e0c01c936f1f922ed4a5295c51ee636ec8c58b0d1f4243fc84d92cb29864dfc01c918b161a49646348c29231e588493c8f9d15c6539ca9591af26de4bbc5f88bb5294a57147b98dbb1d8254247a08893152e222456795a72a1648049548a1115024c7cae49011180a36e27d0c9fb1f424be46028db8ab4f2214a85cf131bc5462e8c7888d21fe45b412c902caa5749e47ce8ae329ce2224ab9952b23162c34a8595a7111243fc449918f2596530c4468a9726fe57d4a048259141e57245408a83030e40b2ad3c89309ba075c54b888921362b3c4fc95a7233209f49ea8a80a5974b2c5868e5523f6224c26e918f111a12ac951879325962c3444984dd231e22344448349068e39c444488932bca4b2c586918f111a0d2481484632a1639548fd817509ba075c25586d110ce58d473a8feb110a15b41b8827d1f96014c95790bb0562413c80b912904a634c46bf838f071a4f7c23f844503f23cb2738c8911cee1daa951d2a311221b447388fb29cab579487f8e5521524b2c58681d72a16224c26e888925ba09f49ea88872b6a1e4c98b94b90ee94b7672a90a92c6a221272ac88921fe224c9658b0d02ea13740eb8e55231e2234255808522da57d496e902f279a2214a16918d0ad64b3c8f98f7f22de194a8f9d0ff1fe61db27bfc88525962c3472a90ff112622248c6856b1efe4b3c8f952cba31e223496580850956519c8f392cb231e223404296350706224c44883b5231e22341a38889069257e425582b120b244a423c8d9f2515519e1c19466a597479cb1a90a8a85743fc85493172bca56d4a1592cb1ed1)) (q (ReplayFast.packedGroup 6 0x5d4444530fa61e42a48b28f4b03aa4a7c444530fa61e52f486688931e964774a5e81d32b1a4fca987d0a922ca4a7c44450b79e96224c85b92e5261e35d44488f431aee3ddc80450b7a1523d2c98788931e86223c85b908b240222226bacd7511264bd48bd83a12352223a97ad30f1126459497a8f27111142de85492e504b2075485b4d759aea223c8b288931e4e22226bac88d1aea224c8b28f27111135d68548f4b25ca4c3c12c80850256224c6ba91dd281a4de285bc0791ae94c3e44990a9261e3d2c05890b7286a34ac21f9165111205d413e929f2a6a0bac15695c320c636ac77490a91e96096485a95d11db934ae44791651e4e22227a1d16511123c9e8548f4b016205d413e8f26a86b50d498750b79112480485451079e8e3792ae1cf4b23ba570ca069106a61f224c98790a91e9602c412c91652b8642dc13e8888a61f42a47a5930f111a021405882591e8642a44468383111e12c4042889323ba34ac9538feb11213d0e7748f4320893c9e8548f4b04b2570c793530f911242a45d0930f22ca2c3c5718f4b25ca2b3c9919291152e39e4a73957326de30a44468383010a224c5f880b123ba05d413e9201253e54d4a5e95c3281a0aac17590c1111e4de47449001296210fc9a881ed253230146af93c506ee355457b961122164224a4687a31a9a57bc9559336a64742a48b2888d0706224c7a580b123ba4c8c54a817504fa480494f9535297a570ca0682ab05d643044478fd7200210fc9a88a81278a0ddc762910b14214c8e854888d016209649918ee3205a42a444682b107060214449825926463b8c98f9373150205a401e8449242203546d782eb233e54d2816d3731dd22a0401e902c9e97222c8b2d16511113dde7bb8f4aa2cb4594966888ea2cb224c8b290a911263cbc88791ed087e34ac1598891220e43cc85f8dd4a2cb45948c491dd1e5e43247bb8f4aa31342a4614918923ba3cbc99c91751126443c8f690ed087e2b3c448845b28ee3c84a37936515023604ac192b7161a4dcc4fd8a112952369472c8ec72346577c89e8f6723c22a5caa1955f244e30147b98c171832501494c875b22f248a4aa45227aabe489ca6491bd17e13dce95593371ee646f4a625189a31244eca6f93c0a45342a421f9229237a0cccac894af111946268c4888f213637928c4d0a921da462444983a1087e36b422d879322ca510c9b28fdc9b5b42a4449918908b636b4435938f200243243c992bf22f6223c7ca92f5087e390c854933923124e3c80092bf111e224c21f8f9510d643248bd845b22ca4ebc89b82171a45390e721803922ca445c8c393af1b0244dc8469241284e41349cd51899122462444890f32152223c95c8893087e223415b8383221e511c9a8910722ca3be4744879321193be677c92f11fd536b685488931b5a224c22d81431a56462485492bf21fa366c8bd8383203a22326d6c891217e4624447843f056643cc9a8910f1b5a441a85fd0a9070643cc4464d9ba15243f46cd917b203a42fc80094db225236b46cf91009a5734ac693888f05663f526eacdad26a1564685482b72b2243b2854d0a91baa3da47098e970dce4372879d0f31e513be68798ef89fbb43cc7ee88949f0b43cc7c2503fa1e640fa8eed0f323b93d2e8798f4aab0743ccac14de5a1e63792885d0f32215426e87991dca1bb43cc86e55efa1e657ba8c4d0f323114076879901ca81b43cca0652cda1e64b328f6d0f323d9536e87994daa19343cc86450c1a1e643028d4d0f323513d1e8798f469eef43cc7bb4f2fa1e63cba89dd0f32275384e8798e12a31f43cc86450bfa1e642faa6fd4df21e743cc8c7888d11262a5c84d8acf1d4e3af47ff834928e23af4753879321fe224c4449635215257d46a3876b1fe650daa38ca11263e4a44571947124193ffe4448ea71d7a014c8798893152e426c5678fff1422423c36888671d7a43cc4498a971112426c5678eb71d7a3a9c4448f0b1e1a50ac6fe4eb795c64a4475b8fb513f627e4afa94f91bc5423e44890a9211e57d46a38ae31e26378c94a92909fff22247538ebd00a6224c23190f32136463c44684ab152e2b3c98f929115c607447858fff21ea221c54095c89d7b3a9c87f87931d7a1bfc3b54ea78f263a9c879918f111a43fc4498a971112579484d8acf2a1622145078ebd0d364c7c9488ae303a258bc1a496352052224485483b525fa12fc1c1944327f239cc7e08df11242480ab17d18f111a224c84d90f3159e2a5ca858a0f263e4a4457181d1110a15ac2558fff2c5e21ac73a8890aa1743cc4498a971112426c567950b2596463c44688931112426c0e8913306920d1c98695f928e222441da92fd028641949fc93a8a267463c44690ff1126426c0e884ab2bca3ffcb17886b042a224489986d122ae45ec7be8e8d00fa382c75d8fab2aaa2a04ae48a1128fa220a746d18f111a12ac8ab889303a23ffc10d888905024c34746550b95c64a4475b8fb5263e27ec4fc8a112bea542aa38d4712612392c6975309a31e2234b1a93091422224c84d9471068e22241a495f9261a0a0487995e5159e3b949d08e472402013491e89f91ada3df483a9592ab9343cc54b909b159e5724aa04ea79d4e3dec984ca11110a43cc84d8acf110627ec9844dfd9bfa221a984d3092b254c36449930d111143ce87f95e521e6) (q (ReplayFast.packedGroup 3 0x459499d888526ca1e5c3b5536591264d94a45889108b62222a45d48b216e42a48b2888b23ba4b947c2888f27c62222972c6e322ca477444693650dd6222485b90a911164b940e58259264a544423084551fa613647fb888f1df656f405d9082a3bb42dc854916511161bac8ee86e30dd21b9c883903f1e8e0e0c4479001231e43dca41917b27894d9637486e726ca441c4475365a16e42a48b288930dd6222c12c948326ca0eb41d58fd3264a2222883d1dd220d42de4498889216e22147a591dd0f3a1dac37586e90dce3d1c6f2918f111e45ec21f936508b658d444850b7a16e400444991dd1e86223c9878f4b1126) (ReplayFast.packedGroup 0 0x44990a9216e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008848000008040000400000000000000044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008848000008040000400000000000000044020000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008848000008040000400000000000000044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 154, 174, 183, 207, 210, 215, 219, 234, 250] 0x400040008848000008040000400000000000000044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
    exact (j11.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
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
    exact (j10.mp hpred)
