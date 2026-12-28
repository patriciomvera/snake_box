import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x102159) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c436831) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x87)) (.fork (leaf 0x16e2bc53827) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x118a2f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2744681d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3b85f) (leaf 0x106605262))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e29c4782f) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xca18c22825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1942a835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19231c62889)) (.fork (leaf 0xf61ac2582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422744c821) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762dc598a3) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe61ac32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10e195) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de33c4784f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22e454889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a432849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x114a27)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b859) (leaf 0x130830))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xea1941a825)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc3382f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x15a29451825) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e27c4780f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x17e2dc53837) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722d454839)) (.fork (leaf 0x10815f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de39c638a7)) (.fork (leaf 0x13a2644a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de3446784f)) (.fork (leaf 0xf61cc31853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x6a054)) (.fork (leaf 0x15229c52889) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c632c61883)) (.fork (leaf 0xe21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1de3ac5786f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c4c859)) (.fork (leaf 0x14624c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca1b432845) (leaf 0x120890))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62744d893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1101d1)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c62ac51883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1a2334648c5)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1cc32835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1322240c809)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61b435863) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f899) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x134838))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x10e1b1) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17a2744d895) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d636c6584b)) (.fork (leaf 0x1de1bc3582f) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1da39471865)) (.fork (leaf 0x12223c46889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb155b2b4)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f22e45b839)) (.fork (leaf 0xc217c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a625449883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61dc39833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x5702e)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0xf21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x20220438861) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219422825) (leaf 0xc758730c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239454869)) (.fork (leaf 0x17627c4e89b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234466891)) (.fork (leaf 0xf21dc39837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c629451883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619431823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d439855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b45588b) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21e434865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023c4768d1)) (.fork (leaf 0x14227c4e891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13623c45883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1422744c895)) (.fork (leaf 0x1622b454831) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce1dc34867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10c145) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2c45782f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da3ac728e3)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x17a2ec5989b)) (.fork (leaf 0xd619c32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x79072)) (.fork (leaf 0x1722a452889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1762744d81b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b6354698c3)) (.fork (leaf 0x104177) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21bc35867) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1a233c668cb)) (.fork (leaf 0x1722dc59897) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe61ac31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c64869)) (.fork (leaf 0x1722644b889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d432835) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62b45588b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d61b43582b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844f891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19a2744688b) (leaf 0x110619430))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762d4598a3) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17a2844e895) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021f43d83d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2bc5388f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3346288d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x20238460881)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1da39452865)) (.fork (leaf 0x16224446889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb355f2bc)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742a81d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13625449883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61dc3a873) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x4f01e)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3ac738af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23646b899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x107607262))) (.fork (.fork (leaf 0xd212423809) (leaf 0xea1942a845)) (.fork (leaf 0x1de2fc5788f) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xea1b434865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2744d893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c234466891)) (.fork (leaf 0x1ea1d432835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12781e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14e29451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2744680d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619431823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d21c434865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba3546689d)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c4568a9) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xce595242))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d81b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e434859) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x102145) (leaf 0xde19c17827)) (.fork (leaf 0x17e2c45788f) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x10ea1b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ce38c51863)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842f859) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee39c53867)) (.fork (leaf 0x1aa2744a893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61cc29833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x72064)) (.fork (leaf 0x1722a453889) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21c434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ba36c6989b)) (.fork (leaf 0x18628c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xf61cc35863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1d432825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62744d88b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b43282d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1be35c678c7)) (.fork (leaf 0x1ea2e45a835) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1c61cc33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225c4a889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e2344678cd)) (.fork (leaf 0xea1cc2a835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x19222424809)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4c821) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x19a2444688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13a26c4681d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1b235c69897)) (.fork (leaf 0x102a03) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3446688d)) (.fork (leaf 0xde19c2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023e470881)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ca38c62865)) (.fork (leaf 0x16224447889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb255d2b8)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822e45a899)) (.fork (leaf 0x1be17c2781f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x1de3a473867)) (.fork (leaf 0x1a626c49883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be3446788f)) (.fork (leaf 0xee1cc31833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x5d03a)) (.fork (leaf 0x1161a7) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a631c61883)) (.fork (leaf 0xd219c32829) (leaf 0x124898))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de3ac678af)) (.fork (leaf 0x14227c4d897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646b899)) (.fork (leaf 0x14622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb214424809) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1a432825) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13e2744d81b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43582d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2444788b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2d459835) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xd619c31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b45582b) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f89d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19623c45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b448831) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xce18c23827) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1ec3983b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc4782f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ca2b452825) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d2394718c5)) (.fork (leaf 0x10d18f) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc738e3)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x17e2ec5983b)) (.fork (leaf 0xce19431843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744a815) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1de33c6384f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x610a212422843084)) (.fork (leaf 0x1722c454889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121812))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b635c698c3)) (.fork (leaf 0x108177) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21bc3582f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13683c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd219431845) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d432855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1151c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2744888d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x123896))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021fc3d85f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x107147) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x85)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16228448889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb4561234)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1722dc54839)) (.fork (leaf 0xc21742a81d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x4e01c)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023045f8b1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc5382f) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca19431825) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22844c889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233464851)) (.fork (leaf 0x1ea1d432855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc5582b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227448821) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15a2744680d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762dc59893) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619431843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16e27c4c897) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ca33462845)) (.fork (leaf 0xe21a432829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1161ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc48831) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43b839) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc5382f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4780f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1be36c6b8d3)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f22e45a899)) (.fork (leaf 0x10aa13) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de39c63867)) (.fork (leaf 0x16a2744a893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a233c4784f)) (.fork (leaf 0xf61cc31833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x6b056)) (.fork (leaf 0x1622a453889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c634c61883)) (.fork (leaf 0xe21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e26c4781f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c698cb)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca1b432825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1762744d88b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1b43582d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e27c4888f) (leaf 0x114621440))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2e45a835) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe619c31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ea1d439865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x15222414809)) (.fork (leaf 0x1762b45588b) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf61b43582b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xee19c23827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ba2744d895) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf61cc3583b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea39471865)) (.fork (leaf 0x14224447889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb1d5c2b6)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfe17c2781f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16626c49883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1a233c6388f)) (.fork (leaf 0xee1cc31853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x5b036)) (.fork (leaf 0x1131a7) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c631461883)) (.fork (leaf 0xd219c32849) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c64859)) (.fork (leaf 0x12622c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822f45689d)) (.fork (leaf 0x1ca1a432845) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e234466851)) (.fork (leaf 0xfe1dc39867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b234464889)) (.fork (leaf 0xe21b435865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15629c51883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d639c728e3)) (.fork (leaf 0x10e18d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62ec59893) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe61ac33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21d439835) (leaf 0x12d82a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14620c11803)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21a432849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844f89d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15623c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c456891) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce1a433827) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1ec3986b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac71863)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de3ac738e3)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe619c32863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1e61cc31833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22a452889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15224444809) (leaf 0x133836))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17627c4d893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635469893)) (.fork (leaf 0x106a0b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7a0d416825)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x128820))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d639c718c3)) (.fork (leaf 0x13e23c4580f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17e2e45b897) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xea1a432863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c54869)) (.fork (leaf 0x1422644a889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d42a835) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762d459893) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x123816))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105603262))) (.fork (.fork (leaf 0x101147) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2fc578a7) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3746688d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ca31452865)) (.fork (leaf 0x1a224446889) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11a804)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625449883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61dc39853) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x5602c)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x18e31461883)) (.fork (leaf 0xe21a433865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646b859)) (.fork (leaf 0x2022043f861) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa212422809) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x17a2ec5683d)) (.fork (leaf 0xda1a432825) (leaf 0xc758723e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d88b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234466851)) (.fork (leaf 0xf21dc39867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xea1541a815)) (.fork (leaf 0x1d62bc5582b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16629451883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x116a2b)) (.fork (leaf 0x19a2b44680d) (leaf 0x13583a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1762dc59833) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619431843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc568ab) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x10f1c5)) (.fork (leaf 0xf21a432849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e899) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3546685d)) (.fork (leaf 0x13623445883) (leaf 0x10d613424))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e434839) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x109145) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2fc588af) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d636c678cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x110a1f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1d239c728e3)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1de33c6584f)) (.fork (leaf 0xe618c29833) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x73066)) (.fork (leaf 0x1622a452889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de39c678af)) (.fork (leaf 0x17e27c4781f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10ea1b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca19422825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae35469853)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1422741081d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b43282d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1d639471863)) (.fork (leaf 0x15e27c4788b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1de39c678c7)) (.fork (leaf 0x1722dc598a7) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23a473869)) (.fork (leaf 0x1422644b889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c66891)) (.fork (leaf 0x1ea1d439835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d61b43584b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be36c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x110619268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d459893) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1be3646b8c7)) (.fork (leaf 0x104a07) (leaf 0x131832))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x720dc1a833)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3446688d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023e460881)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1d239462865)) (.fork (leaf 0x1a224447889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1a62cc49883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de3446788f)) (.fork (leaf 0xee1cc29833) (leaf 0x12b826))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x6704e)) (.fork (leaf 0x1171a7) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de3ac6786f)) (.fork (leaf 0x17e2844f89b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23646b859)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd219c32863)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1d436865) (leaf 0x120810))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1762744d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xee1cc33837) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2b44682d) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b435865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1662ac51883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce394718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 38 (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xea1cc32855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12222408809)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4e821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15626c45883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x14227c4e89b)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce19c31827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1de2c45782f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d636c6588b)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023fc778bf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239471865)) (.fork (leaf 0x11518f) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5589b)) (.fork (leaf 0xce19431823) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22c454889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc56831) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x390360680ca18822024) (leaf 0x121892))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17627c4d88b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x10a177) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc5388f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3384f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d639c71863)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xda19431845) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xde13c1780f)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1181c7)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2b44888d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762d459833) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1141bf)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021fc3d83f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xf61cc1d833)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x108a0f) (leaf 0x12a824))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a228448889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb4d62234)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xef4587417182e21bb458a40ad815a2c2c3198b1285a72c1c421873505a50b5e2908b1885ab2c0c4d086570d0d0b4e58385c114d61d4a161cb0f03720a2c454892a855b2c5422d8463011a122c0db42a99612063427381e6854b2c1c2df879b0eb50a860c68478853f2c2437d878c853306fc36e87310da90a5610a8b088527249c5eb892a851724dc49881b8850b16fc49b8902850704c409981b684e724a4587427187a60f440d9426d9fa23f820f6c1ed1c2909960f68e1284c707b4708426183da383a12dc1ed1c19076e0ed8d2884ab076c693425383b63492128c1db1a45093e0ed8d208323064468d424583223462121c1911a2d09060c88d14847f06446894193832633f211ec19319f508ee0c98cf88473064c67b4227832633d2112c00b19d9088e0f88c94844307c4649421f83e23242107c1f1191d08360f18c7283d307a4631420b83d231820f5c1eb18a907d60f58c5283bf31140fa81df186d08260fa8c32840f2c0445d4205960217aa101caff06f1080657f837683ff2bec1b1417395f605ca022cafb008907f63cc86e50eb107ee0938b0483f3389c71481f391722c4a0f6ce090002382a0f3c211161107964f389e9036907866358c6d013f187404f8b1083bb18c4589419399e206fc67941919a1e34440c7c18f0e021c0c5858193162d063e584818f03222c2c3828b1683b734740e18d1e83ab1964586411199ba336c6578b571961041e6628107198d002e0058cd7198a331c0e9800b03de07c466b8111190a3254653800b03e2078c66b811119b232f465f8caf1962328c64981f91905074e64c8b55193504466638cc518f62d2c63e400b83f604440f88c9703de32240f68c7903d231a40ed81d503ba07840f281d300163f7c7ee8bf88017002c60341d383a630520f2c1e5183d07860f08c2c83bb077461e41d583aa31320edc1e718b504460f881ef03c607a40f58cab195a326464d8c95190a321c63d8c7d18ea318c62a811103be076c61a8c37186230940a88c228223311461f8c41022207ca0fdc1f103de078c6608cc3195e32c40fb8ca7192a321c0fccc7318d62d1463641f7996232bc64c8b51193507d60fa8c210376308a0fac1db184907ce3488b0483e3322c0e08c8c83df078c0f68c7683c707bc0f881e303be076c6238c49188230d461b8c31184a053c61141f183d6315a0f7c1e918c907b60f681eb03ce31620f6c1e918cd07ae627800318a107a662e81bd18bd079e0ea81e3189507560ee81d5187507760f081dd185507860f281e1183907960f281e71fba3f6c5fb41e7801630120f2c1d31825078e0ea81df187107560ee81d5185107760f081dd183507860f081e31fb63f645fa41e38016300a0f0c1d31821077e0ea81db184d07560ee81d5183107760ee81df1fb23f5c5f941df801630020eec1d3181d076e0ea8c1703b607747ea8fd317dd07760058bfc83b7074c60541d583aa076c7eb8fd517e1076e0058bfe83ab30340e9caff1811002e57d8bfa801300245ce800a839b00245cd800a839700245cc800a839300245cb800a838b00245c6800a800f00245c1800a800b001459a8006838700145998006838300145988006800700145978006800300045968002837f00045958002837b0004594800283770004593800283732c0457e8b20836f2bfc57d8b1e836b2bf45808b1c83672bec57f8b1a8363002c57c8008835f002c57b8008835b002c57a80088357002c579800883532b7c00541a7954e002a0d2c8cb000d068e46480068343231c003419f918a001a0cec8c3000d066e44980028333222c00141979106002a0cac71f000d062e38b800682ff1c4c00341758da6000a0b7c6cd000505b6364800282d3183400141678c0e000a0b1c601000d05862fd800682bf17e4003415b8bea001a0abc5f1000d05562d6800282a716ac00141518b4e000a0a7c5a50005053600385a3000904ee00385a1000904be003859f00090486003859d0009047e003859b0009046600385990009045600185950001044e00185930001043e00185910001042e001858f0001040e001858d0001038e001858b000103862c1800881bf160400440dd8af2002206dc5650011035e2b18008819f158400440cd882a0022065c38f000903261c68004818f0e2c00240c587120012061c387000903061c28004817f0e0c00240bd8702001205dc37f000902e61aa8000816f0d4c00040b586a20002059c34b001102c61a48008815f0d1c00440a783560012051c1a9000902860d38004811b0694002408b83460012042c1a10009020e0cf800481030674002407f8336001203ec199000901ee0a9800080ef05440004075819e0012039c0cd000901c6065800480df0324002406d818e0012035c0c5000901a6061800480cf03040024065817a001202cc0830001014e0408000809f01fc000404780ee0012021c075000901060398004807f01c4002403b80de001201ac06d000900ce0358004806301a4002402f80ca0012016c035000100ae0188000805300bc0004027805a0002012c02b0001008e0028029000d00860028027000d007e0028025000d00760028023000d006e0028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x326a0e9c43f043e331c66281d3043e3314249843f092207ac65b8c9d041e08440f0820b03ea0ee41048c2f167230c2249c21f198a10fc5818cb1196a12440f541d3995e32d40e981ea8923326406c8c9a890b3b241a68eca88fb2c344158bc5105d11c61c88393036511b658481c7030e079a234c22b0425119e6b0879f1ac5115621281b2825304a458244458376235c2ee85b087730ee4621421f843e333a17dc2fb1f49110e17d8fa2887f087c66841e183c231ba108c21118fd10f67bf8f81085e13dc58b443b84fa2d84140442f9efe2a1c7c044299b621fe46d944279d922604765441f9b621ffc6d9441d920e29dc5834417800a06da20acdef044a37b2200cdbf1b8236c46d98da5170236721ffce7b127239f21fcc7e316150f8658180f9169a03da1edc86710510f66331882887ab20ec41543bd831a12021ddc05f0bc62c121d3ca67074d086610c8b088687089442f886116122c1427a805d03cd0c4e3988739036908965868225068621ac584422590de2c12110c62f0d3108361898b1883ef05c413f41f187ee260458841ef87762c3a0f1c7490e9606d20edc47d162d064e0dd85b083231d1439e81b482e305c4583410791aa299448341059cf60f3c73e40e597c2265a005c3bd07aa076c0c881e91a1a064c110820d0016078c0f781f119da336c6778c9903ee041464d8c9919ba336c6358c6d01ca19bc581410598e6321c0838c9b1932337466d8c7b18fa04143468b04820f32546418c93195232f40838cd2841b08346518225022232e2110c2250222088465e8cd5001633ba1eac3af1a6d0ef66a48d38847b0ebc69a41e9847a0ef410f8cd503d2088465f43bd99d6087c6678cc5198e33a466e8b5919b5087e0f48cbb197207dc0f5c1df193d07a60ef820d1949077e10f83bd07aa07a40f583b903bd0f560f08c70877b084464043b9877a0ee45828c3f0bc631021decb0f077a0ee45828c410bc230fa1decb091882018c61f43b9987e017c62040079bf6001c6fe43b39c6a001471b439d9c8623c472243519e0a0d4478143879eea29b47bb42fb85f63e841c38f9e85f72c5417d8fa1073a3e7a17dc2fb16310ec67e081cd1f85088e7e480091f9508861068ca9044608440f78c84841b08841d881e104190ec61088c8283c331ac0f08b03013a31b21d7cd2b161a1d3469641f996260ebc7148e2703f20dd458b43af961e389c45b8e2885570aac58543ad962a106415642d196161bfc42f87ea842b36c41688db2842331ec0568c7c80ff2c24108807f04290eae0e081b6874f296c5ee8a54874b3d542528f568747271c45e43a180ea01bc13d439f94aa2f1c52e439d8a660e661c38b14872f148c58c438f90ce1a621c6c9d313aa06d21c5c755160d0e2639b8b0c870f2ad429b8b18870b091c12481b28707211c58340618a760aec13e405f80c2017c5844381891612340db437f887210dc0d9437d928625340dc437993fe2c521bbc2b705650dce15582b101020d8e15c81b686c33d545168f5686bb299446d8a5484ff09ec5a0827e80c301842f28b0e861304b40dc8005050500f65848b0f064213b418183b5042202f403f81b6807300e401e8b031342192c46e899713662c4a01ec039160600f41848b0706b90c2601a8025004e07ec184403d960a2c1c01c8b03006a00940138b09007a07140968b0b161a219442187350cae20b21aecb0d0cae210c393886b10590d563e187c106a723640da42fb9f3e3e8417d8ab716210d464da8b12869f260c592434d9322262c0dc434b96c6085a1a4c80516490d1e5178a3516490cfe4ee89db03690cee46d88fe86730ee458743359ace35f2199cdb1057a36ca095c12b16090cc645a8a9705c50cbe2548b22865b0bac480431f8dbe1b5216dcf8903923e2a14ec4210a4d07767aa8f57147228ec0dc41c5960a0cdc0964199825a2c12093cb051692049a056c0ad03ba2c120b6ce9d1d5d05a678881c51e25059e7d5831e807b0c2401c8b03006a00fc01d803d005200ac012802703760cb41978b0d160e29ac584873505a60b6c39a884314d62c240b488d514ae2954547816d042e0a745858865106220b40b38673036a066417c42db961e0ee427e82da865f00e401e8b0d05aa2c1a196cb09061200e4581803f005600941908b0d1342195c4698997135e2c4a195cb8b0a490ca63f68b0a864f108428f432389fe0df2190cb0f09da0ee217ac2f51f690c7e17a8fb2860b0c14588431d944e2894592431b93862c4a18ac8dd11fd0c4e2938b7b0a390c4650e8b1685cf066c173430d86c2228c58a418b960e1d540c5875286172c3c27683ba861300e45898b03161a26844da865711ba265a183c7b90da90c161f48b8507d50c0e58484ed05290bfe0e482fe86033d542478f5685ff132c24384d90a050bf658387650ee61d5217dcf9f0a863e8217cc8ff17b223f217bc98d16490bd67d781cb1f610bce3958b0d1086219c324882c82d307ec58989bd11aa29ac14a8a8f134223fc52b8a5d132e0664398816903690bc637c81b485df1cac52f421b84362c22176c9b7132d0bae49989351649080e10181f383e62c5a174cb070ea62efc3a842e782da06d2172c45f170a1182171cb0f124a2f6449142d59606210c16a42e190ce20b216fca6b0e562a3416ec8d514ad0b6e46e8a5685b3)) (q (ReplayFast.packedGroup 6 0x6ca2cbc09b07c90e9e39a83a6880f101c4d38b108b2b026c58842eb85d61fec1454575961a1c9c41d84988abf2c0c0808b4301f509967ac82648ab73ccc7a545599e663d1a129cf251df2094a2a9cecf1dc515467518ebe8a873a8c75c453d9d023a5229dce551cd50e7672a8e7084b7096c1ce45379b6e3732299cdb71ba514b61d88da08a57362c6d045279b16369a1d7c3af1af9089e1138d58882b34fc6ac4413844e354a207cd3f1aa50d461a8840f0abe3c9a1a8c3511e69103e20782530ab23bea207c3b30aa63b921d9c2390aa23b4211cc20b0a863aea105c20b0a7a3a92105c1f90a763a5a0fcc007082a3a0a003c007076639b2003c1f9041608e40038e1e83f307e472b420b881e082c29b8de4881f10342998dce881b0f542968db887ab0ec42958da287630ec42938d8c87630ebc2068d7e875f093c1d78d68849f089c1278d54844f08fc1138d40870f2c340e883d5160d0d9e18d840e860f1cec4e781bf0df61b8c1834365938e17ba1a2caa10e1505ee1a2817a85f7104c1b341778ab605da12ac57506c9077e0ef825483eb077c66581f50762338a11fc1df047e0e1c66642db85b60bea2b1c56305f5164e7a88f648b233d4c7b1458f9ea23d8a2c6cf2d1e81162e7968f3e8b133bbc13145879d8a3b722c2cec71db5160e7628eda8b033a74758457f9cee3a322bece791d1915ee73c8e8e8af3094473041ed9bb207b22bbcddb03d915ce6d78dc28ae336b46e1456d9b5e37122b4cd851b2d002e0058d7484ab332c11f41df84aa077c6504255993a32da111cfb9044509167db8222847b3ee47de42099f6e3ef20e9c1d31ab9002e0e9800b1abd07a61048d4283a715a411e8255048a074c0f48d0a8ad308246a3456784123512111cfbb04450bd67d682f485f73e6c17d44439f32110a2b2cf9708850b6e7b982da8ac73dc416d43b99ede0ee22b0cf6d077109967b5826486a3157c79142639e02098a130ceff04c105a677e816906a23c2a0b4c1691e31157e2ac855f1dee0d44783455f82d23c522accee10aa73b342a8ceb70a873a8429ece930a7739fc20ace69076707e472942519c4a0942121ce23048509067108240873b387411c41f9800e0e741d98e1b03f238aa1d9c3b31c710e761ce8e4683db37ac0f642119bd20842107cde7041d096e6f1820a800f14dc12d80071bc210546f84007800e37fa29bcdcb0a6736d4296cd9f0a573624293cd7b081b35941d7cd51049f089c69e423f99c207d2113c3b1075e093c11f8d0319be089a1d7c3af1a5d0ec66648387993a32ca0f0cc3103c109b661781e0844709b411183b11f8d088e1118fce84db09b41c383b11f890e1e1118fcc85b70b6c7c383871ef90b6e16d8f9087730ee47c283871ef50ee616d8f8e84cb09947c183871ef1099616d8f8c84c7098c1a88f0e84c705a478e426184c20d44786426182d23c6a129c25306a23c22129c1691e2d0946128825303f238ca129c3b31c8109461ce8e4e8487090c12881f91c6109461d98e3e84870e7472642418482090c0fc8e2e84870ecc71e4241873a392a11cc239048207e47164241876638ea11cc39d1c9107b60f68239082a37e211cc0071c0d08461328211082a37da108c0071c09083e131820f082a37d2107c0071c05082e130820b082a37ca105c0071c010826104825303a6341c1214209875e34ca0fac1f504a2090411c8d0483eb0ebc69841e1841e08440f0820b03ea08241dc431b86362c142068b0f137e2c4a184c62f160a02b4313830886e70dcc5854159837e071c0c38158810f06f4047808685bb29ac16e4525961a219c1ec40ab837a034c05580868a472c1c53386ed0eb10a7658c852f05390c7e0df831e86ef2c2c0c0837686630cc458741fd83fa2c1a096c22510f904ae5828041006204b2093c12702550b961728b1481a3070406845218a4a2c6228ec51d1631147e2938b1888f311e458b451b8fd62c2a28cc7e71615145e3f48b0a8a271f9458545118eb62c1a1f2c3e5162107260e48aac8a1b286458b450594422c5a281ca1b162d072e0e58ae28a03001446744ff92462c3a07ec0fd160513ee4178b0c89e320ac58644ef92fe2c4a1abc00106ad0a4e1498b0e89cb24b458744e392562c3a270c927161d116e22d8b1489bf06fc0ac43e387c62c421f3c3e716210fa61f48b1087db0fb458843eb87d62c4226cc1bd010d03de07b8b028203040458140f981f22c0a07dc0fb160503fe07f8b02806f06ec01b4217842e2c22231c4631629116622c8b1488bf117c58a445d88ba2c52230c461162911ee23d8b168907120c58b448189022c5a23fc47f162d135e0e485028427084c5844079800601e226ac18f16021c1a269c1bf0da90abe1578b0a85630ac458542b385662c2a1dbc3b7161d13465018b14899b281458a44bd8eae2c1a258c751160d12a63ac8b06894b1d4c58344a3940e2c520e6c1cd15d50efe1df8b0e876b0ed4587449b95622c62004c00915e112664188b0c824b0494582412382462c1224bc51f1631125634f8b0489271a645824491905a2c3221fc829161908ee0048584843f2c1c3958a6b0ead07ae2e38b0683a708ec0e98ce519ce337466d8111043e074c672811119b6337467386af198e332c65a81eb1932075464d421f960604e45828cc5199632d40f58c990cce) (q (ReplayFast.packedGroup 6 0x366c21486bf9b4a36ea345cb0319621a2a270c28309c10d8e15b836288f311e406084808c5325744b081b4883f36c46d9841f10122c921d6cb150a820d7c1d645b7899e18a2200cdc10802366c6d241938e5216dc0c9467983ea18440dc44458e521112170c31905c22c32197cf551eae0e9419743759b6219e46d941f386ea07ca35ec03f008603da247c0d301aa06ca159c48f09562c5c0db8a3905651ae63428f3a8d6f20fc53a81cc8b2b266c2ca86aa8d672c5c27384788d632c5c2738480893b12745168b168d5f19ac33481b48d5b2c441af83ec824b048c5a681248d57268c4cd83e886432c3433583208d4f08bc24443ed96220fb45a183e68643042c07186a71619027e43083f8808f0174190403d961200f45878b0900aa13b419c80470605027604e809e8d53192400181b68d4f20ec2d684f08d331a6458442b3800606e2157cb0b05662d2415746a59612085c59d8218807b017401e46a3961a1ef441d847c8c732a1446e86388d4329ac52f469f863209e234ec03b005e085a34dc72705c119b64d1899b07c9199e3338b0c8c27195c336861302011a66028833703cd1a5e39384a88d27198c58242d59606170416a46138cae198c3098b028ccf217c2ba40d981b2199c582454589961512348c8d30d1f26844cb408b84f2022c13e468d826a04dc59143bb960e1bac53384a4864f2c64297832680c7018c1dd8b0e86eb22dc1ba8b0e8d17044411f81391989181632f87330be317642d545898a6a0f92170c66305c110be302858884a717c4302825284cb10bc1324351887a17c430281e10bde0d447a541698c0a05a22b3c43d0acd096e2f7825a848317bc120440d887a07842068dd2848717bc12145798bde15e20f4c43d03d1089e0f0843d044d074e21e81d2841707842f7843d04163ae2003c43d0bde0784003452d887a078429643d5887a07841ea423983c217bc21e823883f3078421e85ef03f23a52209c1e1087a104a344c1e1087a10346e643af887a07841d7424f887a0784127423f887a078411f4111887a078408843b1887a07841d88da68ad3002c2b44563885e158a16dc42f05b50ee621783b88ac310bc2b0458d8be216322c5c5f10b150986302826084c7181477882628d0f17c479446858be23caa186c8a1061a2c42340cb15036e0e041af845c87b70f6c586467f831a0aca33dc3331b7d19e640a8811037119de4738b0e8313139c0c481e68ceb03140db467384262dbc10d4671961e177c54b84fe8cdf36c41678db28ccb33743578cda8b9b078421e824f066a0ebc2338d4e81f72c0c07d8b4101fd16ce2e685b3032519760c682188cb339bc7288e588ca70bd42b281670ca519462898bc907f1127e516849f162d1826421809b1605002e21e8d390ca2002a2f8cf1f086a3c8221eccff02e23402217c43d161e10bc58b8f810be218ea2f7c5ef0c122c42302cef51de618144d48b028ca73efc111465183d2074a327c6610bae16aa326c4671a7519265248a47037113e627c84e714ad191e2018405164506460da81910cc2175c0c9413999ba04e466d455f960612342458381050600e42af46458cba19840da419d834a06742774643836a0cfc37e82988bcb17945854641959a2b6c28f463f951a13fa31ecb07036a0c4c36e815e82a305440a78492809b00e402680368c772a34584463994d60bba31bcb0f151a177c27f419f9202067c47f463586e20d5a319c0cb07fa06da318c28b0372227448346018c02241a1e2c3c5036d18b658387990dca07f45d085108c53132c59146258f3206e2311cf491eb509b66b082351ac507d66d888031b65077e2338d4f081d04460ef811103e9078613681eb03c1188672c8e6e8c3f35843d48d628c3b3d545248f56806b03f401a80f88beb17d458745e7961e24dc2f341db962e076c5c384808c372c1c37287a90951186679b8f488c2f201c0dc42c5812a0b1421d46159b0e363a309c1331609180e18986028c2336c44038db28c1f29ac52a460d89f22c22270c0a901a109ce58784e117aa09ca305c0510425182670b830d1c31181e1ad81b28c0b3bcc2038ef48bdf385c4508e18891312242f746038dae134a300cba1120917fe2ef8b048bfb337466d8145828a052c0db45fb8466135a2fccec11dad022604484d88bef2c3c14581b9115213920afc4a502be12a22f3c5e7161d17d645a8a8309c917ce0f881b68be33dfc27c8f808bdf121c59145ed8fea06e22f5ca6b0e562a1452b45e99b1e36922f3c5e717aa2c3c2ea8a8d04e5179e58785d5151a1382198c5df0661041e14581b9113a041a2f2c7f50c4e145a2f1c5bf1202058c1c545b58b6a064a0b0c8ff02c2241a2e8cb1514ca272c25145cb8a6a125a2e4c5c114ee23fa2a2c4db09910e662a2839889472c542d184a28b8f20ec2d688348b8b06d42d781928b872a2400445b98e4e20d2175c28b10020baa2d8c43f178213ea2d7c73f0e7606d218ecb15164a0c7453884d08b5b1ccc39781b48b5716ec0c9443593d62c6421a89df162d16a6397831e89472c5425184cd113a1ba40dc41a3899a068c1bc45a79332267c18e45a590761cd441a45a3945228ac0dc409f813e2c0a2d0c22509f50d2e584834b0529115639a8a6714bd108e21184548b3f097c12e81b28b3b0d6c1ab459b844a10fa2ccc4330862) (ReplayFast.packedGroup 6 0xbf42d543db90ce0f6c5e584908f63394400347758a7614f20e6c84f039904960928b048ee7237452f42c19b620b046d946a191aa1a8222fc45f16291dc6586873509e11d564e584548d0b093427845738b1e1ae42b9407380e606da2f7ca6511aa297a2f6c9c1001115ce7a68f371ebe3d242b986528acb36c41678db28a0307040dc443d8dfa0c7a1d9c0390bd90d1e1a3850084a715940b341698ee61dc43aa816883c31dcc3aa87710d0a094c2f781e1087a0ecc77145cd8ee21d542e643518ee61dc43aa868506a114f63b9853c881b1d543b8840c8b031dcc2c0416d8ee605b2113c755044d082e3b987550ee21a14105452d8eaa1dc429643d58eaa1dc41ea42398ee61dc43aa86850471104e3aa84128d131d543b88688875f1d543b883ae849f1d5412741118eaa044219ac77106690ec63b88755076115a63b8856880171dc40058d851b310bd63ba82f482cf1dd40b347af8ee63a623d5c7711b051ea63b88d808f471dcc74d47a183c6297a2f6c04b006d147e58c851f16fa125a0fcc7f30bd9001e3b887730eaa001c29e86cb03f1194e3ba82db0ca51e561998d9a8c9312740e086488f27268c07b47919b7a361c295478f94ce1cd452a478d936e1e1647389968f031dc43aa8d39075d14ce299820e8eff059424f47798196029c0db477790c21ecc2d2404380e6010c361444f889e11441f246cb9cca1b2c733477596261dd458b8fa715ae3ea23bacfa70aaa3ea23b9c6c71d2110066d58400808f011c58742c18ff20b0458542cf859e0b2c0db47719aee09346bc467b961636746d4867a849b2c343e3824d1615117e2318b6108bd1d9635c8f4c8ec3238c47481b48ebf14ec3aec53704b5195632a89a111be265a3adc04101ed0afe6d882bf1b651d663aa8b05198e04e4127475796262f8c277468b82ca056211fc755047e1a2a3aacc99193603623a9cd911b4a1cb23a8c60d1ce51d3e2978421064e2df428f46658f721eec0da423f847e04443328cc6885b237c216474d8e92134a3a5cb15036e0d7c1564747841e36ec6e84577814206da0b4c68502d210f42f781e107663ba2107c685041d096e342825a84231a1410843558d0a15da0f6c68503d9001e342800683f31a140fc405991be0d52027c04f00b20aaa3a2c9d50c851cfe58a816b091a118230acdbf080210a430a43a793aa0e9a24fc54104f1127624e849f036d1cf66b087ad1ac51cde73d893d1cf91cb61998dba8d53127c354419582be0654254472991d2177427f47258f66199a159cf551eae28ec15941059cf639f408283c48a2314445d084a88e4720e44228b248e4300140dc46a9893a1aa238fc08d08c51c76315849289c3025427042bb85760ad4591471b89ee2a0c150471981521bd238bcb0f077e2cf40f7437d9cf60df473e47158dfa134a35dcb1709ea0a82342cddf063237720e9c68503a613f46ab41d383a635ba27ecd611ac6353c5ba8d4c85673d541598f5689ef13f427b8b0f15062c5a35ac6b50d7606e2058c279016209ea389cb7704ed1bce05d80bf07d5031e06580c707d5196e4cd89a30d5603141f2436d86da0d5a2edcb0710760eea150cb170a9e0a822e5c8dd13962a145328a5e8b1b2c6413885ca8b17196c32f81b481a301ac03786f301a10bde7698ed5084e3ad42a14063930a0bda02fc06300be2c120f9c1f316250ce62ed85d9067115ce7ad83b88adb36c41658db285df2a1417743798ae615b46d88db31b5236745c08d9a83530de40d484d0885f10bc2c6426384c61632120c2630b15083e10782408d0b074c6b8458d8d0a1632128c6851e79090e12185ef04a2398a343c2431cbd18361218e5c82d305a434342619dda098227ec4f7162e2a1427e8b088aab2c4c56d8555161513de27b8b0f153a183218ccb070632214c58147118f7e1cd441d84f08dc70054371464f960604cc24780fe8b2f2c442a08596885b1ca43274189838e06221decb170a9e0ef21c8c3910859075608a81d4888b16ec22242b3895a0aca339c673161116c62d88b0c8e1f1ee436e872f09a510562b3841482532c1405481288ca31944585470d91de23b40da470b86fe0d5a31ac8b5162d10b621686348e133bac130470780b600da371c5990c69190e37184d283ab043c08187b50c85036606c81d516051c161c6839e8e0710bc2c54701961a217c47787410db11bee1b08b168bc30f241e68b2287fb0ff458984271621018e03185e1161107660bb81d88deb2c140948b3d03311bce032806704f907fe18681fe8de3272c54184548ddb3b4c374c6871dce05a21b9cb0d0042006424884f1044a2f341b980a916151b8642186d08db31b5421f46d794823d5a038cd61046e358a037c06f00ea09f2035c06b00e209f2312c79b0c491b563e187c1036906560ca81b889c3008400f801906c613821fecec907fa3b2a09ec021003e337466d85fd027a2c0c3328b048da721845824383961a0e0c368c491179a13c21e6ce7b079a39f2367ce67123e39921e4ce7d1cf60f24366c3ff161d1b2e73d8b891cf90f3649c83cd161d154e2a982528d932c34393885f09311b1e4b18b1285632c3424884f1044a2f34158435391be0d4a362c66b0cd20cfa0c2cb05136e124a0a4cb17091a06140ed41438912050c0a483808d8703240db46339d9218cc76546c19616)))) (q (q (ReplayFast.packedGroup 6 0x2c2a444c1eb07c10b461688b1690f721ec58c4887961213b402e879a862b299418a488597d62952428c8dd0d1e265c58180970d5518566c7867b1b561852347c8dd0d1d0196032806907cd14e658789af11ce22d427f406d80ea01b41f344ab8a7221421d8c23f0ace355c3f48d91076212ac107462d960e1c9c316488394ce2952344cd9d0d11108e5828cc70272104a1c2c42307091ff63fe82ea8e77394439d48818796135a359c42b0d651366006827101261362136cd611ac62c1c2338b0904da21aa3f7c07d010a1a923cac235071514ce6588b03160a331c09c86a8866b092c585824d0d91083e11f85671aae1fa420783350fde361c1ea820f0f2a14ca43fc24d0b6121f62b6880090f7153c16b482d87020dbc241471f82d6123422e467181860252253c953162507ee4a98b12808f2c140fd804705050f3e0b2827e878b0f3c1e244a18f662c2c2b7854d0ce102f625084a70d19020e041845d010a01f410e40a38e3e116a023c0bd008d020e0518083043907f60fe861b05290b2e0b582cb04ed2016582805d100a07ea05ec0bd07690cb646a832c8a33210c41642cd844a0b3201bc0d5006d06060c085188eef198c3bb48798b5a1b4243bc16d0b0521d67a184751e8921ce3f1858c8f8721843e143c786c60f1c15d486f95061efa3e1c7c30b61203e421880f16051e6e19b846c8f2f1534205823a8e2718943cb470f86321c4a37ec79b0979027e58586d5013d133637e870e832b065426640f181e603c204ac363012a06da345c2470d1503c60788276870b06cc1c2868a85370a6c148827e90d708b40db486584522c8a42ec6e90fa63b4a389c7130d3d216e59182bb061e09f2429c08d04ed048e402812290a30b2413b40ef81de022a427ca6314bd213619b82a88c472c5c7a283010c4520f60e7883c8efb020c05186a4859b063c3be81e685930b3416481b690972c2c19b82aa83bf077c69c46f18e46215424c46b183061ac2373c1830a3308b433945138a2614645e68b0a8daf1b5c7aa404583d60112043c259010d034658a86e71456134204ac09501a10c7647386f0835306a418e484984ae096423842ab9616153c0c682aa8cff2c2c2a7867e908f20ec33284f08d7f363c35f87ca83bf10543f481df0f5120de4308220901b2c1403f880c8e332c540b5827f014e118215bcb0502621c620edcb17030612340ed40c3856e20da05dc0bb01861c5a420c0b5036520fe05a8716907b071c0d9483782d609fa41ac229045e06da419c7bd107620ba418c8d50f4329944e587a08f1b198c3c64129960a04c4094482f89e22ecc24c482d8cae13c2282cdbb04210b3e4018721059d0c462828bbd0621206e306881a905701bc0db4829960632c43ac48279d121602412c75d08521aa2411c6a90a5a10a43ae482193e223fa39dcb0f1cca0ffc3ba45ff820a07041be42c5820a0b142f0400993622b4c4398008830b17fc0c2423d8cf2000c2b24223847a088a38ec8dd14ad19c612687bd0a390cc658789bd066116be58788b5137a19c22c5c8670e7616bc2c5871c895b1a1c7394329895a0df2055c25f015509165d683288413082412246c18d821f2a40fcb93092d2076088840e903739cc40ace890f55202e75985428e9b14d404d827c8db727543e086db0dde1d3239bc7e50f5e1cdc29d83750eb91e8e72887a28fdf361c6c785270fdd1f167618ed68f470e743f287af07fe399c29d46a99b0e0f543ae87950d11170e56985c286ab3d543548f5684870d5412141ed83da090a2bcc3550af10bd60f68578847b0bd411e420985ea08222c0c7a30b011ede3d18eac8f571e8c75541d383a61eaa108cdd704211ea66b687a88f6b202c58c47918e6a1ed20c8c70d03210f661ec8b0c87b70f6c586474f8f8a2c1a380c74f16311b8e47687008023004437143ad804200741d647258e4a2c32302c8d70c0906260c48b088ef31f044e786fd0b5105ce0b88172840307cc100420783e6081a255c4ab0f2114de03a877884b714dc12d4753960a1a343db8b228b9f1d043a9408f84b2023c13c45b58b9e16d2408c08f0155200666e8cdb100217f2407c08f0d3d027e585862f013d0dae298849686af0dac1ab480d850607ea096c87f02591a26344825a8f8f1f1c7aa475390be1ecc21f44ab89561d4a206ceb31d79083e206820e901714bc138851e90130cd42934729935e1ca229bc52d066614da3d7ce870f5d201611284988fef19a438644ab895636ea31bcb0f136e18da09fccdd027e336a256c1c3020912ae2148d9c87571fdc12d41dd9eaa3d5c0ee84ad09560eaa400c0050d691cb63968b0a8fff12ac23147fb91ce1f9a1ecc86107b11fe61288f4c840b017c10247f7888614da3f8ce6f0fc91fbe3c883331b75051e0a381428fdb3754108449d9eaa12747ab47eb93460f823f4cd6b0f511f9e52b8be914a51f9674287ae8fc7095c12c81b28f8f1f1c7ab475f866a3642221c3350a55059e22181668a7b1d7c29e47d59cb639ba3e9cebd0fa33a143d78ea68f9f159400286788f2336443c846538d723e5432947919b361b046d287908f9b3af437647cb9ba2083a3e4c3351b223692329cf4d1ebe158432947c7895612b40db45bd8b7a2402324cf550c923d5a3e2c7990dce12f23dfc7350d411ede19281fa8f6b093421f42fd8b76) (q (ReplayFast.packedGroup 6 0x2c2419b860a82bb05740be843909bd0486090811910be1bfc2e947738ee62c62405ce9f0aa2202a24fc09b093d230e58c85310836092c43d47af8a6a1c5e38b83968a771f943d786cb0a7513ce04d808a8477102c279823a917f1d7436cc8bd0e7a1f3a35dc18f11e5044e58b83710d75043e08980e3021e2c343a086af0db1088658289b3044122e658687350dc1226646884bc90e30d34589486780ba0c0a370cb0d0cae1b8240fcb070216038c53b85bb111d0cae2aa8ac90655200e53c8a6114bd1fc640182bd16151e862158a548ee710ac47746778af6394430643c387860f0231bc6770c6d1cb63968b0c8c232c246a684670e19172e30a87ec8677299444c833a8b7b254c4b18b110a6a0e5a060cb0b162e10ac0604397872e2e5416b457d8e82172a27fc8b9028d03065848b17077a0a84060806686eb0dd4764448b961e053c27f40b9817202dc3364483962e0dbc24584828af715ec2be86cb1ce5103e37c809e876b017427683b4869308fc20742eb92a62c420d5c935126606ac1a482ea83eb268446981f50c2216f22fbcb0f11aa17da1f5cb11012e0fc420183ea8d23195c4d786908b7b0a2c2de86308e5b1d04292441d91b21072389c72d0f951c366ab87e88d371fb46e345b98d362c32286c85f0b71140e588881f0b2d064658b850317d614320a8c10b160a21c40c889b302a11bde6d48dbe8cff0e34441462b8b46258438645c993f617222efcb0f1cca0ffc3f84221960a21c411045d38e4e1c4a2d7c73d1185169e46e85a7132d162e46e87a08aef29943b942ab8dee2c5a14fc5d3117d061658289b31612219c58785af030a177c47488e30c56162c14f81b480cf2c2c0c680310cfe0aac033857691e723cc58448db91b62c1a47bc2910e991bde37b8b171456272c28148f389ea079a477cb190a9e0caa1acc35906ad23ae76483f31d9522ae5878e67020a15fa450c05f09ee1e2c0f345a397c6265a268c4d102be168a2f6c8dd14ca221224dcacf10da2a042f643078c860c1c455441789362c621bac8a11d950afe15f841706e9239641d86090efd232e53588ca91c323d447984a481cb1b1c0728327162108be1178b228437021403e821a85db234c17648db8b8212923b0c8e7116113fe07181030ec226bc27f47ff962a0d7c3ff48d997a6240246bc6eb111d1cde3f287371cf923465e084b0909b2c240e780571099233e58686630b6119163228353132d1b6642f86d8919b2c5420d848908c116ae07183530b5500f601e8b0e91972374463421b9612086459f821a9193092c13f48c78e6a221224acb050c5e26cc430866309292316586873507b1230e30f850104d90c461888b1688ab0e3422a449b93a2126a460c4850006051a2bbc577030606da24dcab3093517be1c685ee89d715545f2829c89bb13742758b22917f24dc14941a3962a1bac53381a2915f2c64297841b10f5052658b854f0836052239bc7e50e6e24ec73d48958dd2202e4058ed482a318bc0a8481f86b60e122d5c7330b5503a658c881f072d039e07380e907c9223e58385ad09490a7e58485df152e0a7a22cc0c50196116232ec33700ba087212fcb0909ce197212ec25d04be11c22e6c5cd160d0e2623e84f109f62c24112805d03ce0e24583436b86d62c622aac555162e2b5c58947298e522c3a3fec3330c222c2a2eec1d303d234e20ebcb070712075a2abcb1716162b642ab43b1821e17721d7c3af0761178e2f18b068b17162c58241ab83561ff2426c84d161120de4478b048d671acc58b44d984b21362419c83b112920be4198b0c8e3f1c7c58a479b8f362c220c0c18116111f0e3e18b0c8a3314645864807906e2c122e7c5cf1619147627b8a9e86572c64195851c89372c645f2849a8d1722bc58640ab87a602aa044c0d30111091658582450a351096212868a8da31b4458642cf900e0b3a408c82f161909261248810828f051c76448bd803a006413648318046007c136469383d603e22d0c3370d2616821dfca83106100ce1df8033076909861308ed31daa109c74f8542908f2c3439a88469177211c58648b9838612122bbc219006215da16ccb0f05b22cfc1df48b7961a1eb62d688468eb72c4404d83e507d2022c06280948cbf0e445874483962e120c5b3847e8be71a743ad438f8f5a0e2a0a3cecb07fa17ca0a1cb050bae197c1c741418286051c0a083808de707ac2524603962a106424482e4818f031c379847e8bbb1bbc301436d86b20db2171cb0f0bba2a3417148b386b61172454c8a9162d00c610c803103cd22c633189b701c922be2488bcb087d22164428a569157063c0f341df83be2c1a385c70b036502ae04880aa91530dbc35d460f8e6a183a1ccc3991566147a453ca65073d1d0e3a18b0c914b257c58948a3911a09dc05080810ce504ae03f8295025606da450c987131e2c92105c20b0aa607842138e9e905b2c5c41681b6855f2c2c1b181b704fe01f415742658ab209921d8c3b10f95227e0f58078913719bc13642d5861e0b1c13e409d813a026c16a46b1962e06dc1c086b0912f3b5437448958632182413c4893846a084a448c39b00f1223e19b82b68c6b2c3c273863485f700e4309417982e607fc17d8178911b01f404286728e2f257c58940bb81760fb406480bf0e2d0f061e082ba81130294044488b8e4a) (ReplayFast.packedGroup 6 0x176c0a780e5049a078c5898961071a17bc48d8a7b151206541268b0712a61cd42ed814f12c217bc5448a7b123620ec53386eb02be0c1a0cacb07039a299c39a883b0dd6057c24c88550c521d1436d87df0fba1d5c031819503722ae41a7430796220734473873514ce20ec24c877110aa1b1c4ca862909d61d1436d87dd0eae018c31841e3960e1cd42ed814f0b4a2c4a0e5c99f0d6d055e3af8415082634ec3338d4e81d320c440040e5962603940748b1713962374532874909450396589895301c904be541858a81cb2c1c0748b17063a2c4c5878b07107629dc37586970fea2c44581805f039603a458b8b07107629dc37581570fea04bc25f8b1114ee0cac072412f81d22c5c583883b0dd6207c02f8b0f09da257409741cb960a02ac4438471039610dc1bf895d091e20f438381eb12c2235a0e5c88712be072c0e7858c83972c1c3758a771076221c05584710e6a12940f5895f006e1632072c8dd01c904be3318961060d03964d9866312ba257c4e5849b0d8e168c07289610732267c4cc81e3025e1744345880310b22c942d381ca8feb2c4c58580e9162e2c1c41d86eb0ef2207c31445c796161ecc31387f51269166e42c85c6860f19940f181b50b360c1a074c0e916251696469873512c2259a266c4cd0c510bae33485a481d3257c36380e90a6a0baa0d1ccb1047e2c0c09c84150d82371a0cacb15160e1cd453386eb034606524a0cb071a72187c4a0497f8b462c4a4bcc53b1d4d128e2f681530c5104be08f812f094520266ce88091615204e0fe81b88397204c0e5496f8e6a1a2a34bcb070eda1a5a4b6ce9f102925ae3f2868692d32a0c19f8a5e89e30364278496794ca0e3452a496591ba20924a3c4c50551213e39a884e905b076c41644339186251a027c433009d056e0ad848492c7069c28e495b895a19624accec907f63b2a49bce59126d25362d7875e845f3b2476584ff07f60fcc11748098ebe25323d3c75f101112c61fb826c82b71e9c1ba415782b6055c2584937920a24da4abca7b14c6295a4aac23500f124ee482893a852f0a5c1cb4643939e190a22cc4591621254606c87708f572c14054813103310eae5858d9d06660eaa338c5310ce1196632c87aa929f0ccc35f46e988ce1d7c2338dc70dd21c943608d9d129b36944a2c3330e8d1ba66c3892c85ef0bdc374488b960e119c6e38d39128a222c299494b8a96151c59143db961a198c1ed458981361622025cb0501aa012a29cca830a712526010801f00320c6441d8843012a2c0a3a4c74914a9251e1608d870c2923f672c88fc928b2c0c58281391962331c6e38b0708ce34e4299825b0e4a3672478cb070c4a06e42df83d490a706d40f1871490172c1c41d862c82b3003c2cf8158873b396c1ce42f785ee202a23dcb1708f62e4c23f474391e2265a053c0a710a5073653b8abb133e07320e8c1d10e862c22366cf55148a3d5a082c1050d99250e11f86111a75250640e844292133534484493d8b5e110a49dced71d8224de40a87ab0d9639ba441c883162924d628b82cd0a25106658a841908bd24ce48b8911120d10fe1268225087d08fe11f87e90f5213f41a4438f8b7e0e3a497c75d04da110a496c8090e8e1f2c495c333121924a669c8110924f34e42954925836e08b4288492389ee13b452d484b9616167c425491586a62092489c9151619097658c825d115d06965838a77122506860d081a512051b4e138891887130e2436984fa87830f041e58362878f1fb433b43c187820f1a48fc5cd0cf5072e0e5898d131206e248cc54f04961eba48ac5ad0dc1244e2dd88d6921f2584589490d9b36110a1fccb0b10be0fe22e0c5c113422402485cda50a090be64fc89fb05f118fe473863e85d70bac589411182221fa43d484fd103924264778d570f52184469d881c8f6f105469c45cb8ad2172a183c9cf060d089e47782268f573a2c3d546879d161eda2c0ce8b0b0115ee343857a920b1a1c73a460d8c1a15ea47ec60d1ce908466de82108f9736f43e548fb9b5237022eec5dd1b2523ce2ee8d9483a7074c6c945cd83a63652005c1d30015149e2e685268a57173429544158b9a364211fc23f0829159e11f85668223044420a406780ce2c22474c1d1093116f62de8b1882bb071c0ae486790ce2c22472c31911c91a3e32b868e8d6f2aec35b45ab820616aa1d8c1150761203e41d880e8ba7174c5864397872e2c6246cc96116251e064a98b1083bf371c11f856703a62c14663813903be236447981ed0f661fb447487810b9a199c69d48f391b223ca46bcb071076235a3c0cd4f160a331c09c8780857f355c15f87e88b970de42e548f383da23cc3f645cb8b9607b2479cd950cf523be088856691d336546c8840091c72c2c6ce83330ded0b065858d9b08521bda15fc2c1117a1cf415f48d9801636541bc48998bba361c0058d9306f10f5644c8b06809f013c01681b281df0f5407747379cca39bc5878e510e6d20964d086570b4514462888b0689b32c0c20380fc8027004c26c445986be11641f346898496030a1dac3b5161d03be412868881db0a0c07680ee91a315b446048b3814e09fa417c325068216da38dc90312020c3433642f78aa20bda132c8b31629059e132816680972c140db82830096049a31dc71b0c75182e584823502f9174e39a882e82fb))) (q (ReplayFast.packedGroup 6 0xef4246818d05be29ac39a883b16262304319861b02f916162c287030b1e135411182530ac23d7c3b287091d6617e228ece9f161e0ffc7328031162a331c4778b1312ca32c4582813905be353c21182270b9a2c5c21983791ca215e42bf816d1dbe3d9c3db83011e8a3cc47598e511d3e138c34b85270e06163c26a822304a615847af87650e12147475e8ea70bbe39643608dc68b170ee41294589844a12622c3c5930ac615c61808f428a733cdc29c45699cca2c3c1ff857e87f7205432c814d0b150fce7648ecb028e0fec1f9886482d308e476a8168844f089c3d445598ab23d72128c2511e9d158e35c85908a731ae47a7452d9d863b62293cec10b0d14767608ed88017002c2b844eb8ad215c21bcc00b06f113962b4837889ab3e542b142db9f2a0b6a129cf9504a5133619f885287130e2458644598696194221bc459162910564398b1887b71b9c58443c38d322c2214fc29f161d0f062c48b10871f0e3c58341a581c606921ddc3c30781077e0ef8b0c874718fc587438792be16f20a8c0e3020605421bfc3db1619057612b815c86db0b0c293434592ba2c4a175c66b0b550b0e11f8414858309242814293962e13d44164273831e084a11dcb0710762c3c46a862d10be179c54685e50bed08b611387e8840f2a143a08a5a840b2c3c46a828b04e507360b6858482272c5c2188112834f0154449415b890a1e940ad413b8a722c3a096c29311421392083c78307f103962d588b6818f198c06c82b681830c843d640638cc621842d840478a960d0411d4031960e20ec375881f11ba1cd428880310ede1da422a87bb05d500c6583883b0dd62c4c40f80c7160e1cd441d83bb11ba1bac40f8a7703962c4c03189cb12ba1d54401866515020304583883b00621bac40f8b1300c6257433285a10e6a144402381fb16220eec0f582050156221c1c9837f08e206cc13883590c8618a2060cb051366198c21b85a312c223e42cd89cb0b4e2c9455c8a0880c72c1c41d86eb103e1cd42888031008e07ec5888b13040a20045828629100d011e39a8b13040a237453b883b161e254c18e89610c522c4458b84550f721d1427c842b151218ec0f9849902fe2c3c18e87e1032e13540608345025900c6583883b0dd6207c5898b0b018e00c44e584cc80632c1c585883b0e6a1ecc24c8031162e13d45838b0b0eee2c1402e8b1310761cd43d986eb103e03945838b0b0eee2c14018805d162e089441d86eb0e6a14443738b1309ea1ecc278881f098e011c03186db0c51018e583883b0dd61cd42888b0b0eee2c14018805d044a1ecc58981cb103e23741028a7702be257c58b83bb03d60e4c21581fb162221544318189098a0e1c3348455034e13c43738309039a1d143ef811502761f7c4318855123a1d5c4ca8063020d04ee28e8aa3074608b409d8063040e1d5a116c99514ee06e444e819d120d07360da800110e5039616687450c51031e39a88dd12c2259a023c31b135e011a018cb07161620ec39a87b309322c1c39a8b0b0f662c4c41d86eb103e2c3c46e89610c521d140c786db037e08142d2831d162e10ac273845512a62c444d78777160a29dc0af8511044a00c45858b070e6a1ecc589883b0dd6207c58788dd12c218a43a287dd0fbe2154112818f0db606fc4a98e9f1a7207a41698cb1047e1734160800b06f21ddc6638b0502721054271824307fe39942bf816d040a29dc0af85a503460c1c0e58455151214440d381cd0b0a0c7458b842b09ce3d1458889af12be3e546cd8edf039e131426382711b8e03941618eb30382018c76087571dae07cc38486b308f610bc2a5854709d608b411b8231046a06dc32380c706da024441e44eb960a04e46638d4f1ac219cc296877d00a2396c39b864907023a9c79784ea8063079c10c80311142015c11b8231058609c40e0892508f2152c2a38647013a031a32ecb170856044c0c684ed015620f432e464380ba060427884ed0c86063c3058811106e06da328c217052a063c1128650900f1ee4408439380ba073c1c9803690032c5c426888701561dca3becb050272331c4118dc68ee72c5c2cc811303651a660c1822d0d4918de4a584788ba71a643be81b681832c5c33186370e22174c3b9896f098a089406047f58cd618a23e6c11909fd1ef64b086630ebf257445b473f960a198c40344e39616366c214890a84e72c3c13984e303e618ea390cb1506be02f4231450d998e20a440e86570a1a353a35bccb1047d056621c815885db268c17646979ca22c3c73283ff1035199e0da85ad0b761e54435838a8c6332c42114573864215ca2f7cb050272331c49345db927a1d722e8c6c514bd162e4a686c08ae7234c3b88669094513ae3e6857288cb16dc23244a38e6a29ac4b441958c3e1cf40ca43db8e820f6a21bc9ad1332265a1aec9d306b9105e36b86cd16490e663a08a8d0fcd0c1e7328b0f095a0c1a1b2cb150a621cfa1a7cdb30fe236c208fc0230042041208cc119023e0df20a6c13b029a0df2195c01900360412183c3ff102903960728b13040b2c643de8416832b1c8413640e581ca0c1c5838777160e299c39a883b0dd6057c2ed814f0d2e08141b28aa30952039446e8195162625841c684cd08aa2c1c41d824d12c6218c24c430784962c2a0f1c24d01b21dc20e6c4850f4a0dd20cacb070e6a) (q (ReplayFast.packedGroup 6 0x160c381858f0f6e138c34b85f90e121d947af82db0446094c1dc86231e6e1bb475e8ea70bbe39643608dc680972c4c58788e7162e331c4778b0500863b7c41d8b1100622c5402589a30b46257453589650d5e1b7408385cd086605bc186835f050a23fc48381eb1272059c14181b700a2066403c416f80622c545828b131622012c4b28b17161e239c4d185a312ba1abc36e8a6b16862c2c3d9883b1632010c2108edf0a5e3acc0b7813300a203740568b13161e26bc58587b309ce00c428884a5046a07ac30981a3096a12e4320823b08b1068e13a845a82df00c458a8cc711de041c2e68b17086605bc58c8421162214bc1568681096a09bc1934199846a14420b3ceb302cd05be011815f02cd012e0188b1500862c5c7598b0f11ce331c4778b051dbe2c447988b1314d6259408385cd086605bc186835f050a059c141809b1d3e399458783ff198e23bc2e68b170866366c5858429001639442bc857f02da32c453587b3107625441808f45160a04e407f8d3903d60b0c0c5804b090a1a5c2c185f90e061c242c787651ebe0b6c11182530772188c79b86ed1d7a3a9c2ef8e590d82371a0b3c26d1d3e399458783ff1b36331c4778b0b0852002c72885790afe05b46588b13135e1ecc0188b15162e0c047a28b0502722c642108f310386006c24286b11a72160c2aa82c30e0608ec271858f1a9e1a5c0d1877d0bf2396439d87090bbe3aa42a885430eca1bb42a98f5f1e6e0b6c31182230772059a0b7c3c11631010e0188b151622010c46587771616198c3888b170d8e22ba021c8cb0085037639a89510b120662025c7ed1b8d010e3638b1900622c5458b841b160a1cd4588852f10762c4c53588dd12ca1c7427c851d008606344578149066e147c45483bd0226167c12681e309320adc1c0855f00961e240be80dd08161024353404380622c5466388ef1626259465881070b9a2c5c2198e5106023d147b38edf1d3e3cc45858d9b0852002c75985911cce010c01083fd0af2371c39287ed1a9e19dc3a8842302da0fec1db40439626237410989a30b4619ac5888031162a2c6439a8b1714d613e45828b0b0b22399c7598d9b198e23bc214800b14aa39444b28cb106023d1409c8f671dbe14bc74f8f31008602ec136822d0b9a10cc2bc81f90006006c19588ab02da18a40b785850b061c0c2c784d50446094c2b08f5f0eca1c242fc88150ea21fb46e341f98e6a29ac46e8e511b36331c4778b0b0852002c0188b15162625946588b0502722c6458b84f90b222c442978043017609b411685cd086615e475983011e8a3d9c76f8e9f1e6207e410988dd00622c545888b190a5e1cd458b841b14d613e45828591008602ec0db83dd0e3d07e676485a10fda371a083c1111a71010e58988dd0426268c2d186690cd620ec58587b312a22c1428e805d14d61cd452a8043026620141ca895d05ce223c28881eb12a9010e58988dd0426268c2d186690cd62c44201840500622c5441d8b190e6a2c5c53584f9160a147458587b30b223acc6cd8cc711de10a400589510e3a39444b28cb108360c047a281391ece3b7c2978e9f1e620a4c1c085550a8e152c02183a908fe25740c78183036e051c0028d390c7a07e408882c30a26173421984e30c4e15e40ca85a080870a4c2aa8b0500ba2c5c40281230ea6010c056810906de11cc0838469036d084e0188b1510762c6439a8b1711ba29ac27c8b050a3a2c2c3d985911d66254458989650272331c76f8b110a5e089c10980bb071e026c588438f87ca0c341c78b1516222c641828e511b3623bc5858429001632c4136822d0b9a2c5c219857906023d147b38e9f1e62169476584ee8b4b16843f68dc68b4308b458587b30cee05b42c187030b1e135411182530ac23d7c3b287090bf2055c49b86c11b8d0ede2c183b689df1cd453588dd162a14bc41d81b7038621c42df871b02c60e2a113cb051622025c098830500d2162437a421396262f8c0188b1510762c6439a8b1711ba29ac27c8b050a3a2c2c3d98eb312a21c7472889651dbe2c4429782270b420c141f2830d06be0e3c582805d162a2c5c20d8293070206dc2aa81c3030611fc1d48805024602b408484ef020e21c4109438f826603fc0f58771132a23fa109c38f0425168604d8b10844f366c66388ef161610a400587b3160a32c40188b15162e0c047a281391ece3a7c7988b1312f625c44be81071d96353c21182270f6e173421984e30af219dc0b685830e06163c26a822304a615847af87650e1217e449b86c11b8d166e379864e876f1c0c2fc858f0e12194a021cb1707020edc23f8183036e010c35645919d3e1cd4535871d11ba295428e8e511b36331c4778b0b0852002c0188b15162625946588b0502720b7c6a78423044e173458b84330af21edc271860d02da2484175891116320c047a28f671dbe2c442978f311d6616445a1871b0c5216fc0b785850b061c0c2c784d50446094c2b08f5f0eca1c242fc89370d82371a2c8c51d0e6a29ac38e8b0b163220ec3d98a6b07820c3449989950ee11616765897316163b2c24289750fe6144a28ecb1312ca32c439a8b1711ba29ac27c8b1900622c541808f45198e23bc58281391ece3b7c74f8b111e622c3c73283ff05be353c21182270b9a10cc1bc8e510af215fc0b6851d0d361a5c2c28b170836) (ReplayFast.packedGroup 6 0x2e005895f1625002e589800b1366198c0218031162a2c4458c852f107601342768053010616e4363896112ba030445b85ad01ca09343dc81bb11be16ec2d9849100be0e5c32282250d2a15544d184c5069601fc53585030f2a00c458a8b110a5e024432d871b033a06dc0e081b903f9020e029804300622c5458886c70e01014e005877716150136587800b0c0a2c4c3de400b960a014c02e804309da2c640188b15162214bc41d8b13010602ac19b800b012e20dc06380d50d8e25844ae85ad1176039424888df0f0e168c23686070cd9002e36380a90f761ee412680a300622c54588883b1632010c5828053010602ac00584210a5e147c25083970ad60294582833700ba13b4588846d00fe219c0f38471054629ac026800106b2199a026c48f009a2c1419b81c50e4204aa052c639014a276c4b7878701c902a641d800b0152029423e40a98086028c02984ed160a020c02e833703ce063c41d800b16261dc436282990fe902963628638809b11c45888b15091e06cc1c9804d03d606dc1af86ad01960fd41f7845d0b6e05c411883d4814700c458a8b111632010c5828053010602ac19b84210a5e2c4c0e781c703a220f413887b508e200041ad84b306b2028c052804303a220ec0188b11162a2c645828083015620f41ad84210a5e073c0e387b50966116c0b885110146014c138847106b20a0c2ce8001066e01742768235015209343dc87bb072e1abc072876d0c160a8c0e2812501ce2242054c1d1160a23a42788769038a182c1518296814b06dc04b80c70cda22ec46f85a28107002c58587b306422c4c0ea862880cb1e54433405396222c640218b0500162c4c58780a500a6234c05583d1107a0cdc41d80dd12c2128a029cb0500ca2c3c0188b1516222c6429780430842029458989610a3e15bc19b80ab00a626bc005883b01062c4404b8021161e234c5828337098220f41ad859d07d619b410089970646036420880a8810704241ad80dd01061eac02b81b3037e18a2084cb1100ca025c5878b1900622c542978b1311a625844d7800b0cda265c33584a281530d9c0944065961e010c58c80a500622c54588852f0842147c5898b0512c215bc19b80ab00a626bc00580a900c903760dd80dd036605c40ac40dd961e234c4d788b5037619ac39981b30b46061c470812c80cb2c3c4698b19162a14bc210851f162622d441d873502762a0c25a84a314d6019425d805f0cd61ca4245824d069601fc4b783970f2a0b342aa81b70ffe0642054cb0f11a62c145888b15039e1304259883d06b616741f680a3017e08040db828306460144208809b058219b4201899706ce036409340a580162c3c58587b300c9020e06c875e80cb20ec2b940538d8e2c640328b05066e2c440218031162a1084005852f10762c4c457851f049a2c3c4d788b50e6a04ec24c805f00a6251a03cc2530445019658587b3161e002c58988e706422584251400b8e6a002a025c22f00060fca005cb17160a2c640188b1500862c4441d800b00ca044c400865d0e4a1e7c0258079160a02a441b80d5109501e632e8113162e10842a78293007614441c9817102b209c2025cb190156044c41e8b170a9e0cdc21088af04ba0934342859f09e2031c02540658d8e2c640188b1500162c5c0218b11084222bc126852f1076147c27382a10a9e06341de8479093207cc5898b0f135e00c458a818d160a0cdc2738421107629ac262805304be0aa42e9805f0382081430d40538f0e0e8a025c3b30525002e3638b0b0f662c140218031162a2c4458c852f10762c4c4a8804b00ba002c0988227100a03744d1831b014a01940348a6b11ba0c341ad885112ba23fc35781eb037e0e4c0d9400b960a012c02e8031162a2c2c3d9883b12a2010c5888b19162629ac46e800b1346168c3358053061a0d7c48388ff03d601e42018405162e00c458a8b0500ba2c2c3d984e7084220ec589801b03b6060c24685550a8e152c23f8109073618a436e89250a220bfc4a58725064a0f6a03cc283036e0f1403c823502de18a2029cb1700622c5458c852f11ba20ec53589a30bc62c1420180830722017458587b308422c4c3928499044a059c09980dd0c521b7428882350606131441e8053064d002e021804b162e00c458a8b11163239446cd8cc711de2c2c214800b160a04e458989651962041c2e684330af229ac41d87b300ba3acc4a883011e8a3b7c74f8f3103460d6c1af826d02460a0c0db880501ba04746e387251a9e06240ab800310763b2424283df0dca166a0abc1570d821fb42bd8e59126e05b429385f90e061c242c787651ebe0b6c11182530772188c79b86ed1d7a3a9c3d18d391045068e1e08b1882df1b742544167962e139c58a8b13052606dc3a58555000a12e42e388128107017458b84e7162a10840ed80a30a8e12e44178082824729ac582805d00622c5458587b31076254458b84e70842076c0c1848d0aaa151c2a581090812048c048816702e212940f580ff021a1c94446416785ca12e441785b704520872091c183107a0d0c24c4109960a017458a8805024604dc09a80ad021216dc1728171111a14443b183f88097012c74f8e65161e00c458a83ff1ca2366c66388ef161610a40058b0502722c4c4b28cb1020e173458b84330af215fc0b683fd06023d1476f8f311d66))))) (q (q (q (ReplayFast.packedGroup 6 0x60e04d83170a7e09f20a4c2330455002e0058b0c81bf033c06f8484825710841b540e78eca0c82060cb0d00162c240608b0b0e4a2c1a060cb1312a62c4c74f8b0d00162c2417e837f198e24246a6895f12ca32c421181df018204ac586896506fe331c23088ef0e82371c583880b1116232c39280e70dd22c5c7a281490fda15ec18085ff118211bc798835d034a19940c1412b961a002c58482fd161e0b7c58340c1961a002c58482fd06fe259465881df1a9a257c74f8cc712122c1409c88dd0e8206e46e38b151e5e17b4453819d0fce072c1ae8f4513aa399c54586af0b9e1a2c2d18d9d0256215c3b3899905921fb41ba8eb31ac6105c38986770182256c23c8d3b04b6122a0f2cb0d11ba079430742fd96260bf4586800b16122c1c393883b09321ee44ae86af09210f7e3ea83de8963256c365881487bf39441cc42fd87be2c340058b09161a2c1c41d8bc511ba29ac31c86c513b60bf442344a38ade13a43cb44a18cd611121efcb130d8e254c5888919162d0c861ef861906410fce1ef832187e60c82205cb151e5e0d84205448d962e3d14180840a87f73af437685390b0e150c2a983db05b60fec111432184a6088a0f2cb0d03ca1a8a0c1cb0d10761d042ba83210ee219a433f838d0fee060c3bd85a88917394420042a985522c62160c5f905820e4a242c0cd164506165828663030911fe5838a710f3a12f2205c61907be0fcc205447d91ba17aa206cedf0afe256c0b685f9081911e676f81cd0f8a1032239c1ed01833b7c2bd88770e06163c1d9822304a601243b287090bf203044ad446f9dbe0edc40a81cd0e06163c1d9822304a601243b287090f8a1f4406087d4881b1c0c2064195832a2c1a164c12d1a9a2c2420982c883cb19a433581e485930b2432687c8832b16fc37e40e9998a34e440e8941198a2c1422180e9124d024658783ff1d3e1f4c04841099a7207a458385f907263b2476583fd0c4226440ca8108845708ac0db43fb84a60fec1dc414d823e053421585da88db1f44235c42b0eb9049e541812688d31d1c36c843285430a847984461925223ca22cc13905fd10ce3d38945121a1f2a215c11f065615921faceb304c10e4e2fc8285084e0fd2130c393050a3af4130441b8416150c45e873d09fe154a054c70904c602a21fbce65161e1f541fb44118ace041c2e68d39058510362c787090eca0ecc024840b84a6088a089c16d10ee24dc7648ecb07fa12c440440a98152044c58a4401873a25e2089cf3102250fee7ad85710ab1044e29c85870766088c129804902260c047a1861887f31bb41ce89791d790fde1ff896a80f325ac3e883a3050a01e21face9f0fa104ee09d855285cf0e3417343f39eb60ee21d1ceb307450fbe2b381070b9a0b0c3f689370bf20a147648ecb07fa1f444c881950d520e721f5c7a7027d0b9e36a82e680f31c0c384807881531fe42c983b30446094c02480a9022501e63b2856307be012403c435183c23ce41a842db9ec20b6a089cf6102250ee67b083b887bf3d7c16d40499ebe044a022c04900890f7679c8f4887b73cdc2ad43b79cb624121d9cf6709a90ea6413852687471604293416d82da149a1cdc8270b050b0e1618400873314ec34343958a763aa21c9c7e51d5107ce0f98b0c8413192c104438f8daa13321c0c1f31619039e0738b0a814b237c05240a38856028a031c063161908b638c822c834b042c0d24159802e05621b7c2430ad10db62e5856886cf34e41b64359951600220c8c19116190d0e58b884d1612221c3b9432d8a6a092c43d891901450b9e17381b482d33acc0b4431f9cb624ea041c9bb0105010e58b8f450602163c3b28eb300850c6e05a859c85ff0bfc58940a982ae02a217fcb0312ca2c32173c6f9063d0b36324849d023219bc29e423b823e08ea077ccc7160a22f407742c985863692160c11909090afe29485470e2d0ade4ea8748855314a42a483968543055c79742079396081a14cc679127e107a14bc55111290a16206852c84eb0a446cd426f8fe2185a0fec66f03f9097e69c8b071ca21ec43ba88310c3e17fa12ecd871a72366c2958b0b160e22fc3544251849e0eaa11dc32b05921782117c6c7118508b65818b0d12ca2c4a114c9111201089e58581b50daa1be4122421d84662202109c629162508263e18912840b29e442742019b0e34e411f8d8f160e0db412787470cde361c496874703fb1ff40ca41f986561f320f9c84303b71cd436841c39b0e1dd408f832b020a15940e141d5902a196408f832b0aca1d1a0e1c13d000d06e63a08a6114fa1c720d1c46b08de11820cec8d5073104fe282892b042103be09f80ee83231c9c37041899e7209420c3c94b0f5d060e533872b14b505be2b1859306c23d120b3c9f51041055e18086fa82770d3c468412d8ace250a095c8f30cf504a64cc832c824f0c4c3504125960a331c09c836c824734e411f41139ece1582084c70d0d7d039e6ce891f057e1bda072c95d162503764af86c7115d030616f8e6681533cbc30c40a58cc217c2021cf5f1d7a0b6c37682091e6e010a051c4350836220a04bc23709ad012e37681470466012a048ce9f16221bb444b8ec91d960ff42a183f7125e1cea041c8630b85002e58989530015014e1128498809b168c33586288017002c58340438c46162a018c3f11645) (q (ReplayFast.packedGroup 6 0x65e260859483073a7c200839d050a0e8c384824082bf13c458b41099e8602344a98b12811b028c7338b0f05d206a425180c106c60ccc1258d8716223a7c29a874d030609fc0fb8319090a0e0c18782e1160e34e46e384911b3a2c246a7851d03d2089412d87ed16263acc1218109056215342a4850b0bc2023421a8b0703820a9422083c0811b09b40db870d0d12086c04685e9162a3cbc25f8f550e8e299c0af84ff0819042625182e90182092c1b18b110e9a121418c849103522c4c4d9810909062c1c53389cb10da23740cb89968213128c588853504960ddc25180c104960ba41b18b110e9a12140d482e11a9e14d469c81e91b0e0e0c6ce825b0a3a026c6e387ed0486028c33b8b09063212441128eb31d3e2c4c58a80c3028e21dc58782a5036e3cc4583830f03ee060c73383330a9a15242f0810909462c44060853504960ba41b1874d090a0c6458981f713ba2c1c53584a50b7618a2084c8dd0d8e125c1f483f11ca22c8c30782d30a221d440388237098a32c440a88671dbe0d241908109198a1c0c1d587090386094a1bbc6c705ad0ac621a80c104960d8c588853501361d3418c8491044a2c1c1c181f704fe0ac41bb81b7054a070403483e308830c342208b1514ce1342241c0c104960d8c588853504fe115c15286c70781094e24583fa81470ba40d484a311ce120c05182e90ec206a2051cb110146121458b8b0711b2029419f42418482094a241c4830a522c5c5838a830f7d120e58a84a711ce128c05184831621129e58b831d160d028e12585350d8e13c424280a3160d120e174876103510d3640e83aa868f1d1c6e342e985d22c444a98b1285d3129c157c4a3054a026c29a86c701890a964d188dd0b462c4a13dc4a3135e254c3c286c71622268c29a809b0189091e4438b11015611c429a86c7017506a61578b17048e2c544e58b13090a128c46e8a650aee2a042d1819781820d8c125899b133e266458885350e9a07dc18c8511160e1244252819711f206a2123c27b054a2c245898b05094603041b1824b0a62149c0618247036e20dc075848f12a61b1c2418b10854b12141578b17094603041b18b0504960a94157857d162d0a9658a85310a4e030c0fb8319036e2c1c24881c109c2215c4348b1311ba29ac28882a50b460ba43cc8625069a238447c899f133222b41a3427b961e12141578b17094603041258b07063a2c5429880c3036e2c4c4a9827a855f0abc39a8b06855f128c060854f160a0abc5888b1311ba266c2d145298d8e13ea157c363049614d43a682ae8a4f092c33842af87060aba290c58f0e123af437680e68a3f1cb46a744a386fe2c4a0c9c0e30b8a064c444420f960a331c09c820e828b051433e80f6890b1cd458343dd960e2a0c36286a084f703045888535161e26bc12588e7057202644a4827b02e20f742a78b17150617d43df88e10d8a265a1eecb11161e239c1ee824b070e232a1eecb170d8e0cb21e2c70901cd0ee6331849085431b54031422387ba0fcc11182a10ab20ee20eec1dd01cd0bc629c83f285b717a423441b180360f120d7c2f107c906960d881af034903fe58180d501fd088e16d822286270c6434180fc82130424589425f84be1cea03cc48500f10b9e18982e682a7054c58642d982060b6221ec95f16310f1e4e7843c867b0cf4251439387262c4a13ec00b04f904862ea81208593361c16443b38c2a172c1e34229922e08a2129c7650093163c1d980490447094c111451d9612002c44c45039612002c6c385dc84a71214129412b890a04aa207c40f1631039e24280e687f712141fd440b890a102a246c48509190fce24283f288e71214239440d890a1032154c485055102a624280a885b7121416d432d890a0cb21d9c4850765010e2428042845f12141174415890a105227dc48511850e5e242839686d712141b544f9914a2c62278c48510f513be24287b489d3121428f44e3890a1632193c485064d0836242820c853b121414e44d792be2c6226ac4850a41125e242849685af121416b412b82562c62096c567123e238c09681d30016361a266c5410d011306045882a890b257c589448386b60f02062c0c507d103fe14181b7007203fa1b9c2cd0a850bc604582f0855f092c1578b07161a25241b940c181820bfa23cc5430aa6106c1958146879f2c1c42188da848f091c1e7446f8c420af20a9c6d109f6054c36a4461886a1e82083ccc7020d103e4af8b12878b006435e83c50b810fae2768634818b03141e043af962e13d4241437f92be2c62190c00b1b0e331449485e90f9603a215ecd8705790bf63e5874703fa14aa178c3e9006a01bc33a42d99616045420741c38a6220746c38b0b1b3a0eac34481c2857b1f440a6848a82872c14585862f057a050c17842bd960a2c2c3178143013d09be15e826f16150b263d3813e81c302bc06b80e1164508ae18c82c880fb020403e82768017002c17f4085810a08aa164c6c9160d09f609f8b0680670b6401986c284b7074c30a86f711361c32115c0a104ed07f61a7887c827f361c28281fd027d077e6c388ef03a6242430a8d4d16122c1c69c8467103a0faa094c319107221143918693025106e611f85e90f92361c0dc834883972c1409c8cc704020ebc0dcc00b1a9906963788b0c833b2c3424c85b10632184a046c08d1165) (ReplayFast.packedGroup 6 0x3a7c2938b0b1b3617a43a3857b00f6361c2f784430cc6218413685a30d8e21fc06a407b8eba0edc258807a81f3159469c81e91b0e074c30a87ed0b9600a458a83011622150479882ff1d3e09b40db84330d1215ec6cd8e51088624dc47e875d030503560378594815302a403c8b0c815301cc6a78d3903d222f43868b0700d6361c6588349015210cc6e340a99b8e23745838a6b162202a458387310e7218a458940a9910a02a458b86c7065902a645e8b0700d6361c69c80731a9e32c41a48d9b03d21c340e9861505923a7c0548e51126d02a6583806b14d623740398d4f1dbe221458b8eb3162600a458a83011e8a22f46c38d3919620d2422181e903a61c3430a84e50592090c2bd801b1e623a7c0b6870300921d9438485f911820d3c3ae83b700f501e64b28b1280e723745838d3903d201ac6c381d309ca0bfc0148f31162a3a7c233872b05be11f47338edf09f201cc658823f0c2a01e4126824b0d36149410d8dc71b36090c33b81cb12b612b403d814d0482394431040799a7207a4583806b1b0e074c17f88dd08fa2c5c53584f900e632c411f86151dbe1cac52b80a90ede00a458a83011e8a0b7c73384671e623a7c5898eb301f22c2c6cd81b902a22c1c2338d3916220bfc03588dd08fa2c5c53584f900e632c407c8d9b03722c2c58981e91b0e074c11f86151dbe1cac52b80a90f161dbc0148b1506023d1416f8e670a82026c7988e9f003600742fe80d506321a7c3a68171043e07ac08780d90c2600d40808dc901da0ecc3f68e51160a33143a882fd049e075403c40d59a7207a4583806b1b0e074c658823f0c2a00a458a847d162e0c047a282df1cce1cac2338a6b1622150417f8f311d3e12a40fb8dc70b7203520a8c151160e119c69c8b1105fe01ac46e847d162e29ac0398cb11b3606e45858eb3162607a46c381d3047e18543958a570f061e243c5876f00522c541808f4509ca150404d8f311d3e0c6434f874d011605c40a38195043e0b3c3e781eb048a141408788191b921d1c2394151871616fc27f87cf1b8e16e428283b30b961d1c414895b095a01ec0a6840c821f168c3f5822081f32c440148b15160e11f458b80dd162503561d987ed1052072c4ad84ad1ca201e2054cb0714d623741cf847d05be3b7c03980a9085a1cb40ba821281a7268c0d740a9996234e40f48b0700d6361c0e986110c2a3534733846709ca0bfc74f8cc703be090c33b820f12b612b4445807b80522c5458b83011e8a3cc4728818280e72c4c4128b0c80d7002c58480c103ca2c62014c029081d00b62ff88c110b900a60148b0d160e02a442f80d30f222c445838b0d018200b403982ff00d602a403d853501361cd41c1808b01fa0abc14140d394ce19ac334870511da0b9a035c029161a02a442f807b1622030429a82ff013601cc583873514ce2c1417086630f2200b404580fd006a1a4c03581b70e9e2c4c00286b5092902a65868b071616299c39a80a9162101ee5888535161a00a40398b0714ce081c58b82ff01b201ec58280d301aa166436380f91616092c27840f9818214d417f809b160e1cd4533810f10be1b8c36883830e0a1e443f382b70d3e042c016817107c2064c0f5876b07a901ee3638b11160e2c3439a802d00520bfc1708a67040e036404d8b1711ba0e7c15b832d13a62c2c1508b1302a2175c0c94073961a2594589402d8e6a299c4d1835d11ba0adc357897e80532374583807b161a1cd40168a67110a1f9c52a82b7086a274c3578b13160e1cd417f838309ee1b84588809b02be168c4d184d901f200a43638b110a6a026c1f480c500e500a65888b09001614d404d8085014e01f4045847b0902096412b843f0a1e08641e080291081057e01a89a30b462c4a054c24b0a6a237452a86c702bd01ee5838b0d00f62c2c588824b0a6a1b1c0af407b91ba1e3a016c02d1b8e2c3c5868b070e6a299c588831d11ce2c5c230807b1616019c3f68b131a72353c5838b0d0e6a1b846588349047e0364368884510722c24005802d0a3a019c1b78dc7161e1fec54488e712ae0c7458b8f451cca2c446c38e9f06ea1b1c1968d9b0bd211a418381cd1ca20ffc31087d1050a3acc75e8edf0dda02a203dc53504961b1c278402d961a2c1c01688cb162d019e584800b1b0e140c69c8b0711c6185437086b6805b01ec06c802d13462374033402d8d8e00b203dcb090016092c5858257049a371c58680d9162214d417f809b1b0e140c6a78b070e6a34e474f81e30a32089c4628791107221146588b05198e049441488631dbe08fc09c848f0586097413e85cb07a20edc2bd8e51096223742f68f451626168c336899906b6105c12940678b462c4a027c48f07c201dc03d869c805b2c2427a8b0d01b22c4429a82ff01362c1c39a80c5005a0c641c1849116160894278854f031a019c218804e805b2c2400582ff07822c4404d853507d2031427a8b0d160e022c13c84c102e2115c02a802d05a61af40bd873506e202dc0f78b13074e0b74314892105d505ee0ff836902f605cc03b85f3042d00b603d802d02e607640eb4079960e3a7c310818300f2047c195814d06c6366a129cf2f0305057e21a89cb02bd090674f8b171e8a0c0403c42279b8e093406082ff160e018c39a8519160a331c65881390401086e17f83490a3e1d620e1c85f044d))) (q (ReplayFast.packedGroup 6 0x2c340ba81dd0ade39440608d3903d22c1c6e38b41061e0c5c58a85311b0e00c472882ff018234e45838dc7161a2c542988d8700e22c3439a8b0680e31b841c18cb101b2198c11f81250eb211a410986210916366c3e881510d1220dc082403196160ccc34481fd0fa2188403581270222184411f8d4f198a13b4658870d01ea1a4445e8071048e1b1c18281b7055200c20fec0c105fe2c542988689162605d40ee856f062e07f2109cd870bd211a4237420796262c1c58682071616083c1038d9b1616077c5888edf1d3e0a5c17f8dc7018234e40f48d8703a60de472882f5160e077458981e50fda18340258751161a05d42b78b1508420c3c18b83190a623cc45828cc7022217a40ea8079050a1c0c3848485096a23745358383045a05b4584805d03163acc1fd420f8cc61f0c1c1895d0b59062e4758959028e230459183cb026608cc44f818a840f077c74f8b111626012c17f817503ba15bc58a80c1062e14c434481fd01820ccc72882ff1b8e2c1c69c81e50fda1d440f48d8703a60de417a8b0d063215fc10386210e8e12144b28cb1047e049403588610771081e7598edf052e0bfc0ba856f061e0c5c7988b15102a01ec13087030a7212d41fd85871d9223ac19780e71e8613ec24483d7083107f60bd8549070d07960608d8703d2074c30a88e3022208fc6638cb112ba08220efc953162505b65838b0d1e622c5429c819b0b0e1232052ce511b0e1dd4215825e80972c4c73381dd009601947a2404b962a02941808f311dbe030417f8b0d02ea108473389531622371c69c81e91b0e074c1bc8e5105ea07743488cb1047e18543f6860d0d96053c3318b050272331c10088fd00f61c0c2c7866b1d663a7c4b0856f160e0c5c18c80dd12ba18a458585ad0f82126411582251612353c12e83ef08021c2475e84b5098a039c1b2804b10cd053e5868961160e2c541178b0b12ba05b2052ce6703ba019458b40a39b8e2c346c38d4f09fa0eac3e0822a80cb0bfc5868175160e0c6424284c514d62a0c3df89dd0d8a0e0c2488b0b044a028c5898629014a1114175814f160a019458441dd962a05d421086c706d5070e76f82c1038505366c3896b029a0e62005cd39047e2c1c1a481dd001610a4584874708ce1f220eecd87015107666c3892704021884236848a8373366c6c380e90371075e2c98222839b062458a8f2f06c205bc0e5c3db07e5070e384802d01cd06e66628b050eba07f412e419b94d61b141774121952e04820cacd87086611ba0c9c53509e50636583825d196214620c2c27716f60a020c1c937039901ee5898eb300f505ee1e483cd058a2d0442d41758052254c589414b83862c2a099c133029612520afc487129503ee06c865701f505465848d4d111503e607c8b12825b2c4c07cc12d162e03e41258b0d02a22c0c5838175162a14c4487895d070e057c2d6829b070605c4335838e82eb2c5c5868b0f063a2c1a0b6c5ad0705057e1258953070e23dc5884151961a1a44587412d85fe057c0a880fe824f119c6ce8dc71b0e1d1c03581b9022232c41798cc681ff03e46c383331b3a13ac5878b1116262c343488cb1025a371c3f6836f07fe026c75985351d3e3d0c58b824b1dbe399472886970ea201e40ba8b0f16262c344b08b17025e2c44055813901f2361c1998d9d09d62c3c5898b0d0d2232c40968dc70fda0dbc74f869700f23994728875111a625841ff809b135e3acc29a8f43162e092c76f8b151e62030c3818b071a7208fc0358621021e1c243b285930d8e03fc58b8b0d02da2c3a07fc997080e19b432d835b024e0cc414f8b091a9e0e141a480ff012200640ee41279ca22c3c1ff8b17116a3a7c7a180f91b0e399466387590a5602443ae82230e76106c6a782e3024d05d65828cc5030a198c19882ed0d8e353c06283210c42043c384842f02ea2c3c5868961025e2c5a0bacb151e62030c3b28b071a7203a42fe8593049e1d74048873b08f2088a0b6c66b024f0cfc093415f92ba2c4a0a8c9531625043e4b5839281f32c4c06084d680f70e6c1d4842712d901e674f8eb302d901ae5858d9d129d01262f4834680532c1c58688cb00522c546e38d3903d22c1c0358d8703a601ec66381110c2a1fb4024836d05fe2c1409c8edf161e2c347328f3107fe01e46588201095a09047288620815334e4583823f06920b6a03dcb0700922c3c4738b0d00522c5436388cb0c1e181458b819b054213ec5854073962a36c4337826909990126024843d162501260398d4f161223745838a6b1a7207a40358d8703a600a47988b1505fe3a7c76f80a9161a1cd438e88c70c1e01e458b8f45086a32c4180823f069218546e385cb0fda01ec011811f075e2c4c7598b0b1b36051c2f484690af6103443b8e670d9e1c0c490827b00921cfc33187650272331c384825d063d01ee5898b0700d63b7c05488dd14d62c344638b171e8a34e403c8cb1047e01cc6a783491b8e03e42b2807b1a7207a4583806b1b0e074c5868079196208fc30a8dc70fda172c0148b1511ba29ac4638b1706023d1439a8edf00e6353c7988e9f027a1b1c27d8e511616366c30683830bd2198c3a38cc7126e23f412e818280f702a4583806b0aca34e40f48d8703a62c445868079196208fc30a8dc70fda172c0398d4f069200a458a88dd14d6231c76f854105fe) (q (ReplayFast.packedGroup 6 0x14c41cb80d7025615ac2b7827902e2124428886d1044a1da458582b509f60ae414480f909da0eec03280c100620bfc04d8b15087600a4298839701ae04ac2b7827908920f041f386470196015429b406580ca0bfc58a84030c8e16dc04b4065834e1d6a025cb091a9a184439386c700620bfc060809b162a14c413c81710a221e6469c81e91b0e074c1bc8e510c2a15e4233808b087600a474f8f311dbe04ac1cb8dc70ade15ac06b87ed0b721b443068cc7161601ac40e82b509f623f449b83ab0476012c7a180f916263acc03d839d0e06163c0e1405582920154339404b85fe2c547aa83a50892191c1e04047849a1dc2018c2ff018234e40f48d8703a60de46e3803104ce36c41258d9b0dee1fb41218b0b049a2c3458383191e622c5476f833500c6353c5828cc70a1a394409c81110c1a17a423488fd01fe1c0c24288b90ee20634658839d029a0424142870900ca011c0938e67014a012c58a8f311dbe0bfc58680c1160e371c6c38d3903d2074c01882671b62092c6cd86f70fda0c6419a8379048639443068b0b049a018c2868cc7022217a423480ff0e0623f458281391a9e12140c6839d029a0424142870900ca22e46588771008e049c73380a505ee14e42c3814f1d923b2c1fe8b131d66264419482b30836072a025ceb307f5011e0a7816d16223b7c06082ff1b8e2c1c7288d871a7207a40e9803104ce36c41258d9b0dee1fb4585824d161a0c64031850d198e04442f4846911fa2c1409c83351a9e12140c6839d029a05d45848109050a1c2479883790486183407f8703009609ac1878317162a14c458b8043008e23ac4ac85b71199053e0328edf01820bfc6e38b071ca2361c69c81e903a600c41338db10496366c37b87ed16160934586831900c6143466381110bd211a447e8b0502720cd46a78485031a0e740a68109050a1c243b88f3106f2090c30680ff0e062c54587873b05ee14e40a7416d92a62c4a0a7c587091a049e362886e8213394420081fb1d3d03fe72888fd01fe3a7c258807881ff254c58940eb81822c3c7328691014732c407a40659d3e254c589404b8096254c589404b81460bfc6e380c11b0e34e40f481d30062099c6d8824b1b361bdc3f68b0b160e0934586831900c6143466381110bd211a419a8d4f160a04e40258cb104ba0edc1bc82430af63cc458a8edf1d3e12c4728807911a6100438182850e12042458882ff160e00c4126824b1616018c5828319066a2c2428a826b04ae096458a8175084214c44248065162a12cc41e831b08b5019603280eb091e0c6c2cb4065961a00c4583824d0632019439a805280cb0bfc5838031049a092c5858063160a0c6419a8b0900ba05d42768b150a2a2c44051856f04d62d0418783170a6212d40328437162e03fc40641098e760a5c29c8587091a12145358a830ba21dc207fc4090c05028e17f8dc70182361c69c81e903a600c41338db10496366c37b87ed16162c1c1268b0d0632018c2868cc7022217a423483351a9e2c1409c804b196209741db8379048615ec584851502ea15bc135830f062e2c542988f311dbe2c3c733884909da07ec02e87d507be3a7c05d82bd00f2097c14282970e061c2429c8587091a12140f184b5098a014c40681e70812068c19780719e86039a025c031161a2c1c1258b0b0dc21cbc3998629162500c617f8dc70182028c5828cc7027200c41008071196100c60188e651ca2371c0608d871a7207a40e980a3198e044430a87ed0ea2012c39d837905ea2c3c1ff857f11a62c340ba8b071e622c5476f862107ee0e54589895307ea3a7c03c842f052e14e42c3848d090a29ac5418a5f0d8a053c1c180dd81f22c2a051c0a31625012e06e80c11a722c1c6e383191b0e119c02585b91116331c0c8834c81bb03740518b1281bb2c240388cb11a9e00c417f81750182371c58a8b05198e04e412e80f9084a213436987811625028e0188b0f11a60bfc58688b10cc605d458380ef029e257407f8b0a80e300c45878b0d0d222c4a025cb1301822c1c18c85b9161a1c9c2338031161e34e46e38d870d2220a41d580a307062574357403185fe371c0608d3903d2361c0e983791ca20bd45868175160e2c542988f311dbe07742b7804b1626077c74f81e50fda1d443068031040e01c40778b05198e037409c81111b3617a40ea8079050a1c0c38481090cae32c429582010c4203d46a7822b00b205b409387750eba0d3c2b68eb30059049e5838b0d0e4e0c3c18b8319047609fc0fb816b0a221e642ff40f59b3603d2084cb0700e22c3439a838281eb097405240ef841e2c3206ecb07161a01c406e82ff160a3b7c01881df16223a7c0258e511b8e03045838d3903ba2c4c0f287ed0ea207f440a82850e123cc458a8b0d02ea07a46c381d306f20bd4306807b0e063acc75e82070eea14c434480710ade0c3c18b831901b2195c658815100ba0cdc41b848511ba29ac0c586ed0a7205b42c38d4f128e03bc7a187c701cd037639a838280e300c410382ff1b8e030469c8d871ca22c4c0258b0d1616367419981fd0eea1d74038803103be2c440258e511b8e03045838d3916262c2c0fe8b15161a361c10387750632198c2dc80dd1a9e03d445e83ab0692259465840f5962e042417f4071960a331c09c852b12ca32c2018c1df1d3e2c44589804b05fe) (ReplayFast.packedGroup 6 0x146c28b80af02fe0c22023c04316160bfc01a80c1162a14c40188003013609e40b886690cd625741c740438006195c3318b1505fe030401a8b050062026c21d80290a6200141cb80d9035e100c095856b0ade1dfc27d80ab051a0a1c15d8b1701f21bd426d847101da02ec39a83dc800b000c32b8cb10ace0bfc33181070b9a0de40608d870c2a2c5401a8d391052049409f8243013600c43bf8531011610ec5828139198e00a474f8f311dbe09c475982fb1ca2051c30688770e06001475e86ed00860ae43e38dc7040224dc2fc87090a72158c46e848d01ce066c4268f42808700c417f80c101362c5429880350116000c3bf827105f6051c76f8eb3000a3af43768f310cae32c42b38663020e17341bc8d870c2a34e44148125027e090c5828e510c1a3a7c43b87030272331c6e38201126e17e4384853911ba0fec2c3848d0336049c04f40059b8e000c3318b05162a195c17f80c1013600c4728877f04e20bec0148d390a6209e40b8808b087604e46638cb101b2108474f8d8704021004002856f0ad6141c0a88057008619bc1998047040210041998b0b1b3609743e781d91a9e048473340479b360a4c73281d880871d742958d9d1b360ad4030828f012a07141af8137017a16dc2314005818208042008d391b0e1354021852b0eba0d3c3fe83330aca09740028a6b11e2353a021c2751b3900d636380030cae198c060824b05fe2c1401480d91616093458a8421013600c42988043080e196c26c8035026e04d4141816b014e0b2c25582e50b6e133c265856f053a190402a894b05a1010e17f80c10006195c6588663160a331c58a8e5100e63cc476f81071b0e159c2e686150d362c246e3837903da18341258d9b0bd2353c2f787cb01fe1c0c74f813904ba100449b82850e12015402383c10806101404d853107ce0364014842100e236c46d9834f042a09a416388c108b6117426e84b500fa010c0938b0e80e30304535873505fe000c32b8cb10cc62c146638b151ca201cc7988edf020e361c2b385cd0c2a1a6c5848dc706f207b4306824b1b3617a46a785ef0f9603fc3818d391d3e04e412e8401126e0a143848055008e0f042018405013614c41f3839d11ba2c2c12680d900521084018807101960a0c08081eb033e16bc00382f70a72161c24681270d8a2c3c102892314be2a040d2807d08b605c4252884506ea3acc1fd407185fe03041e0840301362c5429883e71dbe195c6588663020e361c2b385cd0c2a1a6c74f8e511b8e092c6cd85e91a9e2c242f787cb126e0a1438484231616095c12c8b050cd219ac01484211e623d5422e84630ac605c425a84b9095e12dc14e80cf1d6620bc75e80a51e62158c5848663160a0bfc04d8031162a3b7c17d8057028e079c02186ed08ee01c2052c7e30e16000443a838f01ce2c5c1c88090813f353c73380f480fb2c14584805d01b6032c17f80c1013600c458a8531099612d425c8447105e0a74406830304ee02cc06f40559612030412c82ff162a00a4210809b006214c40b5807d010a029c02a826505ca2cec41e84af042d01ce46e8dc70006195c658856705fe198c08385cd06f203046c386150d3607b458a8e510c1a092c6cd8b0b049a2c1409c8cc70052108474f809b006214c47988edf10be34e4100852b126e01e43818073003615b40b580a705961d7422e82e5048a10041868a6d0dfe0a140b0870909fe12d4021407380060bfc58a80290e4e092c585885f066a211446e824d0cd219ac04d80310a62011c03982fb033a1f8c0f58001029629ac0cd83590e362c5c0d5865e80e73cc476f8dc70006195c658856705fe198c08385cd06f203046c386150d3607b458a8e510c1a3a7c5828139198e00a41258201126e01e43818d9b1a7214ac46e8421028e3acc2fc870903362c5c7a2830100e6163c3ae83f901cd011e001865705fe198c58a8b0511ba036404d8031061a0d7c141810103d629ac47f40039626000c1258b0b04ae093458a853100521b1c02382ff1782026c43f843f07b2217c5828055012e23742d14097880e19b432d835b0506123c189406581ea0bda02acb09162a108417f80c1013600c4298816b014e228c13280570fc5000e0018b128097163c1e2400381822c5429880290d8e371c02388431962159c6c381d306f20bfc72882f51a7208fc30a87ed0c1a0e5c2aa812b0ad600c404d827902e2022c3bf843b1782211441c8e9f1e623b7c02a893700f21c0c25a84c50976130c46e85a3080e1aac336865b035e0d6c22484c11d66123c0258f5500061af458282851d7a26cc384895d12c2158c03284fb1616050c15081330e7e2c2419c80f700be17ec066803b01c20a52032ca6b1dbe2c5c7a1849b01ce1bb4460837502b629e451881c911ea0f5202acd39047e15546e380c11b0e01ac1488d9b0bd202a43a384691a9e36cc3ac85250fae10b44ae809e8097030458a86c705fe34e4018809b0a621dfc728804710863a7c025805505fe00c40608b150a62022c74f8e51009617f42008dc71962361c45e832b0fa2188473388d30b46101c4ae81af091e2c1466286050542094202ac0c1162a00c417f809b0a62130435588dd0b45012e08f865b0fa2168c31088d31ccd011e0238d3903d2012c02386c700aa1ccc397862916250156060803105fe026c58a843b0052)))) (q (q (ReplayFast.packedGroup 6 0x20dc19e80ab05520b5c2b581b308e20d6c1ab83c1036e0a0c20181c510b60a8c119817c804f02c424484648023003402a8b1104e22c1c01481b308e20d6c0088b13005a2c5a012cb0d037e1abc4ae8b12801f003c58689651625003e0048dc700aa2c44060809b001a00a421085311612361c6588123001e2c2c6ce806b0496109427780c304e22c4c2b5856f055205ec01280ab03660d6c33688dd0b4500960608009161201540148425001a2c443698f43162e3acc6e38d870a06353c09186150fda394474f8937161a2c1c28e82f50c1a03fc298824b01860ccc69c800302ae3b7c66280e90eba04241428ebd0e12098c2c7831d011a399c00e88bd0bfa07840b481890445003e58680551622030404d800d160e14c40128271001e2c4c013808f0e6a0e0a013c5310006115c33688dd0b450096586805516222c1c0df825711ca1b4439986291625003e02a8b1101360034298827103660d6c589866d11ba168a006cb0700aa00a40048b09001a06ec00781cf004a009c238805b00ae2c2c5868061006e2c1415081150c522c4a030c0550052003400780091612073c013805716160094238870701b22c1c0f98b0280af2c3402b8f43162e0154588802901822c4c0048b09004e016c0e784ed06960094006800f08e21c1c06c81bb160e14c4001809d00c20154014800d001e002458481cf004e2c4c01284710e0e03644d188dd0b45018603089a1160618a4363872f0dbe0f9422b808d0e1e0662030c0550052003400780091612073c013802508e21c1c06c88dd0b45015e589824b0a9e00ba01cc055005213ec07c402b99620192013c003161a2c1c02a8b110182027417f8b0f0a621cd40348b0b0d8e009c3c6866300c619b41c1824d08ae127a013c055161e0ffc73280090a3a371c72882f50afe3a7c5868b070e6a019c3f6869700f23b7c0348b0b1b36353c45c8cb1001618843e882850e12098c17f8d390182361c5828cc7027203d417b804716263acc20d8543027500965898055005210840608b1105fe2c340f5809b160e000c53b80250072002458481cf037614c402b8b0f11a6009c4d18405080603cc20e88ff02ce0be44ae89610c5227dc1ea85ad005601540148009161213dc27383eb06220372015c06916161f0401684d3162e063c3778217051602141188237038218dc0db402780ae2c3c02a8029161a00245848b070006009c273831d162d009e02a802900122c240e7802b05fe009c21080c116222c3402b8061161e0ffc732851d1ca2000c6e382f50afe234c0f5809b160e29dc0dd8d391d3e353c6c38edf09921cd44b2831d0ad615bc033896119622c5c3f684550c520d2434b8a8914f6045436f807907aa129418c8845107204a407e8375035a050475985f9077a1c241318b0b1b36002c20f82a10c4202445828cc7008e04e41e180eb08f101a63638055005213ec096406180aa2c4404d80030d8e113a02bc6c700aa00a403080091612073c58681eb004a00e4015806d049a092c2848b0b00ae268c0048b0900aa00a458882ff01362c1c0018a77084214c446e8735062a0cec38d81670b46067c4fd86af07aa1c541d881630a020a4a02bcb0700aa00a403080091612073c0158039004a009c58882ff161a003c276806d049a092c5858063160a14240f5809b0a62000c1f283e9018a1cd41868057062a007c0988069012e014c37a406d80122c2402a802909da2c4406082ff013614c4001807300122c2402a802905fe07ac58880c101362c1c0018a770a62268c07982790e9a022c22b806d07da237439a81b702ce02fc064857704520c2a039c3e507d2031422b83a104fe06dc038c0a10102085a030c0091612015401484ed0842030458882ff161a026c012802b039e06ec58385310006132439a854508a6133c22886c712ba258431483e5041a13a4193838d0dbe100c0788b0b049a0e3c26980e10d762c5a02bc24b161609345838055005210840048b0900061ac40db895d078e01fc357843e80ab254c58940498012353c0608d871dbe046439e820a806b3acc01a4047800606240eb831d1e89010e6c38b0b1b3a0ccc02440318c622c0a004c009161900be1c38174805b00c4001400985fe030458989531622026c29a8e9f17c61b1c6c38d3903d2074c1bc8e51160e011c02a8cc7022218542bc8b0502722c2c42f8d9b000629dc39384671dbe00bc33584a111be16d417585bb0caa0e0c43f8b0f1cce168c3a7871b196220a40c98279133e266433685ff11820b240b884570afe1d4440f84bd08fe371c7978eb310ee205441c876d0ed6010c38185f91a9a002431087090532105c016856306a20bc2017cb1312ba2c1c0238b0b005e0b9c00140559616217c0ba8b130cc610b4314887f070e155416c4047800605d4589895316221b1c48c857d162d010e6e38d39198e044458384670182361c219806b032220a201ac39303f217e2018c7790c5100be4b08b12800b361c219862107be11ac0874003960e000c58889531625000e00189531625000e5868b130006195c17f866301822c1406c8b150052108404d80310a6200d421d8279011605c4002812b072e06bc2b585551346100c0218b0b008e2c5c39a88dd14d612d41d68283020207ac47f8901033e0f54252830d02c6206440b806d08be0ab4137815f005e) (q (ReplayFast.packedGroup 6 0x2c797853902de2c5c7a1840a803b00745834023800a076c586401d961a0304004834f001e007428e85030666366c47d8243004600946e38eb31e8a19bc00187fd06aa15b458988c10856001474f800b1e5e353c6c38edf1ca2183443b87030b1e009c001800d000a08f444e8b0d0aca2c4c17f8133001e2c4404d81f51262234c3008903134607ac07d80f70e6a0e0a013cb0f1cce1d4440a81c30c42259465880a8804b00944b08b12804b2c4c4ae8003161a00143bc800d047a2c4c4568ad51b661abc0da83530b7606843ab87db0fb216c2011c00314ce2c1a00ec0090a060ccc6cd88fb0fda371a006cdc71626003c5888b0d001a198c17f809b003900860028b0d10c2198c4678059132d00760078b110a6a2374363865b0b45003617f800d004a009c5828139198e26bc011801d028e3acc0018021003a12740058f2f1dbe2c340608d870012140c6a789290c2a1fb42e58b071b3617a40028d39103a11a42bd80ff0e06163c0078e9f1ca224dc2fc868f0e1232c4073825d00531bb40848ebc804f2c1400481390182361c2818cc71252399c1d980030042007424e800b1e5e3b7c007811f1d3e03046c380090a06353c49486150fda39443a8881500f21c0c2c78d9b000a2c1c69c881d04260a1438488b90056039a012c00d004600740a38f45004a3d144ae8b0d0006243c097402580163cbc76f800f0012331c49485030182361c1d9811f1d3e18543f68e67160a39443a8881500f21c0c09c8eb30bf21c24008c00b1ca2366c0048d4f125200140078e9f01823b7c5838d39103a084c75e86ed039a154c2a188b9014500360078b1102ea00347a186c7123100360078b11161a05d458280ab0012000c0068e671cca0d0c4ae890f025d003600780c11d660ccc58280090272361c2818cc7125218543f685cb004600740a380030042127408f80051d3e002c7978edf0afe21dc381858f001a1d1c5838367117232c2006c00f1d66008c00e81470006008424e811f1d3e002c7978edf12b617e438480e70dda3af43e88e510c4100160078e9f16222c340058f2f0012147428180030182361c76f8d9d11c62c4c75980111cce009458b8f4306c20bfc002801d0046047c15781470cae198c6588b05198e048c2f78043027217a410884ad12b639446e382430cee01ec2fc81d90e061482002c00f16222c340608b0b1626001433180090a3a140c47183331b3a361c6a7802704da004458780291a7207a438685e90a0a090c33b8003160e299c195801b004a2c5c4e582ff01360d847a18e671d6614d474f800b1e5e3b7c7288dc711ba1d4403585a30d8e196403d86210cda1c0c186858f01a2070a002c0090a3a030428188e316160ccc6ce8d871a9e009c1368011005234e40f4870d0bd214141218677160e0cac0018025162e0d847a18e67001e2c447598b131d3e002c7978edf198e20747288dc70086110c1d58195000a044c3ba800c8053009c17f80251e862c5c0088b0f01822c2c125800f162214d4586817500122c24001808d06c606dc3318b070e9a232458287350632148c19b805d0301009e17f80251e862c5c0088b0f1616003c58680091612006404680d90cc620da012cb0b1626092c2a7802e8023003c58881751616004458b86c7123100465868b13000625744b083be801f254c58940058c421d4475980050069003617b87030095002e17f8b13001a0154588802504ae09c429887e306b6026c3368001001e2c3c4698b0d004e00240018b0d160e00941258b0b0206003c6e38d4f12c209340318b05198e04e4075838d07623acc0078b0f160e3b7c02a8e9f004a03046c380090a06353c58688d3001a1f8c00089610b5a004465881230c2a1a6c6e3824b1b362c2c005830707fe394473286210fa20a14384851d05ea15fc07f826305ee011c69c85430051009e35785a2804b003c58783ff1cca002428e8dc71ca20bd42bf8b0d001a34e458380551d3e2c446a780030182361c76f802704e200e45858d9b16261a440f2896119621fb4005869701fe18843e882850e12098c7598025020604543e082a1160a331c09c80eb05ee150c023838d076200a2012c027001a2c34007805516222c4c4b0853104e200e45858b07000600b41ad84570366203c1a28024805b2c4c00680551622009c138800f161e234c586809b0a6219b402640298aa6234420d402780122c1c586805500522c4458481bf02ca05644728b0b16262c344ae8961004b1abc43c4011960e000c53b89a10b920f3a007c009161a2c2402a802909da2c44060809b001a1084298800f01b2198c582805d004a09c401b800d00aa2c440078b0d004a19ac01484210022005420a84c3161a2c1c0048b09001e03043318b0500aa00a40068b11004a09c4335866900220924589802d162e108400a84150ade15ac06c8087015a0964044805d09da026c2988003004e11441af845708961cd4407827f0162015c10e81b7098a01c202bc055162200a4583802d162e0afc58280091612061c3468409100a1f04314402780aa2c4401482bf0842030429882d70aaa0024584805d09da026c00183c107da100c013816b089a114c02b801d043a061c16a8835064a09cc2894057962600245848055005213b458380030a6206dc0f880bb11ba115448e8756806f2c2c12584ef0186) (ReplayFast.packedGroup 6 0x4658380051b8e22e400e80c11b0e00242818b131366331c49486150a0a26bc733800f1d3e1d1c4ad8eb300223b7c0138ec91d9626444bb8021160604e40048d4f162626cc658801d0182361c2818cc71252185428289af1cce003c74f874712b60034759801104da2c24587805d1dbe00ac6cd89270eba1f5424580350e1234e43d882f700122c2458989af161e34e4003800b1e5e3b7c007851d0182361c28189b3198e24a430a801d0a0a090c33b8e671d3e1d1c4ad80790e0601740158d9b004e2c0c09c8cb1160e073401280091a9e2c0c09c8b13135e399c00e89b3198e03046c38cb116122c3c02e802b1b360034008826d1a721ec4583800f1d3e3b7c00d8e5108f1009627f8e51009100860108709006a3944310402180163cbc76f800f001214740608d870a06353c66389290c2a007428282430cee399c74f874712b601e4381800d04da0014589800715aa000c01282ab06fa0084733800f1d3e3b7c24582f71ca21dd2013cb030272003c06080091a9e2c4c4d98cb100163cbc76f851d1b0e140c66389290c2a00742828243135e19dc7338e9f0e8e256c03c8703001a00441368b09161e017400385f90e12009c7a1802b1b36249c3ae848b1d7a1bb40e685530a861ec469c40278006001c1b0800b1e5e3b7c00780090a3a03046c385031a9e2c4c4d98cc71252185400e8505048626bc33b8e671d3e1d1c4ad80790e0617e43848563001a004413680e70dda3af424580218a6634e2008c0090a3a03046c38503162626cc66389290c2a00742828243135e19dc7338b0f000e003c74f8b0d00163cbc5848edf00320ff443b8703004200245848b13135e2c3c02e802b00163cbc76f851d0182361c28189b3198e24a430a801d0a0a090c33b800f1d3e0ff443b8703027a399c0038dc70e8e256c2fc8709002100867a18dc700421d1c5818cb112b617e438480250dda3af4245875d0bde366c0468337018d008658388b90009001e583801d162600140078e9f00163cbc004851d0a06353c58480030182361c76f8b171e8a0bfc728800700320ff40108b05198e24a46e386150e8e0bd4282860d126e060c3818027135e2c3c733805d0c4200ac6cd8eb3006a1c2445c8765196200c40b785ef057a3af437681d701ce0dcc2a940279d662c340138657196219a43358b070006237422a86c70006002c7978edf003a0bfc0ba80090042371c3a38e51001e3a7c00383fd0a3a0bd40608d870a06331c49486150a0a18340c18703126e17e43848f450eca05bc46e8019160e29dc588809b162e14d448c8d9b0bde1d740848ebd0dda075c07385530c92150c2df873b059a1c6c4888e66804f001c0078b1101822c1c0028535161a3acc0138735049a0e0c363806f10a1009e0058f2f1dbe007417f8b0d001200846e387471ca2003c74f800707fa147417a80c11b0e140c66389290c2a141430681830e0624dc00c8f45160e2c4c0068005000617e4384876502de008c1c081a911ba16c42d18845107232c46cd8863133217bc20b875d0052039a010cb07000a008412688c480432c1c00382ff162626cc00280c1001e2c4429a86c7004203bc06a40079ca2003c58880c105fe2c3458b8f45160e0074589800d000a3a7c0058f2f001214742818d4f1b0e3b7c1368007160a331449486150a0a15e43068eb3004e00bc2a78d9b005a1f0402c8dc70e8e20940778629126e03fc65881930c0a1c0c2fe81051cce104c69c81b904261f543ba820b05ee0fd429c81d6805b2c140028b0d10c2233a013cb07000e2c14002824d1189001e006826d162e2c1c002817500122c240018459005a006c0ae849d1a72009c6cd8007117232c2003cf4500163cbc76f801d0182361c00485031a9e07a438686150a0a371c3a38b070a3a394417a860d01fe1c0c2c7800f1d3e24dc17f8b13000a2c441a484430eba0424142870901ce0bdc0038cc700c603bc1268192805b2c1c00288b9162e0024584800d036e0bfc1418b0d02ea00b40078b110136139c5838b13000a14d401c8043049a1f04011862b01de18a4363883313460c4c33685950c0a013c08d80b7016a00ca021c005118a2c1a01ccd39198e002c7978edf161a00740608d870012140c6a78cb1024618542828b091b8e1d1c583851d1ca20bd430680ff0e06003c74f8937162e00340db80510056366c0828459005a09b47a28b13000a000c2998109050a1c243b2816f000e0bdc07381d70d9a1b5c30e802311ba23042d18553133208e439180831ccd009e0078b1102ea0024013403793422c4c0028b0d0d22168c5878059071100ae0ba80091612139c007802b162100b6006826d1ca22c340ba800916122c5c2738f45003a003c74f8b1100163cbc28e8d4f01823b7c32b866319622c1466380311b8e1164208827d0e8e0bd430680ff126e1c0c016800b1e5e3b7c58686571962198c663800916122c1422c8d4f0062104413e851d1ca2371c17a860d003a1d1c07f8703001e3a7c49b800d04da3d1458b8b1102ea000c0608d870036057424e8d390b1e14cc08482850e12039c17b8007004e366a016c1b700a234e42998109050a1c24016802b1b3500b6001800b1e5e1d940b78009198e32c458980c1001e3a7c6a78d871dbe001c17b80e703ae187446085531d66150a015c79b004f213436940258006))) (q (ReplayFast.packedGroup 5 0xc6434f85a3161e064c4d184ed07820fa40a284c1007605e40e38077042d001e5868001160a198c58989b3000a18bc430849300be039424a8b07001a03040078b110a6a05d40048b0907a20824150887f02a62c0c0aa85d9063218242d18b0f0326268c2ca866d017213b40a284c1016a00fc0f740018d8e003c58880c10002026400c8003161a2c1c00280070ef22c4c006853505fe257435789610c520d4c2d681bb002a2c1c5868b130006001400387790c5203040078b110a6a02644b08353037625742d686af05fe007c00c800b002e20942d18383134616541f08075030a004a00ac7e30b460e0c0cb401382e605dc022400180062c345838007063a0002008c0050dc100060018b0d160e001400387791626000400880130cd618a2009c009161a05d4584800f1622071c0e78271161e000c5838005000e1de4589801310921f8c1da80b500420f044d1862a802705d425f800902ea2c240078b11038e073c26284e2802300245848b0f161a05d42768003160e0014003877916260034008843904ae05740db8a7712ba1abc00d86a509be08d40b883d50b7618a2008c00100122c245868175161e000c5838005000e1de4589800f162214d400e80010022001c0078b110a6a05d40048b09002a06f412c83d301260e5c0098003161a2c1c00280070ef22c4c060800f162214d417f895d122a123c35785ad0706034c3a14013876a11d4009401d88e20ed401e8225013a257435785b10d8e18a402c81bb0b4606cc05a866c8037095c0078b110a6a2c3403b88330045004e006800f162214d40ba800b00122c241da803d04060cdc1a0837b064609542ae8557019e07fc1f34001961e003400e81b7004a2c340ba800916120074587805d00062c1c00280070ef2003c58881d1004e045c086811d002620f400086af001e2c44010809b00062c345838005000e1de400d8b12804f00340db8b0d02ea00240018b07000a001c3bc8b130182003c5888535013a257445186af0632008a012c17500122c24060805d09da01c403f87ef160e00140078b110a6a00945838735161900963708b03013609fc0c2824d0632014a010cb07000a22e4581401d803a003c0048b0d02ea2c2458881cf038e09c40e88b0f09da000c5838005000e1de45898535013a29dc4ae86af097e237431584c5098e0e0c4d1866d082a06c441f401d80122c24587805d02ea13b400e80410076008458388b9000900860078b111606026c0018b0d160e001400387791626257435787350c560e0c3c9401d852a045c086800f00062c345838005000e1de45898b11013a25743578735003722e4315838309b1) (q (ReplayFast.packedGroup 3 0x14d4586817504960e5c14881f70e9a0c6444740099b3617a40918cb10021001e17f8007001e2c4406080011626001458681750006361c00489a11962048c2f48d9b12322c5c3bc862880130bfc0008b13000a03040078b110a6a2c340ba80091612361c2d1805911a6018c5878b05198e13b409c892906ce17a46588d9b1086092c01b82a7072d001e0008b0d0182361c32b866319622c14663813906cd0006363800f1622000404d82fe80032c345838001160a2c4c002849501ca198c4d9862f10c2124c0038005161a2184060866310fe017c589800d001e2c4429a81750016002458482090542054c58181550bb2) (ReplayFast.packedGroup 1 0x16260dfc36382ff0182000458680031b0e2c1c53b800701c6042c39985bb0012003c58880c1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008082000000000000000000000000000044010000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008082000000000000000000000000000044010000420100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008082000000000000000000000000000044010000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 76, 86, 90, 205, 211, 219, 235, 250] 0x400080008082000000000000000000000000000044010000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j3.mp hpred)
