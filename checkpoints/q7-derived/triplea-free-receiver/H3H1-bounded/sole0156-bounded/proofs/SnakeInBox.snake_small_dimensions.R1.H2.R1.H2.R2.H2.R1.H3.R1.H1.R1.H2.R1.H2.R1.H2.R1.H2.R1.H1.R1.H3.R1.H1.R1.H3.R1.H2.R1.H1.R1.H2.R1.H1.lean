import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x12c651278)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xba16c2984b) (leaf 0x1fe3dc778df))) (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c234466891)) (.fork (leaf 0x13623c4688b) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x188f0a2ac)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1e220438869) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x130830))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x14d69328a)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe21a432829) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746d89d)) (.fork (leaf 0x16e2644b887) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1131c5)) (.fork (leaf 0x1021fc3c871) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1e23bc748b1)) (.fork (leaf 0x16e29c51827) (leaf 0x114e22442)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x13766727e)) (leaf 0x1762d459893)) (.fork (leaf 0x1c220430859) (leaf 0x60040))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1a62cc4b893) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1822fc5c8a1)) (.fork (leaf 0x1f22043c859) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xd212423845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2a4528a3) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1656c3298)) (leaf 0x1822e45a899)) (.fork (leaf 0x1da1f43886d) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1c2364688a1)) (.fork (leaf 0x13a26c4981b) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1d63346584b)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xced96242))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x15a2ac4582b) (leaf 0x12163b272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 35 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 56 [52, 64, 120] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 44 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 38 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 48 [44, 64, 112] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 51 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x130e5a4b2)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1842e81d) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b235469895)) (.fork (leaf 0x15a2744888d) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe1e43b837) (leaf 0x119882))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x1c230450899) (leaf 0x106605408))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1576a7290)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xde1ac3182b) (leaf 0xe21a418829))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1c237c6785f)) (.fork (leaf 0x1b22644a819) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1d234464889)) (.fork (leaf 0x14622c42883) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22a444829) (leaf 0x11be3026e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14267d284)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xca18c22825) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c23644c859)) (.fork (leaf 0x13225442815) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1021f43d875) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x16a2b452825) (leaf 0x10f617268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x173ee02a0)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1de1c43784f) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d2394718c5)) (.fork (leaf 0x13a26c4a81d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x19224444885) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13b8c6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 36 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 47 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 41 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x13d84a)) (leaf 0x1de2bc5388f)) (.fork (leaf 0xfa1842e85b) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (leaf 0x10312b) (leaf 0x1151d1)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2b7)) (leaf 0x1121bd)) (.fork (leaf 0x1ea1f43c875) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844f89d) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x15369f28e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1d21c434849) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16e25c43817) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce33c63847)) (.fork (leaf 0x2022043e871) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1d22a453829) (leaf 0x11862926c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x13be70280)) (leaf 0x3643c85d0b416628849032)) (.fork (leaf 0x1c61ac31823) (leaf 0x7c078))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1c23646a899)) (.fork (leaf 0x16a2744a893) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1822e4588a1)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x10f1ed)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x16c6d129c)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe21bc3584f) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ce39471863)) (.fork (leaf 0x17626c4981b) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1a23346288d)) (.fork (leaf 0x14e25c47887) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1622b45588d) (leaf 0x124e42274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h 20 0 1 (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(start h 3 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 46 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 39 7 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(filled h 59 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 53 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x133e604be)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0x1be1842f85b) (leaf 0x42004))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x16224447889) (leaf 0xdedb636a)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x11a804))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1c62ac538a3) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x15e6b5294)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1b43584d) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x14a25444885) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1762bc568ab) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1448d8)) (leaf 0x17a2d44a835)) (.fork (leaf 0xee19c31827) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c698cb)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x19231442845)) (.fork (leaf 0x1021fc3783f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x15e2a453827) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1538f6)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021c437869) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1de33c6388f)) (.fork (leaf 0x15226444809) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x110a1f)) (.fork (leaf 0x1da2b45282d) (leaf 0x129e4c276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 37 5 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 66 [68, 74, 82] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x12d653278)) (leaf 0x1de2c45788f)) (.fork (leaf 0xb614c2581b) (leaf 0x1fe37c5f87f))) (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e238468891)) (.fork (leaf 0x15623c45883) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x158900)) (leaf 0x1822f45689d)) (.fork (leaf 0x1e21c428831) (leaf 0x1822fc5e8bb))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x15069928c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21c434849) (leaf 0x420740c815))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2644b817) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1ae32463887)) (.fork (leaf 0x1021f43c861) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023c4768e9)) (.fork (leaf 0x1622a453889) (leaf 0x11662526c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1408d0)) (leaf 0x1762dc59893)) (.fork (leaf 0x1c61ac32863) (leaf 0x6604c))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13a2644a893) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1822f45c8a1)) (.fork (leaf 0xfe1f43d83b) (leaf 0xb7567236))) (.fork (.fork (leaf 0x19216424845) (leaf 0x1da394668ad)) (.fork (leaf 0x15a29451825) (leaf 0x10be10266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x168eca29a)) (leaf 0x1822e454899)) (.fork (leaf 0xda1942682d) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1762744d81b) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x19a32c6284d)) (.fork (leaf 0x18e23c44887) (leaf 0xd0599244))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x1762ac5182b) (leaf 0x12363f272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 35 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 45 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 96 [94, 92, 80] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x13e8cc)) (leaf 0x1e2304588a9)) (.fork (leaf 0xfa1742681d) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1aa34c62895)) (.fork (leaf 0x19a2b446885) (leaf 0x12681c)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1ee1e43b837) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1c629c528a3) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x15aeae55a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1b226444819) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x14621441803) (leaf 0xc958b240))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1111f5)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x11de34270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x145683286)) (leaf 0x17a2d452895)) (.fork (leaf 0xee1bc33863) (leaf 0x11221404805))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x13a25442815) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x19a32462845)) (.fork (leaf 0x1021f43a86d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x152874)) (leaf 0x1762cc5583b)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1da394718a5)) (.fork (leaf 0x1422744a81d) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1922a444885) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622b44682d) (leaf 0x128e4a276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 48 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 42 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x12fe584ae)) (leaf 0x1822c4578a9)) (.fork (leaf 0xfa1742d81d) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ae34c49853)) (.fork (leaf 0x15a2744688b) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x2bf)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1d42a835) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23c474869)) (.fork (leaf 0x1422744c821) (leaf 0x105603404))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1546a1540)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xf61b435863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1b22644b889) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1131c7)) (.fork (leaf 0x12621c42883) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1e23a458871)) (.fork (leaf 0x1d22e4588a9) (leaf 0x119e2c26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x13f6774ec)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xd219431825) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1c236464899)) (.fork (leaf 0x1aa2744c895) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x400608be1782c050040)) (.fork (leaf 0x104a07) (leaf 0x11c808))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1181ed)) (.fork (leaf 0x16a2a452825) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x16fed829e)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xe21bc3384f) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ce38c51863)) (.fork (leaf 0x1422744d895) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1da3746684d)) (.fork (leaf 0x19222443885) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x15a2ac5282d) (leaf 0x126645274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(prev h 36 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 46 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 84 [88, 92, 116] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 40 7 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x134e624c2)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x5602c))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be35c69897)) (.fork (leaf 0x1a625449883) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1822fc5e8b1)) (.fork (leaf 0x1f22043c875) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c62ac51883) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x161ebc296)) (leaf 0x1722dc54899)) (.fork (leaf 0xe21b43284d) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1c23746c8d1)) (.fork (leaf 0x17627c4e89b) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c668cb)) (.fork (leaf 0x3105209411821441004) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762b45588b) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x14585a)) (leaf 0x1ea2d452835)) (.fork (leaf 0xe21a433829) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b634c6589b)) (.fork (leaf 0x117195) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x19a31442845)) (.fork (leaf 0x1021fc3e879) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1ce2a453887) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x15587a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1021c436869) (leaf 0x1e23b4588ad))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1e2384688cf)) (.fork (leaf 0x3103204c09011221842008) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13c848)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(prev h 37 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 96 [95, 94, 88] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x12ce52278)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xba16c2981b) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c234464891)) (.fork (leaf 0x19623c4688b) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1578fe)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1e220438851) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1f23c4748e7)) (.fork (leaf 0x17e2844f88f) (leaf 0x1015fb260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1468dc)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xf21a432829) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021fc38841) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e23bc68871)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x115623444)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13866927e)) (leaf 0x16a2cc51893)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822fc50841)) (.fork (leaf 0xfe1f43d86b) (leaf 0x11b806))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x14d86a)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfa1b43284d) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1b62744d88b) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1a23346588d)) (.fork (leaf 0x12e23c44887) (leaf 0x122814))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1762bc558a3) (leaf 0x12263d272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 35 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 56 [64, 40, 120] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 38 7 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x13165b4b4)) (leaf 0x1822c456831)) (.fork (leaf 0xba1542681d) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba35469895)) (.fork (leaf 0x19a27446885) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xf21dc33837) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1c230450891) (leaf 0x106e0640a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x157ea8290)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xf61ac3182b) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3846f85f)) (.fork (leaf 0x14226444819) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1d232444849)) (.fork (leaf 0x14624c42883) (leaf 0x120810))) (.fork (.fork (leaf 0xa213424811) (leaf 0x1f23d45a875)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x138840)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x143856)) (leaf 0x17a2e45a895)) (.fork (leaf 0xee1a433863) (leaf 0x5209404805))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f236464859)) (.fork (leaf 0x16a2744a885) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021f43d85d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15a29442825) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x151872)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1822e450899))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x17a2744d81d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x19226444885) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17a2c45682d) (leaf 0x128649276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 36 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 47 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 100 [116, 68, 36] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x12f65727a)) (leaf 0x1622bc568a9)) (.fork (leaf 0xfa1742d84d) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (leaf 0x10b12b) (leaf 0x1aa34c49853)) (.fork (leaf 0x15a23445885) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2bb)) (leaf 0x1171bd)) (.fork (leaf 0xfa1d432855) (leaf 0x1e23b4688cd))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1822844e899) (leaf 0x104e02262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x153ea053e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf21a424829) (leaf 0x14226410819))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1422644b895) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ce31c43847)) (.fork (leaf 0x1021e438861) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1d22c4548a5) (leaf 0x13783e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x13e6754e8)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xea1a432863) (leaf 0x7f07e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23646a899)) (.fork (leaf 0x13a2644a885) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1131ed)) (.fork (leaf 0x16a2a452885) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x14f86e)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1de1c43786b) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ca38c51863)) (.fork (leaf 0x17626c4581b) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3446684d)) (.fork (leaf 0x13222443885) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x1622b45582d) (leaf 0x125643274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 36 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨(bitC h 20 0 5 (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(start h 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 46 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 99 [115, 67, 35] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(prev h 40 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1346614c0)) (leaf 0x1131b1)) (.fork (leaf 0x1be1fc3085f) (leaf 0x4e01c))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c698c7)) (.fork (leaf 0x1a625c4a893) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x118a2f)) (.fork (leaf 0x1f22043c877) (leaf 0xb3d60234))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1c629c51883) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x14b866)) (leaf 0x1822e45b899)) (.fork (leaf 0xda1ac2682d) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c237c688a1)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1d633c668cb)) (.fork (leaf 0x18a2944a885) (leaf 0x121812))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x15a2ac5188b) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x14968b288)) (leaf 0x1ea2d452895)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be36c6989b)) (.fork (leaf 0x114195) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1ca33462885)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x10914b) (leaf 0x1131ef)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x154878)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021c437831) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ba2744681d) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1922a444809) (leaf 0x124818))) (.fork (.fork (leaf 0xc216424819) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x17a2b44682d) (leaf 0x12a64d276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 37 6 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 43 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x12de54278)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x15626c4788b) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2b3)) (leaf 0x3783f05e8ba1682b04e03c)) (.fork (leaf 0xfa1e43a865) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1035ff260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x14785e)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1d21e438869) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e25c49817) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1ce32463847)) (.fork (leaf 0x1021f438861) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1622a453829) (leaf 0x11762726c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x13ae6e280)) (leaf 0x16e2cc51893)) (.fork (leaf 0x1c61ac33863) (leaf 0x73))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16a2644a893) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822f4588a1)) (.fork (leaf 0xfa1ec3585b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd216428849) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x10c611420))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x14e86c)) (leaf 0x1f23045c899)) (.fork (leaf 0x1da1f43682d) (leaf 0x15229444885))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4d81b) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3346588d)) (.fork (leaf 0x14e23c43883) (leaf 0xd159b244))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1f23dc748b9)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13a8c4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 35 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(start h 1 (by decide))⟩,(low h 94 [93, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 39 5 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 96 [94, 88, 80] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 52] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x13365f4bc)) (leaf 0x1e230458891)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0xde5b524c)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x14a864)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe21b43584d) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x18a25442883) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1161f5)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x11e635270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x146685286)) (leaf 0x17a2d452835)) (.fork (leaf 0xde19c31827) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1aa2d44a885) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1aa32462885)) (.fork (leaf 0x1021f43685d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x15229c51827) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x17aeee2a4)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x10a16f) (leaf 0x1822f45089d))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea394718a5)) (.fork (leaf 0x13a2544681d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3446788f)) (.fork (leaf 0x15226448889) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x3f43f07d8f21d43685d07a)) (.fork (leaf 0x1da2f4568a5) (leaf 0x12964b276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 42 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(low h 125 [126, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1306594b0)) (leaf 0x1822c4568a9)) (.fork (leaf 0xfa1842e84d) (leaf 0x2023fc788e1))) (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x19a2b44688b) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1822844e821) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1488e0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf61bc35863) (leaf 0x620b414825))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1b22644a889) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d2344648c5)) (.fork (leaf 0x10e21441803) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1622a444829) (leaf 0x11ae2e26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1428d4)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xea19431845) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1f23846c899)) (.fork (leaf 0x16a2644a885) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x400608be1782e058040)) (.fork (leaf 0x10a17b) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x16a2b452885) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1706d95b0)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1de1c437867) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13a26c4a88d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x13224444885) (leaf 0x123896))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1da2f4568ab) (leaf 0x126e4648a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 36 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(prev h 54 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x13f8ce)) (leaf 0x16e2d459833)) (.fork (leaf 0x10aa13) (leaf 0x5b036))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ae34c63897)) (.fork (leaf 0x1a626c4b893) (leaf 0xe05b9370)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1822fc5e841)) (.fork (leaf 0x1f21e43a859) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x14c868)) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1c43684d) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c23746c861)) (.fork (leaf 0x13a26c4988b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b63346584b)) (.fork (leaf 0x3105208c11021441004) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1762b45582b) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14c69128a)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xd219c24829) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16e2644b893) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ca31442845)) (.fork (leaf 0x1021fc3e861) (leaf 0xc057923a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1e23bc76871)) (.fork (leaf 0x1ce2a453827) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1857032aa)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021c434851) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1de39c718a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x115189) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1fe3ec778df)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12be50278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(conC h 4 (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 96 [95, 94, 32] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 44 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 98 [114, 66, 34] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x12c6514a0)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xf61742d853) (leaf 0x1fe3dc778bf))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e2384688c9)) (.fork (leaf 0x15623c4688b) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x15787e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021c428831) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1308b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x14685c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xf21a432849) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ae2644b887) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1151c5)) (.fork (leaf 0x1021fc38861) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc74871)) (.fork (leaf 0x1ce2dc53827) (leaf 0x11562326a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x137e6827e)) (leaf 0x1762d459833)) (.fork (leaf 0x1c220430821) (leaf 0x43))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a626c49883) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1822fc588a1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15229451885) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x165ec4298)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xe21b42682d) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1c236450861)) (.fork (leaf 0x1762744d88b) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x19a32c4584b)) (.fork (leaf 0x11e22443883) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb215429845) (leaf 0x112a23)) (.fork (leaf 0x1d62b45582b) (leaf 0x121e3c272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 35 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 38 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 48 [64, 16, 112] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 51 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x13165b27a)) (leaf 0x1e2304588ad)) (.fork (leaf 0xfa1742a84d) (leaf 0x2023e4788e1))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15a27446885) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xb0559232))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1161e9)) (.fork (leaf 0x1822844c821) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1576a754c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf61ac3184b) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1b22844c889) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1d234464849)) (.fork (leaf 0x11621441803) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x11c63126e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x142e7e284)) (leaf 0x1ea2d459835)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f236464899)) (.fork (leaf 0x1aa2d44c895) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021f43d86d) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1ca2b452885) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x173ee05be)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1de1c43782f) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ba2744d88d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x15226444885) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1622b45282d) (leaf 0x127e48276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 36 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 47 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 100 [104, 116, 36] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 41 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(prev h 55 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x13d8ca)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xc21742d81d) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (leaf 0x10712b) (leaf 0x1b635469853)) (.fork (leaf 0x13a23445885) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2b9)) (leaf 0x1141bd)) (.fork (leaf 0xf21d432835) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1c23045089f) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x153ea028e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1d21c434829) (leaf 0xc216410819))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1ae31c43847)) (.fork (leaf 0x1021f430841) (leaf 0xc458123c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1e23b458871)) (.fork (leaf 0x1622a452889) (leaf 0x118e2a26c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x13be704de)) (leaf 0x10d1b3)) (.fork (leaf 0xda1a432863) (leaf 0x7e07c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16a25449885) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x202304588a1)) (.fork (leaf 0x1f61f43d83b) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1121ed)) (.fork (leaf 0x15a2a452825) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x16ced229c)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xe21bc3582f) (leaf 0x15a29446885))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1d639471863)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1da3446688d)) (.fork (leaf 0x18e29c47887) (leaf 0xd259d244))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1f23d474879)) (.fork (leaf 0x1da2c4568ab) (leaf 0x124e42482)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(pinD h 36 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h 20 0 3 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(start h 4 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 46 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 39 7 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(filled h 61 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 53 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x13466127c)) (leaf 0x1101b1)) (.fork (leaf 0x1be1842f857) (leaf 0x4c018))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c69897)) (.fork (leaf 0x340580a012223044010) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x108177) (leaf 0x11a884))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1c62cc538a3) (leaf 0x108e0a412))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x15eeb6294)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfa1b43582d) (leaf 0x1021c430851))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1b633c668cb)) (.fork (leaf 0x18a25444885) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x11ee3646a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x148e8a288)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xce18c23827) (leaf 0xb21240c809))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x111195) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1aa33462885)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x16e2a453887) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021c437851) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x17a2744681d) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de37c6788f)) (.fork (leaf 0x19226444809) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1141fb)) (.fork (leaf 0x1da2f45688d) (leaf 0x129e4c496)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 37 6 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(inc h 43 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x12d6534a4)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xf616c2981b) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e238468851)) (.fork (leaf 0x19623c45883) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x18ff182b0)) (leaf 0x17a2d45689d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23c4748e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x150e9a28c)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xf21c434829) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c23744e85d)) (.fork (leaf 0x16e25c49887) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae32463847)) (.fork (leaf 0x1021f43c841) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1d22c4548a7) (leaf 0x116e2626c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x13a66d280)) (leaf 0x1762dc59833)) (.fork (leaf 0x1c619431823) (leaf 0x70060))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1f23646b899)) (.fork (leaf 0x13225449885) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1822f45c841)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x19212422809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16a29451885) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1696cb29a)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xfa1b42682d) (leaf 0x13225444885))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1b62744d81b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1ba3346588d)) (.fork (leaf 0x12e23c43883) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1762ac4582b) (leaf 0x13a844)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 35 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(inc h 63 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [112, 78, 46] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 39 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(filled h 47 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 96 [94, 92, 32] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 4, 100] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x13365f27c)) (leaf 0x1822c454831)) (.fork (leaf 0x1ba1f42e84d) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea35469895)) (.fork (leaf 0x15a2344280d) (leaf 0x12689c)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fe3045f89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1c62ac528a3) (leaf 0x132834))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x15b6af55c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1c43686b) (leaf 0xa213424845))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x116a2b)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x12a22442883) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1141f5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11de34466)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x145e84286)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xde19c31847) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021f43a85d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15229c51887) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1528f4)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x108a0f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1422744681d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1a233c6388f)) (.fork (leaf 0x15222442809) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1da2c45682d) (leaf 0x128e4a492)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 37 4 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 46 [38, 62, 110] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 48 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 42 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x13065927a)) (leaf 0x1e2304588af)) (.fork (leaf 0xc21742a81d) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b634c49853)) (.fork (leaf 0x19a2744688b) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x63e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ea1f43a835) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1c23045089d) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x148860)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xda1ac3182b) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1422644a819) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d2344648c7)) (.fork (leaf 0x14621c42883) (leaf 0xc6585308))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1e234458871)) (.fork (leaf 0x1d22c454889) (leaf 0x11a62d26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x142854)) (leaf 0x17a2d459835)) (.fork (leaf 0xda19431825) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1c236464859)) (.fork (leaf 0x13a2644a815) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x400608be1782e050040)) (.fork (leaf 0x10817b) (leaf 0x11c888))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1ca2a452885) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1706d929e)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xe21bc3382f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d638c51863)) (.fork (leaf 0x1422744d88d) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3344684d)) (.fork (leaf 0x15226444887) (leaf 0x123816))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2b45588d) (leaf 0x126e46274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 36 5 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(finish h)⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(inc h 54 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x13f84e)) (leaf 0x16e2d459893)) (.fork (leaf 0x1be1fc2f857) (leaf 0x5a034))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1a62cc4a893) (leaf 0xe05b924c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1822fc5e8a1)) (.fork (leaf 0x1f21e43a869) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c62cc51883) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1626bd296)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe21b43282d) (leaf 0x1021f43085d))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1c23746c8a1)) (.fork (leaf 0x1b627c4e89b) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1b63346588b)) (.fork (leaf 0x3105209411021441004) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x11fe3846e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1458da)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xf21a433829) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f636c6989b)) (.fork (leaf 0x13225c49887) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1aa31442845)) (.fork (leaf 0x1021fc3e871) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1e23bc768b1)) (.fork (leaf 0x15229c43827) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1558fa)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1021c436851) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c718c7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c2344668c9)) (.fork (leaf 0x113189) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf216424819) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13c8c8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 96 [95, 94, 80] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 50 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [106, 66, 34] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x12ce524a2)) (leaf 0x1622bc5388f)) (.fork (leaf 0xbe16c2981b) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1c234464851)) (.fork (leaf 0x13623c45883) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x18c7112ae)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1e220438831) (leaf 0x2023e4608b9))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x14fe9828c)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xd219424829) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c23746a89d)) (.fork (leaf 0x16e2644b817) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19e32463847)) (.fork (leaf 0x1021f43c871) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e23bc58871)) (.fork (leaf 0x1131a7) (leaf 0x13683c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x140850)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1c619c32863) (leaf 0x64048))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646b899)) (.fork (leaf 0x1a62cc49883) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1822f45c8b1)) (.fork (leaf 0xfe1f43d85b) (leaf 0x11b886))) (.fork (.fork (leaf 0xd216424845) (leaf 0x1e23b45686d)) (.fork (leaf 0x15a29451885) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x14d8ea)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1b43282d) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1da334658c5)) (.fork (leaf 0x14e23c44887) (leaf 0x122894))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1762ac5188b) (leaf 0x122e3e272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 35 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 45 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 96 [94, 92, 88] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x13e84c)) (leaf 0x1822c454891)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea354698c5)) (.fork (leaf 0x13a2344280d) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1822fc5b83f)) (.fork (leaf 0xf21dc2b837) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1c230450821) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x157ea854e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xd618c2582b) (leaf 0x1021c420831))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1b22844c819) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x2482903203405809411004) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x12621441803) (leaf 0x120890))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x11d633270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1438d6)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xd219c31827) (leaf 0x9211404805))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b23244c859)) (.fork (leaf 0x1aa2744a885) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x19a32462885)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xbc571238))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ca2d452885) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1776e72a2)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1da394718c5)) (.fork (leaf 0x1ba2744d81d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x13222442809) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1da2c45688d) (leaf 0x128649490)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 47 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 22, 26, 2, 50, 82] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x12fe5827a)) (leaf 0x1822c4578ad)) (.fork (leaf 0xba16c2681d) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0x620b415825) (leaf 0x1b635c69853)) (.fork (leaf 0x19a23445885) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2bd)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1d432835) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0x18a15424845) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1c22844e899) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1546a128e)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xde1b435863) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13225c4a889) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x38c3986b0ce19031c61086)) (.fork (leaf 0x1021c430841) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1e23a468871)) (.fork (leaf 0x1622a452829) (leaf 0x1378be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x13ee764ea)) (leaf 0x17a2d459895)) (.fork (leaf 0xd219431845) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23846c8c9)) (.fork (leaf 0x16a2744c895) (leaf 0xe55c3250)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x400608be1702c050040)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1161ed)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x14f8ee)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe1c437867) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d639c71863)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1da3346284d)) (.fork (leaf 0x15222443885) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x17a2b4558a5) (leaf 0x125e44274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 36 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 98] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 46 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 40 6 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x134e6227c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x54028))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a626c4a893) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822fc5e8b9)) (.fork (leaf 0x1f21e43b859) (leaf 0xb4561234))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1d638c658ab)) (.fork (leaf 0x1c62cc558a3) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x14b8e6)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xfa1c436865) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1c237c50861)) (.fork (leaf 0x13e2744d893) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19e3346584b)) (.fork (leaf 0x3105209411822042804) (leaf 0x121892))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3e47b877)) (.fork (leaf 0x15a2ac5182b) (leaf 0x11f63746c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x149e8c288)) (leaf 0x16a2944a835)) (.fork (leaf 0xe21a433849) (leaf 0xd212414809))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f636c698cb)) (.fork (leaf 0x115195) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ca33462845)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x10c14b) (leaf 0x114a27)) (.fork (leaf 0x16e2a453827) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x181efc2a8)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1e22043886f) (leaf 0x1822f4588ad))) (.fork (.fork (leaf 0x10413f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c2344678c9)) (.fork (leaf 0x3103205409812022443008) (leaf 0x124898))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1da2f45682d) (leaf 0x12a64d498)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 37 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 96 [95, 94, 92] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 43 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 59 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 56 [55, 64, 120] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 68 [67, 72, 76, 84, 100, 4] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x12de544a6)) (leaf 0x1de2bc5588f)) (.fork (leaf 0xc21742d84d) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1131d1)) (.fork (leaf 0x1962ac4788b) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2b5)) (leaf 0x10e1bd)) (.fork (leaf 0xfa1e43a835) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1478de)) (leaf 0x1ee2dc59837)) (.fork (leaf 0xe21a424829) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e27c4b817) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x19231c43847)) (.fork (leaf 0x1021f438841) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1e23b474871)) (.fork (leaf 0x1d22a453889) (leaf 0x117e2826c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x13b66f280)) (leaf 0x1762cc51893)) (.fork (leaf 0x1c619c31823) (leaf 0xf3))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23846c8d5)) (.fork (leaf 0x13a25449885) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1822f458841)) (.fork (leaf 0xfa1ec3583b) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x15a2a452885) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x14e8ec)) (leaf 0x1f22e454899)) (.fork (leaf 0xfe1c43786b) (leaf 0x19231444885))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x400708de1b836068060)) (.fork (leaf 0x17626c4988b) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1da344668c5)) (.fork (leaf 0x18e23c43883) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1622b4558a5) (leaf 0x124641274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 35 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(start h 2 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(inc h 39 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 96 [94, 88, 32] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x133e6027c)) (leaf 0x1e230458831)) (.fork (leaf 0xc217c2d84f) (leaf 0x20238460881))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xdedb624c)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee19c2b837) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1c629451883) (leaf 0x108609264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x14a8e4)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe21b43582d) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x360680c918c31044048)) (.fork (leaf 0x12a23444885) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1181f5)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x11e635468)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x144858)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xee19c31847) (leaf 0x6a0940a805))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1ca32462885)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x153876)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021c43786d) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17a2744a81d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1be33c6588f)) (.fork (leaf 0x1922a44c889) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb215424819) (leaf 0x10ea1b)) (.fork (leaf 0x15a2944682d) (leaf 0x12964b494)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 37 5 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x130e5a27a)) (leaf 0x1622b454831)) (.fork (leaf 0xc21742681d) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x19a24446885) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1822fc5d83f)) (.fork (leaf 0x10c175) (leaf 0x119802))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1f23a464869)) (.fork (leaf 0x1c22844c891) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x156ea6290)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xde1ac3184b) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x13225444819) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1d232462849)) (.fork (leaf 0x12622c42883) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22c454829) (leaf 0x11b62f26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x141e7c284)) (leaf 0x1ea2d459895)) (.fork (leaf 0xea19431825) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1f23846c859)) (.fork (leaf 0x1aa2644a885) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10c17b) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1508f0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1de1fc3886f) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1ba2744d895) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x15224444885) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1622b45288d) (leaf 0x13b846)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 36 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 47 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 41 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x136e6627e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1021842c821) (leaf 0x5d03a))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee35c69897)) (.fork (leaf 0x1a625c49883) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1822fc5c8b1)) (.fork (leaf 0x1f22043c869) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x107147) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x14c8e8)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1c43682d) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1c2374688a1)) (.fork (leaf 0x1762744d893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1d63346588b)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xce595242))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x120e3a272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x14ce9228a)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xe21a432849) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13225c49817) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0x1021fc3e841) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1e23bc748d1)) (.fork (leaf 0x16e29c51887) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1568fc)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021c434831) (leaf 0x1822f45c8b5))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e2384688cd)) (.fork (leaf 0x11e23445883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12be5049e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 38 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(inc h 44 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(cycle h [90, 92, 94, 96] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x85610a8d8c8427084c10ec21f1af1084e109821d83a20876108821d9ac608766b2821d9ab208766ad821d9a96087669b821d9a6208766348d32801f003c10ec215043b086410ec019043b086c10ec217043b389c10ec08f043b381c10ece25043b384410ece0f043b363410ecd9f043b36bc10ecdbf043b375410ecdef043b373c10ecdd1043b371410ecdc7043b36f410ecdad043b367410ecd8b043b360c10ecd85043b049410ec6dd1869023e00c808f8426023e10f808f842a023e10c808f842e023e10d808f802e023e047821d81a608766e9821d9ac608766f6821d9af20876704821d9b1a08766f4821d9b3e08766e7821d9b5e36fa00cc019043b086c6e040198032087610b8db08033086400cc0191b41086610a8219843a364210ac2150433087c6bd42158426085610c8d6884270744109c2151a9907466a281d183a2351a069cdf701a5003e00782138436084e10b82138032084e10e8213843e084e10c82139c16084e70682139bee084e00b82139bda084e04782139ba6084e6e082139b62084e6d082139b22084e6bd82139ace034e6ac80d398ea356a047cdf7011f3714047cc8b1b8d005e6fb80179bb6005e6478ddc801f005c007c21d001f0064007c21b001f085c007c21f001f0854007cdf1001f37cc007cddb001f3774007c08f001f35ec007cd91001f3684007cdb1001f3704007cdd3001f3754007cdc5001f36fc007cdaf001f367c007cd8d001f35e4007c00f01a73534069cd6301a73564069400f9a8a003e0078d46811f0864047c215011f359c047cd69011f356c047cd4d011f023c6a340178426005e10d8017842e005e00c8017843a005e10f80178432005e10a80178422005e6eb80179bb2005e6e280179b82005e6d880179b42005e6c780179b22005e6c180179af6005e6b380179ad2005e6ac80179a9e005e00b82219a6234da10ec21f043b08746be421f9ae2087e0ee8d728427086c109c2131b85086e6da821b800636da109c2170427084c6d942179b4a085e0ef8da684270064109c2131b4500661108019843a00666c980199b2a00666c180199afa00666b88019803235ca109c213042f08846cb4213842e084e1098d80842f086c10bc2171add086e10f821b8436355a10fc223043f087c6a14223a232088e88b8d2e8443084c110c21d1afd084e10b8213842635b210bc21b042f085c6aa421b843e086e10d8d40843f445c10fd1151a590876109821d843235aa109c2170427084c6a942178436085e10b8d3e8437445410dd1131a5508661098219842a3542109c2170427084c69e4217a226085e8888d28842b084c10ac2111a75084e8888213a21e349a108d10f04234434692420fa1ce083e62690e48017002c7e4420380163f1a100c00b1f8907fe0058fc283fb002c7e041fb9f7e002e6218fbc80130024005ccc1001507e600481f9997e002a003c009000f32f40054005800a001e65c800683ef00140fbccb7000d07d600281f5996a001a0f9c00903e7326c0054003800a000e643800680030004001cc85000507c600081f19906000a0f5c00103d7320400141df8002077e63f800283bb00040eecc790005074600081d198e2000a0e7cc4f039f311463041cd989a07366218c5e839731140e5cc4f18b9072662181c9989a316a0e3cb370015071659a800a83832cc400541b9965a002a0d9cb2b001506be594800a835b2c9c00541a9964a002a0d1caff0015068657e800a833f2bec005419d95f2002a0cdcaf500150666579800a831b2bc4005418b95d6002a0c4cae50015061e571800a830b2b7c005418395ba002a0c0c00b03032b6c004417b801605ee56c800882f3002c0bccad7001105de005817795aa00220bac00b02eb2b44004417394f6001a0b8ca77000d05be53a800682db29cc003416b94e2001a0b4ca6f000d059e536800682c729ac003415f9472001a0a8ca37000d053e51a8006829b28bc003414b9456001a0a4ca27000d051e5128006828b28840034139943a001a09bc007026f28640024135800e04d650a8004826327bc001412f93da000a096c9eb000504ae40680028237202c00141198e76002a089c7390015042e39b800a82131cd400541018e66002a076c731001503ae395800a81cf1c1400140e58c8e001a070c645000d0376321800681ab190400340cf8c7e001a066c63d000d032e31d8006819318dc00340c78c6a001a062c60b000502ce3048002815f181c00140ad8b9e000a04cc5cd000502462e58002811f1714001408d894e0022045c4a5001102262508008810f127c0044085893a0022041c49b001101fe239800880fb11c4004407b88da002203cc469001101de230800880eb11640044073801201ce228800a80e30024038c449001501be205800480db1024002406b880e0012032c3e10009018e1ef800480bf0f74002405b87b6001202bc3d7000901561ea800480a70014029c3bf000d01460028051877a001a027c005009f0eec003404d800a01361dc800680970014025c3b7000d01261cb8000808f0e540004045847e000201fc23d000100ee0b98008807305ac0044035829e0002016c14d000100a60478004804f0234002402581160012011c089000900860418004803f000400fc0790005006602880008027012c000401180920002007c0250001) (q (ReplayFast.packedGroup 6 0x5d41ffc4df07ff0fc462a434f869e311a1fdcb5d07f72d6c0e743f398960fce56283f3958e0fce54383f39532072a158c2b118790fc65b483f196da073a1f6c6b907db1b0c62c43eb98820fae61683e5904625521f1c0a307c7029444343e1902e0f864108c5887b320741ecc82507b10f7e58b83df9632079a1eecc3907bb2d141edc8230ff10f6624981e687af30e41ebcb3f07af1eec3fd407583ce01d603a83d788f207321eac57b18a50f4e53283d187fe311a157c2af187908b6628822d983208b21e6cc47079b259c1e6c5e9079b2c741e6c9fb134d0f0e1e1906887830f0485c43cb878641aa1e4c3c320d90f1e1e090ba878b30d41e2ca81078b1b1c37d43c3a0ca0f0e0fb9066878342d41e0c1f9216d0dae3dd836a877f07bc1dfcca103d10dde1bb907c877b0ddc83f43bb86ee4202143c28718750ee60038462876f15f462a43b591ea30fa1d9c651076719ac0e542b7856e30f21d2ca8f074b314c1d2c42b18910e6e61c839b8ff20e6e401839b83660daa1abca0b06af280c1abc357188d0e662c78c52822f1b2408bc117187d0e5e40e8397904a07ba1cacc41072b1c6c1cacc2912a90d561aa8c468727312c1c9c71b072730a41c9ca89072727ec562435386a6311a1c8c3ef07230f9c0e4438f91fa0e3e48b895c871b0b5c1c6cbd7071b06641c6cb0b039d08d66298235846a0e3648e838d8af631521bfcc4106ff306c1bec92512b90dee5d283798ade314a1bbd07906ef001483d437597ba31421b9ca8906e72a2c1b9cc5306e712f41c143718352073a1b7ca9d039505fe0bf836f836207ba1b6cc1118a90dae3d981ce86cb2f6c1b2cd1d17ad0d8660c836194ba2f721aecc5506bb30341aec16d18250d660f2835983ce0d6601c807b80f607321a5c6130e010d260af81ca868b2a4c0e54343813e30d21a0c2e106830bc4119433d8f6a0cf63df81ce867716fc618433798960cde549833795022b2a19aca07066b0ecc6254331977a0cc65db8331987a0cc62968c54865f10b4197c429065f2b14195c9fb18910ca604f8286864f1084193c41d064f30d4193c62d18910c963af83258e8a073a18ccac718950c2638d8309986a0c260338309813a04ea17dc54b05f72fac62a42f994be0be652e82f994ae0be607882f98082311a17bc1f903990bd61468c3a85df2d1c61c42ed987a0bb60de82b485cf3104173c15b12a905860ae816182c20b964aa8c4085af314416bcbdd05af346c5ed42d186b2311a167cba5059f146c61d42c7a216446a000c00120890b060009042857f000482042bd800240fa047c08f1dfd0aee0478efc8573023c77d42ab811e3be2153c08f1ded0a960478ef4801f003c74440d181a239d2151c0d11ce50a860688e70853b0344737429981a239b20f5c1eb1c9d0a5e0f58e4c852307ac725428b83d63922144c1eb1c8d006600c8e3c8503006471d42198432387a13dc2191c39085610a8de684eb08546f240a7814e372a12bc0a71b91086e10d8dba84ab086c6dc4217842e36aa129c2171b51084e1098d9a823f047c6c44251823e361a10fc21f1aed093e10f8d7483a307446a5424d83a23522108c2111a71092e1088d36849344346914247989e2fb2122cc4f174d090e622897e847f3134298423d98860cf211dc147047729fc0e54239989608e65628239958e08e60a382399a2e072a11bc291187508d662982358b1e08d62c8823392ba310200ec01d186108c615a8c3c845f1d3443e422d976a2f62115c76d04571df40e74229988e08a6187822987420d3a113c4d5044f13740e6421d9876087604f828c800340ec000c0012079023e778808f83e23bca00cc2190033388c00cc019011d086610a82198432087200cc219003300646f74215814e085610a8dcc8433085410cc2191ba1029e6e280a79b8e028e05180a7986a029e33480a7814e30c210ecdeb043b380c10ece05043b005c6f24215842a087610d8dbc842b085410ec2171b5908561098215842a3672109c11f0427084c6c5411f9b06047e6c2806980d2047e61a811f8c5e30e2034c069023f30c408fc62b1871003e068800f801e39da068ce6901a307cc735400f801e034600c80d18432034673280d19ca6034611280d1823e034670380d19bda03466f780d19bb603466e780d19b8a034208fc1eb023f003c08fc213023f085408fc217023f086408fc21b023f399408fc225023f399c08fce4f023f088c08fce3b023f388408fc11f043b362c10ecd9d043b0874113cdad044f36f46e842259caa08967298225992a37da111ce550447394c111ce2904473264715421d8426087610a821d842e087610d821d9caa0876729821d9c420876711821d9c1e0876708821d9c0608766f5821d823e08766c5821d9b3a08766d6821d9b7a08766e6821d9b8a08766e3821d823a087636c8c34823f384408fce0f023f395408fce53023f360c08fcd85023f047c10ec6db1869003e0f5800f801e39420f5ce4303d707ac722400f801e087610c821d8032087671f821d9c820876714821d9c56087610e82239b9e088e6f78223811e088e71082219c1e088664b8e10811f023c703421d9c560876714821d9b8a08766468dc68033086400cc0191ba9086610c821d843636fa10cc219043b085c6d74219842a086610c8d9e801f084c00742158426) (ReplayFast.packedGroup 6 0x3e322a9cf871f110b8e1718f9a8a970b8c7ce454385c63e62264c4c920bd131e26390868987130c85844bf897e430225dc4bb2191150612e8f0a8a7f0974786453d9ebe3d9a29ccf5f1ed114c67af8f6a8a5b3e1c7c745299f0e3e42293cf871f2514961718f9e8a470b8c7d045218992418228fc4c920c5147626390888a37131c8454513898642ca288c4bf2185143625d90ca8a130974787450585c63e8a25bc4b721f9006600c8e86890b12148764489891243ca007c00f1d41140e3e185038f6e073a27fc17d09ff06440e644fb80ca13ee02a80f68663148c198c33118a10f6e62883db94ba2f72177c06905df0bbc1edc3db187113e62d084f98b36316227bc04109ef010c4d344f1987e13c605f84f1853e0b6622982d889df03ec277c29503dd13b616784ed8a1e2f5a274cc3509d31064274c10d0281137e0188c30816330ec058c0b105e913763b384dd8e96073a1fcca5b07f30fe462544d7813a03c226acbb5085d134e61d84d3910a134e065887c88bf30d422fc06908bf18a422f44cf81520722266c0e10395132e07681ce886f07040e7442b98aa10ae2a48c3e86c710ac1b1c57518290d6e0ab835b813e03c2140c069023d026e04d81c8849727fc125c437044b0c3c62442238d7e088e36381ca843f16ec618421186b608461b18c5683d730ec443411f8ff230e2069c111039103460698dfe801f003c00cc0d1003307ac00cc2150033029c00cc21b0033085c00cc2130033047c00cc21f0033074400ccd5f0033356400cc01904233984108ce53042309d4108c0d91bb507ae0f582118432084600c82119cc208461128dfe83d700640f5ce6303d70a5c0f5ce6103d7088c71b40d381a607ae00b81eb84ea3802069c0d303d707440f5cd5f03d7087c0f5c11f03d7084c0f5c21703d7086c0f5c0a703d7005c6f041d183a207ae10881eb849207ae69081eb9a3e07ae12581eb9a6207ae6318d32803307ac00cc019050309ec140ce110503383c140c281099738a4265cc971c550976780825d84ba3c0a171c4cb05c730fc171c4cd05c73104171cf9705c70b8c7ca44cb8996133e62a84cf9f2e133e4988f94899b3e5c266c4471f29132e7cb84cb85d23e52264d05b099307d482e44c798a6131e26384c9986a132684184c9885a4212263d085098f0e9484144c3a15a130e00390ae897f42fc25fc47f217912ee86284bb8012431a25bc4b7097730fc25dcc53097743ec25dc2fb21f112de87d84b7886643e2242c48518a512268778489a1e21226244849388563152244c4890927124c62844b584c20a32259cc55096711cc259c459051902ce32581ca813302cc04cc09918b112be7e584af92d23f32253cfdf094f3f84253c98f094f261c62c44a58902113a251c03103c9128605c84a18176315a24fc459056512762c7849d903a3102236c05308db0144236c04d08d9126e22781e68933228c61e4411882230e224bcc35092f01a424bc629092f04ec24bc09d1861104640e8410892b20f424ac2731879124e87784938a4643c2248c887187512364c4848d930a0f82244d0ef09130cc48784485a1d2121616790ea85b70b6c61f447b813e11ea0dac1b5090b070c0e644839d16120e3bb8e8c88ff123423fc49108ff314423fcb1f188d11f61fa847b808203c223bc5b718610496092823688eb087c08f44739826315219ccfcb067325e47e6432d9fbe0cb67f0832d865a0ce619c8c5688e3259c618446f84c208da236cc3508db114c236c1c908db026c0a0446b987e11ae135846b82060b72234c67d08d31a140e54467982a3152232cbb306e9118e4f08c4888c3303c62a445f8276117e0558c3088932574224cced12ad111e224844688bb280c562445b9892116e1c3845b98da0e2222cc91d08b3249422ccc3f08b3098461e428f851e30ea22bc2cf08af14ec1b244559876115604b82f488a7040c229c10d03911146628845194ba11461988bdc889f06f4227c1b103991136130844d84e6221a225cc3b08970984147444985e2112648f8c3e85e71c54179c72105e704ec179c42118950ba617482f385e611266208447924e30f204ac0b5012b025407d4117930a045e4c483ec822b045408bc117039111166258445959211160a68ac4888724b4221c925088730f4221c1b1088709bc15b4441836e11060dd8c56887f23ec21fc91d12b50ad661e82b585660ad615a843f817610fe0db8c56827f30d409fc13d027f322409f443d986210f62e0843d999e16e2215c42b087b2f0461e41e383b2078e0f18462887730d421dc067027910e661e843984e60ad221bc9ff086f282c1c1c383189108be61d822e886b1c0461a4433886210ce2aa8c5488632fac218cc530863154c61f4385870a3122217cbdf18a110ae198842b8a5231420a1c1431869107661e841d85661076421841d84e630fa20dcc5108372994200441597ae3142159c2b31879104e4928413923a104e61e8413987e104e13982b288231d343fc440f85b230fa18fcc49063f0c7c1c1440d885a1036210840d88521036625840d958a102e4ff8c4888133154204cc1b08132ed4204c92518250b3e28882cf859e3142203c30f0705101652684059486072a201cc3508071bf4201ccd10df510066288401962a2f5a09dc13b18690ffe05083ff812607220bac17b02eb))) (q (q (ReplayFast.packedGroup 6 0x7f4144c289049f13c4127c4c9049f131c127c24f0797122414ec485051711d4145c3cb05170a740e8c2150515029e0e880a684eb074413a40d183a203422f9c1d10be514c60e8853083f707440fd41fd83a207f2144c1d1051113c60e884f08993074426444c783a2131a127c1d1049d12260e88488890b0744242447583a211d21e5c1d107950a760e8829c8517074414543c183a20f021e1c1d1078508560e882148bef24d45d745f595562842275cb7713010cfe5e18672843313ac19f41ab89d606aa068c0d1043117ce0688e1884eb09d42f943c1878238521e1c3c31c29029e0538e148be7029c70d4215814e085225bc4b72201083e86d820e8a9743742a543bba1b6152a171c3bb21a50aee17182ba8be30b8c84b45438a86425a000d0250001150681285408ac7408c2a0455f9fee40322aecff5201914b67fb900e8017002c7ed451f8a5a3f6a155c51f0555149e28f85268a3b1474293455b9e4e3d021e4cf271e85023e76a808e801f003c75d4297801e3ae213dc27b052d086610c83c887830f046fd40a7814e37ea1e1c0a7078515668819106849334c412445579a6609221decd310779155669983bc86ef0ddc86842bb857642622a9c2bb21250ae615c9090814f029c6f040d1814e03421e0c0a7078112de87b84b6841f438c107454ba1c2083a1ddd0a507750b8e82982e28a8741441714001a07200022a0d03700010b0681a82c08a7f40cc16042bfa0620afa29ed02f057d0af681682bc8a7340ac15e45318a623f9a0fdc1fb1fa514c60fd8fce80173eec005452d9f72002a101cfb7040514a67da820284033ec410041ff9f5a07fa0fec52903f9084e7d481fc83f7084c0fd452984263eaa155cf850555149e7c182aa854f3e0415345259efe0a9a152cf7d0549148e7bd82a485333de414c45219eee0a62144c521051109767b982888427084c12e452184263dd228fcf5d0a6114767ad85308a373d6429c45139eae14e2288cf550a7914367a9853c8a133d442ad45059e9e156a278c4f10ab9095e7a5855c8427084c12b44f19e9a084e1098f2e89933ccc109c2131e29131e1098f18811f3bb404742559dd60952261cee904a9094e7738252897f3b9412942519dc6094225dcee104a1093e25d824e849b3b7412742138426093225dcedf0427084c76044899d8a084e1098ea6890b3aac109c2131d1d11d67498213842639f21e5c2131d010a8e72f82a285433974150429d87960a7210dce590539084e109821a8797084c72d42979c720a5a1e4ce37052d0a4671a8290878f38cc148428b878e0a2a10bce2f0515084e10b8212878f38c410bc2171c25085610b8e1681a30854068427584ea034210bc2171bf10f0e6fe8217842e377a1e0c2171bc507460e88474858f442416342499a3e09221decd210491083e244820f841e12121ddc3bb0a190dde1bb84ba87770eec288437786ee12fa1ddc3bb078d0dde1bb83c0877742ac2894377a152130a171c2e30a350aee15d851c85730ae426342e385c60eea15dc2bb07790ae615c837685c70b8c83b42bb857641d215cc2b920e50b8e17183c885770aec1e542b985720f0a171d0590a3d0aee82b85208573415426441fb9f4e07ea155c5270a090a9e2948522854b14b429242998aaa152a144c55705c509762a1825d9ee2154a12bcf490ab1023e047850884ab0aec29f425385721502128c2ab0abd093e1538562849b0974126cedb0549086e72b8298842738b414440a78426029a10bc21704ad084e109821a842f093412a42138426085a126c253049b3664126c251049b35741274249849a09261248d3487ef0fdc278c3f9188d12d61678c52896712cc61d43f3852a13c2179c72305e507be19b83f280eb01d40f7438d871a3142197c421065d125e316849688bf18b422f41e3896a30ea003c00703c510fe21f8c4088af11fc22b4413888e104a1c7c38f18810d861b08c508863028c338430988fe2c8208dc7270611026608d809886c710c41b1428d851a30ea224c449188112a600484a885bb0b7461f42ad855a30f22f7c8f9187d17b64ad8c408bd7200461c45e98ffe30e22efc7fb1871176e3fe8c388baf255c62045d391e630fa1a8c351188d17466068c548b9f1bf461a45cd913e30f22e5cbd918a117265f08c508b8f23dc61f45c5914a30f22e1c8a1187917064428c3a8b7f220c61d45bd9592312a2ddcacf189516e65658c4a8b6f279462445b383e61cf22d7c1f714810b5616a8c3e8aef15dc62a423f82d208fa2d6c9e71891077e2dc8c308103077c040436586ca31422d5c8031871168637d8c348b3b1be461a459b8dfe30d22cbc5c1186116562de8c308b0b21fc61d458390fa30ea0a0c14118690e1e1c38c48879f07d41e743898712312209ec13d186916065628c4a8037006c618457983be18ca2bac9af188d15ce4d48c468483269c62341c1838209022b7c2670adf212c61e456d8746311a2b3cc350acf10a409f44cd9882133648384cd8e36256a265c9dd189110ce5d88bd885f710cc17dc2fb187d124e05a8493817e0722198c1f5145909060d084ca82d30cc424941398df204e621a8139827205a60b484cc83e307c412041d183a2357a12ec25d1e09158e12e8f068abf0974784455d9ebe3d8a2adcf5f1ec915667af8f608aaf3e1c7c545559f0e) (ReplayFast.packedGroup 6 0x1e603c823084cf099c383c86305e91c162148c488e03163c629465b8306196a1a4cb5d06930d241cd46ff88321bfe21384928dfb06b423046fb98721bee2ef86fb99de176a37ccc4b0df327dc37cca9f0b751bde62586f78b7a1bde68785b88deb167437ac0c90b4105be61a816f8c4605be201816f8b3a05be0b7868a8de70eec2f8d0d70be307cc86a42279fe6089e8048227a03e089e29f82278a82089e82782278be2089e301822785c6089e7ea8227a142089e0ff82278aa6089e2908227a09a089e28282278a7a089e79a8227a036089e78d8227a00a089e25d82279fda089e76382279fc2089e7ef8227931a19020f9c1f3044d1bb67f086ed995a3f7a375cfcb0dd70c8c7e646e79e221b9e2b78f128d933844364c6c91c1d19ee290867b9d8e19ee33d85048dcb3c6c79a467b8cf63cd2370cddb0dc303046ee46dda0261b7665890108db710f436dc1130bbd1b6661d86d9831e0a1a22acc4908ab18a422a46d39f961b4e4b88fcc8d9f0d44367ccab06a510166258405868a101620285ba8b53404c2d4d0110b530da42d4c35f18ad0676230819d833a0db2115ce8d045708ac74543339fc20cce1998fde884b0ef4212c5a90491105e0a1841798f605021cfc417073f10940e44049988e01261cf80498a16012626c804980921b3e03b82d086cf404c1b3c36720211b2e5da85c48d831b2c36046c79e3e3ce2265c9a10997267423b4455989211564fd84ca84cb099422a46c58eba30c2360c1150d831b0434cc1f70395064e0c98699831e1a6634c811e8bb3176462c46bb8d52311a32ac48f0ca9128e0c784a28d670104359c39101e11ac61d486b1807a0202357c0590d5f018462b46ada11a1ab6552908e8d57142c355c53107111aa61c8847a8d4b140c352cc3f0d4b098416d46a380d2047a34ecc350d3b028c34ec0a50d3b167434cc62318611a463c18690808f3124023c39d008f142c023c04707111a5e2fe8c468d2b0fbc32c468b8c9e1a2e33381ca84233124108c2110d171a2c34accab07091a3662a868d8d7e1a3634682228d273a34349c1b51d1503360b780cc8d231e040e744cb92ce132a347c3f508f51a1e62586878ca21a1e33586878d0e0eca346c3450d1b2ecc1b6468b98921a2e1c3868b87061a2e18582108d132914344ca4f04451a1e52286448d0b099c342c2610769084605d82118172084610884928d0730d4341c1cb0d07088c341c64f0869106e07b841b8d02106e20d8c4688bb312c22eca5708b9136626c868389a20732340c0f70d0331cc07d467f817e19fe1f380f68cfb1b2c33ec6c1039519ee25d8f1a8cef173433bc0d50b8919d61dd84b68ce33124338d0290ce319c4339cfcb0ce70c447e640c78196031a24cc16f0395031e063849882bf30f40afcbbb02bf057c2e646719faa19c629f86719fde19c68278671a00a19c62f88671a03619c617186718a7a19c68508671a09a154a1ebc3d70ce320fc310466f85e219be16582308cd3209461c4661986a198622981408cbf247432fc4590cbf30fc32fc2f1046110e60b48439978a10e621c85c087730c341dc43ab8f9a0eae3e481ce874f0e9c1d5c3ab03dd196e0c484148cb30c2c1e7440d88421036206865994ba312a32ac3a30a1519265d18649950a19264b983308c8f312c323c345080d19166258645868a16e2114c0370451190e1748c548c833afc320c5031d79129662384a587460d3a24dcc650937065424d4397904a0e5e40e8397872e129625281e48c7f30ec31fcc3d0c7f154431fc2610c7f112c31fc2370c7f145c31fc5190c7f113c31fc2b70c7f08c431ec0210c7b01940e445e38086178e2f181e68c77010c31dc17d0c77063c31dc1910c7730c431dc44f0c77178c03a430386060b9231ccc4b0c7327fc0a846379ab218de0218d5a8c6b3c4431ac4951e2518ce86b8633844e4352203c407189514567468515837e3a2a189c51506250d1654c834483e707cc1f8410f9c22043e0878e0e80fb0acc03ec07d056d101e2dc84079a260c621fdc40718910d263a383498ec60fea066c0cd0691040608085cc8c6330c4318c21f0c6333542cb462f976a1262315cc390c572cfc315c7bb0bb5189e4b382408c4b0504312c2cb05191886583862084c7098c11b46219622073a30fc113039d02ce32f80b28c3b042c0e746078c0e314230dc3590c3731940f64605a11a1816302908e8c2f435c30bc3f121a9066620a819983320dd2307c1cf0c1f0fec307461398a2184e53184008c23113c118460f976211ca306c62907b9181655486048c17019415b4609a1ae18265b190d486270c4c1e746079762181e58385ca8c0b2a9c0e546039fe6180e7f786038ac6180e8048603a00a180e80f8603a036180e29f86038a7a180e8278603a09a180e2f886038aa6180e85082e28857245c215c925085515162a286038a9e180662a8601923a30fa2ffc163039517f602085fb891e07922fcc58f1881054618c815182a208e2298c08706b10ff61fe853194be3142284c3b1188d13c67fe901889933ff480a44c79fa23f920fdc1fb1fd50a267e88fea84270a24109425d84ba084a244cf310a11095e7988256849b093478b429d853a3b0a242cea91d8511d67548ec8879739fc748421b9cfe3a5a0e8c1d10435085e10b821a83fb14c40fdc1fb03fb)) (q (ReplayFast.packedGroup 6 0x166e2cd8c548c7f153c31f44c9899230d232fc9250cbd19be3378c3c827304e461a46b1813e1b121d8c47f07610ca61948c3a87cb0f946204267896a099a131c263187514e629c8c3484b7096c358469d813e1a72324ca4f0c9118363068c38878712d41e1472f898a1cba351c25f0d45105e20b8c34884b10946184777892a0b6a3bac009039d1d4e29e8752801b155c006c00d0aa919d687f86748eaf40043abd0030eaf1d5c7fd4669a1ea19a687f84b686df2a541b744af8ce612be2578c4884bf19a412fc25f18811dce6288773963a10523b8cc410ee31c84172476f98821db649285ec8e571cac628437386e61db65448c4884b319a412cc25905c91dae788876b84423c4a3b4c53705651d9e62a8767998a15da02bc0f100af015c07d4737987a1cde13087368eb7331428546c598761b1605186c5813a1b1636285828a6f05a429bc53706e91d6623f8759891610520e3c1c720251d5e7fc87578dda131a2e1cc3d0b8711a42e1475580d2047a3a9d04d05751d4622787518a5e0ac2080cc3d02032ed4080c1010b3d1b2e3658c3c8c5f11fc317c48b0b95041608280d28bcf0b042f3c2bb0bcf413415fc53d057f0afc2f3c6dd202d167e3178c3c8b33167c2ccc59907c10b4661882d1988e0b4616885e786a2179e18885e78bce11da3a7cc310e9f063c3a7c0670e9f00dc3a7c30f0e9f02ac00d43e5984a0f92114c229188d1d2e01181c88e93066c3a4c185039d1d0e75787438a2a0f2a37dcc390df71bec3a1c7350bbd183e62a860f982e183a3a0c4930e830e44079473f986a1cfe09d873f82861cfe21384528e7b010c079473b98961cee328873b8e36191208ace11022b383c08ac6c9022b045461f471f8c821c7e33882f68533148414cc2990e3f3dbc38fc2570e3f1b9c38f403b9d7a00ee320803b8ce200ee01d82f68e33427c38cc37721b10a8615087188e6f124c1594323864630c2373cebf0dcf1ef475e46c78a4a1b1e15386c79ede1b1e28686c78dce1b1a15dd04f05770aec39bc5530e6d1ce67f08739931a3f7a375c83f03d508f6023823c8beb266c2fac19b0beb04b4184c3090beb28342fac5f5164501ee522807b949e072a03cc17d00f3064403cc08900f301ec03c4243988e090e62482438622090a2decc3b0b7b063c2de46738dd619ce3398c308e6f428417147358ec21cd63ae86d389be079226bc03109ad18d678886359e2618d631a86d3908630fa338cebf0ce33af4338c7bd0ce3083461f4437833a10de21b84608c6f428431bc54b0c6f427c1bb46039fc2180e4c58fde8b43049c2074327864e117a1e2c03b00f50af61e282bd986a0af634582bd8d060af654382bc888b312c222c5a1088b1bd422243b193460ec61d8834e810302042dd453b806614ee24980fc878711fc1e1c53b08290a2e369828b8e6a180a113c735044f1b4c11341fd8da607f639a8670832f065c0fec63703f9093e0cb824f8c6e093a047c197011f18dc145400f801e023a053c637014d09d631b8274878318dc1e042a38c6e0f0a10ac6370429086e0cb821a83a318dc0e840d181a20a8a2f9c6370be507ee0cb81fb8c6e07ea15dc73505750f2e0cb83ca85c71b4c17143778da60dda2a1c7350a85154e39a855285731cd415c429d8c6e0a760cb829c842718dc109c19704251c660cb8e828e0b065c742401980323a7a2dec719187514d60b485358a6a172a24cc18f0bf911162c08445888a12662de8499949e12621a0c2e9068331541a0c925068324741a0cc3d06830d0461f45fb89d207222cdc3450b37072c2cdcbe906d9088e61a82238446173a2b7c0370bf50b5e62882d794960b5e5dd82d68a73019c29cc4290275132603484c98c521326382813a86573154195cbb50ba101ee044807a857b30d415ec59b057b33ac2ce429788aa30c2040c16b0b6d00be1d7802f805e020213dc53904f70af413dc6dd099109b6210826d885209b61958c4a844309b4110c56f187d003e00c800f852e003e752800f801e08867458221993e3a32068c63701a30344110ce2b044338a4110c22104f51b7681386dd8dba40a239ad06f0e6b1cd439bcc470e6f41c439bc7370e730ff46254737a0de1cde1fb90708e6b41bc39ac3f920e11b4e86786d38982433200cc019032f1b4c0cbcc31032f39ec0cbc1971cf11b4e61c86d39cf61b4e3b28e78801f3a74007427b8be609ea339c6730da71b4c62347338e921cce3a282368e6304ec398c39b0e63019c398c74718611cbe28b81488bff17fc809472d9766072a388c1a908c111ce61f847398aa11ce38884728e572ed41ed43f580820fd61fa80fc8e530e8c39444c18982314a394c72918910c6e7e5831b86363f3216cc2d9187d1a9661c86a587361a9635285aa8e53019c1fd40138276004e00981408e4f03c4393c0fb0e4f015c391c0270391121e7b7848785a63db21dcc3bd0773168c12441498322052624383b8819f165c067c477019f033c0a4c14906891c7e242824c8e3302ac1434385870a1c6665583868e2f273438bc9c70b291c5662587158e421602307c60f18a915e638f8579941215e2368ce110da31b44707471186da1c460c68711868a1c461b5870f8ba61c3e07085c68e1b30fc386c36b0b8d1c2e34885c48e1310bc384cd1106e91c1e044850a84c705f4131407989fe) (ReplayFast.packedGroup 6 0x1dec61f470988f207b2353c77d0d4f143c353cc510d4f0a0c353c2850d4f163c353c58d0d4f312c353ca570d4f311c353c2f90d4f056c353c3030d4f0b94353c5fd0d4f207461c46918d4e1a421e9c50f07a731441e9c2cf07a70f4c384cc470e1314dc384cbb50e1315ec62a45378e1231420b9c1730bdd0ff638d864287a70f4c1fec53707fb0a141fec74b07fb190c1fec77f07fb0ff43c0c0f100811dfe167877f8a1e1dfe178877f8af63152380cc390e031c04284474b8e421d2e2c68c4a8c87163462543d38b1e0f4e3be83d28a6f1df429bc15b0a6f0c1c1e9406b80d614de02d874a87a717b41e9c92507a715ec62a430382b60c0e12f830285ff1b2c17fc2ff0c8503de07b83d385660f4e1e9853687eb0dd41fac1690ef10ede61a83b794ba0ede62583b782b20ede27483b787ea0ede24983b7987a0ede5da83b68efb241461c477b85d2103a178cc5105e32ed4178cc1b06e90ba617882e985d21dee61e877b926631523bccc3d0ef3124c159476584fa1d9628c876598a21d96167876586ea1d960b487658eca1de6483877991f61de661a8779987e1de63bc877b976a1dee61e877b85661dee2c7877b8bae1dee249877b859a1dee086840e8ef315ec62a47658b1e0b923b0cc05080d1cfe0ab82e68c030694300c74d046d0bfe17f860182b6180660d8601887e18063658601987e1806499860185e230f20dac60103690bf617e873f84be1cfe1a082328e7b199439ec03118611c2e23d8c468d97056c365c2ff0bd907a60f48695852a03ea348c3d301ed142640e8232852f00c414bc041052d0fde316859c852f0a5c6234335866a14221d2c04101e90e1661d838584c20e160f1809b8162026a046c3f7011b298462540839892020e041808d811a0e120b2c3a502cb059461a426982fa09a613482928c631c0c318c0dd03bd180600486908917097c245c48b03c9152e3858c3c81170b74045c08b081d151e16d854780de0b7226dcffb09b71bb47fc449d816e1276628849d8b0e314a202c4050ea911c64118c3888d71d5409d4405904630e2010c04300431cf4010c4050043008407844058086101639e840581e2101603284ce859b151c166c5510c0107c602181f1806207c62388476816f314c05bc0b703e3163462541c3986a070e62981c38832070e0a081c380de0dea05bcc53016f152c05bc761016f315405bcc41016f1c8405bc71b016f056c05bc695016f161c05bc58d016f330c05bcc35016f027c05bc2f9016f1c4c05bc73b016f2e8c05bcba1016f21ec05bc879016f218c05bc873016f12d405bcc39016f11ac05bc943016f097c05bc49d016f02dc0e1c293038717f40e1cc470387181c0e1c73f0387070c0f8c14103e30dec0f8c2fb03e30b2c38641c38852070e0b281c3884e070e13681c39892070e2dd81c3868a070e00181c38392070e02b81c38086070e01881c38c62070e3b28c30816f30d405bc09f016f0be405bcc53016f218c05bc1c3016f07e405bc607016f13fc05bcc47016f02dc0f8c41903e315341bd41c3986a070e04f81c398a6070e0c781c39862070e26481c3893a070e12f81c385f2070e5d181c390f6070e43c81c390c6070e43981c38e7e070e05b81c3988e070e21e81c3880a070e3b281c38282070e1bd81c38586070e07f81c38a9e070e16681c389fe070e23c81c3838607c609d81f183ce07c602181f1805607c623b81f192ce07c64b881f1989207c602381f18d5e07c626d81f08387070c365c1bd0d951d960b2876584da1d962dd87658df21d962cc8344880b314c202cba3080b2e84202cc3f080b1c34202cbe9080b2f9c202c2fb080b073c202c37b080b1694202c165080b09b420240b7813e02de23d80b7816e1a0239fcc350e7f314c39fcba10e7f13a439fc4190e7f1c3435dc2fb06f502de1f780b7816e0e42235cc3908d730d4235c09f08d73104235c23308d72474235c45908d70d04235cc3f08d70a4c235c4e908d7063c235cc3108d71324235c11f08d716ac235c1b308d71cfc235c1cf08d7140c235c11308d711ac35dc43d0d751cfe61f873f83f21cfe303873f89fe1cfe623873f8a9e1cfa34acc530d2b30d434ac09f0d2b310434ac73b0d2b2e8434ac87b0d2b21e434ac8730d2b12d434acc390d2b208c34ac2330d2b116434ac2930d2b063c34acc310d2b183434ac4c90d2b312434ac11f0d2b16ac34ac4290d2b1a543b2c4c10ecb2cf43b2c1cf0ecb0dec3b2c1f90ecb151427f47618af6314a013c09f004f1a04013c0270d511cfe61a873f88f61cfe1f7873f80821cfe04f873f80ae1cfe340873f987e1cfe274873f88a61cfe354873f804e103a39dcc290e77306c39dc3b71895108e1f784238152108e21186588993188c264473194ae1cc61e98731988e1cc602080f28e3b15fc38ec58b0e3b08b462a40b7892602de05b859e8e0b03ec382c0570e951a5661a869588521a560bd869582261a563988695987e1a5621e86958b2e1a56623869580861a5602b86958d2a19822c2c0950721152e2c78c5285030a0439f4227895e089a1bbc3770a95006600c8eb6885b006475a40d181a21c12139c273085b09842c241a58eca069661881a5834a10b63b08c3a82cb10b4629415b82b6059661a81658e3a05960b28c4086930d2461c43d799fa0f5a362c66b0e75)))) (q (q (q (ReplayFast.packedGroup 6 0x30d4055c0ab0cc1085661f82158206103a08ac4230905034e62080d3920a034e47e80d3987e034e130821c80530854014c0a700530924014ce110053383c014c115005300a4069c0d31869120e28284838912120e7a28483849a120e28a848387961212216c6cf188d003e00c800f801e3b5a00cc0d100330064216ce99085b10b4241cc3d0a2910b6068842d803210b674c842d885a120e2418ea4884718d4211c76b18750c6e257831b988e0c6e339831b8636312220dc75f08372e842c143fb98960fee54c823887f31e741fcc04303c9034606883f79caa0fde0ad8e5287a709d41e9c3c707a70a441e9ce2907a7043c053433985ee0ce661d83398c6a0ce679583399d8e0ce612983399e3e0ce679c83398a1a0ce6291833984020ce67eb833985160ce67ea833983fe0ce62908339890a0ce6282833984a21b9218dc33906370c6c618436fa11a0dbe1b7908e87a31b5c61f43b7897e3b5a0c0cff3030340240c0d00b03033fe40c0c6ed1fd905e617b8179830205e60bc83b78c2e0ede32083b787760ede24283b7849a0ede12b83b784ba0ede14483b7a00e0ede3ab83b7a0420ede80e83b78a7e1d4a191d0a10e3101ce4b8832280e301cc038c071076f15641dbc4b7076f18cc1dd40eb823e03ae07585da85ef412417bc335208d081e2818207840e0bda0afc15f076f19dc0e541a5834a30e21a1c1590d1d0d060ab83418b260d0617c8c4a864f30e4193c25f064f1f7c193c7cf064f1f8437d42fd962a0bf6623804085e7146421142d5986a0b5604f82d589d20b5613082d585ea0b5625a82d58a1e0b5628c82d5882a0b5662882d5885e0b5624982d588360b5630982d5876e311a167c069059f188c167c34302750a1661d8285814a1b62141cfe9050714f4141d007203509f61fc83d081e703c4079c63d01e5044670881119c1e04460888704844b30fc112cf6d044b1b9c33d41db986a076e54483f682e730fc0b9c36b02e705cc38641b387460fea0c3c54f05b5006e00d85f882ef042c2d5406b989601ae60c8646807b295c623401b8a1e006e628801b8e76006a01acc3f006b1b0416a4025987a0096118844e803b047c00ec1b30b55006e287801b98a2006e3be801b8036007600e80259872009640e80258b1a009662580258b1e0e5200ec01b003b1df400ecc39003b207400ec01d004b0d04380401d850a007600d801d84fa007661c801d8c02007640e801d986a0076167801d8a1e0076628801d8d4e007620a801d962600763b2801d86ea00760b4801d833200761e9801d987a00762b0801d8efa007628c801d85660076352801d80d2007609d801d8832124a00dc76500370b3c00dc50f0037314400dc6a700370dd400dc1690037066400dc41500370f4c00dcc3d0037158400dc77d003709f400dc51900370a1400dc517003700d400dc25f00370bf400dc2310037113c00dc1db0037002400dc01b003b311c00ecb11003b096400ecc39003b0c9400ec6a5003b01a400ec01d004b30d4012c143004b04ec012c2f3004b1064382401d8e3600762c68c4a80370f4c00dcc3d0037145c00dc27d00370b3c00dc50f00371a9c00dc375003705a400dc77d003700d400dc2fd003708c400dc44f0037002400dc1db00370acc00dc25f00371d9400dc1990037158400dc28300370a1400dc01d003705dc00dc025003730e400dc32500371a9400dc0690037132400dc62d003730c400dc2250035009616780258a1e00961428025850600963be80258d4e00963b28025806a009613e802587a600961ba802582d2009617e802585660096118802583b6009661e80258a2e009622780258012009600e802582ee009612f8025833200962b08025804a00f6034803d8d4a00f63998c38804b1d94012c285004b15ac09d401d84be00760cc801d882a00760e7801d830e00760c1801d84b2007661c801d823e0076351801d8992007600d801d803a00966188025861e0096012803d989200f6193803d8c5a00f622f803d989600f661a803d883200f639086a8806b143c01acc51006b1a9c01ac3c3006b0a0c01ac1e5006b00d401ecc47008100d61e98035987a00d628b80358a1e00d662880358d4e00d61e18035850600d60f68035889e00d6004803583ca00d63b28035859e00d61ba8035833200d620a80358ac200d63be803584fa00d628c8035850a00d658a80358c4200d6255803580d600d62518035807a00d6618803589ba00d63b380358e7a00d632980358cda00d62b580358af600d62c68035806a134662a84d198961346268877f97661dfe1a2877f8a161dfe0e5877f866a1dfe1ce877f8b761dfe53f8c48806b004c01ac03502811dee285877b8b1a1dee19a8150806b00d4220406b987a01ae0f6806b889e01ae004806b83ca01ae0b4806b856601ae249806b894601ae618806b89ba01ae3b3806b8cda01aa3b3cc310ecf22243b3c1190ecf10f43b3c4c9187101ae002806b82d201ae39e806b8ca601ae61a806b839601ae20c806b976601ae0a0806b80d61d9a3b2c2cf0ecb143c3b2cc510ecb1a9c3b2c3750ecb05a43b2c3c30ecb0f4c3b2c77d0ecb09f43b2c2830ecb0bfc3b2c3030ecb0acc3b2c7650ef7079406c476598721d96287876598a21d963be876585fe1d960ad87658d4e1d9640e87648e9710fc3a5c5ed0e97) (ReplayFast.packedGroup 6 0xbd2069c4470bad0236130821c8107314c041c42901070404041cc3901072d14041c8fd01072414041c08d0107034c041c379010712d4041c50f0107145c041c5190107020c092cc3f024b0984092c7ed024b1fcc092c909024b04940a6c16d029b114c0a6c40f029b0b840a6416d82d205b6628816d984a05b60fb816d8a5605b602f816d80aa05b6032816d88a205b6309816d885e05b6625816d988e05b623f816d96f205b61d0816d845205b63a7816d86ba05b605982d080cb0154032c06502db05a40b6cc5102db027c0b6c4fb02db0e940b6c0f502db05640b6cc4702db0bf40b6cc4b02db295c2e44125987204920a6cc51029b30940a6c471029b175c0a6c15b029b198404f412598a60496214812591fa0496482812586f2049625a81258a1e049628b81258a320496041812598a2049661281259212049661f812584c204962388125824a0536229814d881e0536170814d8bae05360ad814d8cc2027a092cc53024b10a4092c8fd024b2414092c379024b12d4092c50f024b145c092c519024b020c092cc3f024b2424092c471024b04940a6c2e1029b31440a6cc25029b314c0a6c5d7029b056c0a6c14d02db2c5416a414d82b60536028814d809e0536629814d988e0536354814d8e4205362c68c4a824b013c092cc3f0e6d020e6288083984a020e61f808384c2020e223808385b6020e2078083821a020e2298083823a020e22780838e6e020e0b4808380be020e02a8083885e020e29b808388fe020e6238083885a020e041812583aa049208ec60b0461034e04680d38202034e61c80d391fa034e61f80d398a6034e48280d38ac2034e2a880d38a9e034e13080d38896034e1c280d381a6047627f811d8a5e047617082ec811b0404046cc53011b30e4046c08d023b04740a6c50f029b162c069411d91fa047661f811d84c20476482811d89aa047625a821c811b314c046cc39011b23f4046cc3f011b1fb4046c7f3011b2424046cb3d011b2d0c046cb45011b0404046c471011b10a4046c379011b12d4046c50f011b3144046cc25011b0474046c4ed011b11fc046cb15011b2c14046cb79011b311c046c1cf011b1d3c046c549011b3154046c409011b0cac046c2f1011b05b4046c14d011b1804046c0b3011b091c046c72b011b0234121ca5504872fcc121cc4b0487072c121c4eb048708a4121c5a50487090c0ef411d8a1e0476628811d984a047628c811d8a2e047625a811d9872047647e811d987e0476130811d8fda04763ee811d967a0476491811d888e047644a811d92760476492811d92420476207811d8a6e04761ba811d98aa0476086811d88a60476623811d8afa04761f4811d85ae047623d811d823a100624983a487b7295c2004101987a040661c8101967a040647e810198a60406214810188e204065a18101921204064828101987e04062f3810182020f6e49283db8af6315216bcc4b05af12d416bcc5105af0f6c16bc2d708d3184c234ca5d08d31144234c89108d3222c234c89308d3311c234c41508d30e34234c3c308d316cc234c74f08d32c5c234cb8b08d31694234c31908d308e4234c6b508d30bf4234c5dd08d3178c234c1e508d313e4234c27708d32a84234c2db08d30f142bb410198a204066128101987a040662981018bf2040625a810189da040658a8101960a04065bc8101988e04060e781018a92040662a8101881204061958101820211a6178846982da11a6300846994aa11a2300c3430c03027c300cc4b0c030d04300cab30bad15262bf85498afa15262eb8549989615260ad85498e42152623685498d52152604f84e889db12d4276cc5109db13b42a4c42f0a932ed42a4cc550a9315fc2a4c57d0a93175c2a4cc4b0a93056c2a4c7210a93295c2a4ca5f0e15135662884d5984a135617d84d58a92135620484d598aa13565bc84d48bf331442fccc250bf330f42fccc530bf30de42fcc2fb0bf333242fcc4090bf331542fccb790bf32ed42fcc5cb0bf3027c2fcc6250bf30d042fcc15b0bad179e2c38c5289e3056c278c09f0c49107e20f8c4a8913197c2eb43b998960ee684d83b98d5a120a127c00f049f0344127c019049f0c6c127c3f7049f108c127cecf049f130c127cf23049f3cf4127c5f3049f0f1c127c2a1049f3a6c127ceb1049f3b2c127c4bf049f3c7c127cf39049f146c127c525049f14a4127cfd9049f3a54127cead049f3b1c127c4bb049f3c6c127cf35049f1444127c523049f0804127cfd7049f0604127c55b049f149c127c00b049f157c127cc31049f029c127c217049f0f2c127c485049f0934127c489049f1484127c1ff049f3f54127cfef049f4014127d021049f0004127c483049f4004127cfe9049f0a24127c4a7049f0974127c3b9049d13767f484dda002120e17b848289a31bac61d427b89e209ea257c641187112ae06884ab87ee12ae21184ab863612ae17b84ab9d3212ae75884ab9d9612ae25f84ab9e3e12ae79c84ab8a1a12ae13a84ab878e12ae15084ab9d2a12ae75684ab9d8e12ae25d84ab9e3612ae79a84ab8a0a12ae15284ab840212ae7eb84ab987e12ae7b784ab821e12ae29084ab814e12ae0ff84ab842e12ae7ea84ab879612ae7f784ab890a12ae80284ab849a12ae81084ab84ae12ae00084ab84ba12ae14484aba002120e80e85e68157)) (q (ReplayFast.packedGroup 6 0x1974113c81d044f1454113cea5044f3a54113ceb1044f3ab4113cecd044f0edc113c2d1044f3b5c113c5f3044f0f1c113c2a1044f0344113c81d044f3a94113ceb1044f0bb4113c515044f3a54113cead044f3b34113c255044f0aec113c3c9044f3cfc113c527044f0f44113c513044f1494113c529044f0a0c113c55f044f437c113cc51044f13ac113c87b044f2e84113cf2b044f17c4113cf39044f089c1dd44eb903a13ae62884eb983613ae61884eb8a6e13ae3ac84eb8ef613ae04384eb889e186a26ec57b18a5136e1f28c3889ab1ddc61f441f82b6107e390841f883e04ea267cc41099f1c84267cc210edd0fae1f58c40898f161c62944638e523122113c50d044d0fae39083ea82bb31040aecc1f02bb057409d442f989610be19a842f874610be18c842f94b2311a1cbcc53072f163c2314271987e09c613882d883af12140ebc1ff03af09340ebc3a103af095c0ebcfef03af0974217417f82fe075e1cb81d780ea075e0eb849a8913312c244ca5d00d509c613881c888d30a2c234c1ff08d33fb4234c3a108d34014234cfe908d340842344471873211c62a98471857218da234d0010771118e62984638cc6118e32684639882118e2c684639896118e39084638b0e118e2bd8463985e118e628846398aa118e52e8646885f402c200c2890803401c200c2f708034084200c00109050dde30b83ba8307383c0c1c1050307060c34c4175a1be05d628281758a4205d60ff8175874205d67f48175a00205d680e8175857e05d62418175858205d613f8175877605d612381758aa605d686b8175a1aa05d6850817582ea0dde1bb84018c82100684f8401890a100615c8401849a10061cc840184ae100613d840184ba1002113c523044f089c211c20105150eae75f83ab87563af20b6cc4702db3fe40b6c4a702d904167088105820a383a0b6d00509b9045675281159d8e045625d81158752045679a81158a22045608a816d8a4605b6290816d840205b60ff816d851605b61d0816c840b3afc102cebd040b082c10243f7814e085a102c20518ad00360b0800d9d620036176800d8986003615d800d9e7a0036289800d84ea00361e3800d8542003674a800d9d5a0036766800d897e0036168800d9e720036286800d854e0036294800d85060036763800d897600361d4800d9e6a0036282800d854a0036100800d851600367f9800da0120036007800d855600361e8800d8abe0036618800d814e003610b800d8796003614c800d83fe00361d0800d9fde0036802800da0420036000800d89060036800800d9fd20036144800d865a00360068212867305c4231416b989605ae53f816b8b7605ae0b5846286370c6c19c4179863605e62118178844b108c11242f786361d5a150c3f705410a662118298844f108c113c2f7044d07f617b81fc832f108c0cbc3f7032f0c6c0cb408f87ee023a0e8c3f703a1085e1fb821680170c6c00544018636131a0fdc42303f70fdc0fd428986360a221f4c2f70a850a761fb829c8427108c109c3f704250f4618d851e849b108c126400f801e0f46211855a8793108c1e4c00f07910ea62118f1a87430c6c7ea439985ee412a00cc0191d9d03460688e9a85db006476842d188463c7a15dc4231e450a2e18d8fd685070c6c7ec427f85ee4132123c2f7209d05860688e9882bb05740b0cc4102c324140b0c82302c1060e7088183821e0f420b6cff302db14b40804097812e133a0a6c763029b1d1c0e7410185ee04067f981019fde04068058101a03e040629f81018002040615d810185160406826810189b60a0a041cc39010723f4041cc3f0107314c041c4290107020c080c905020330ec080c16d02033144080cc2b02030534080c101030731540c1ccf7030724240c1c183048f091c13fc4b504ff146413fc27704ff09fc168c2d105db0e64176c58d05db312c176c0d305db0bb41d0c92507430bc41d0c5d70743056c17c40d3987e034e27480d3821a034e0ad80d381a6103a176cc3d05db30fc176c2d705db113c176c1d705db0754176c2ed0743175c1d0c44707430b6c1d0c40f074308241d0c0ff07430d741d0c3c50a150d761ce835d87521102176c15b05db1c84176c705082d0b5e61e82d798a20b5e24982d7856e0b5e15882d7888e0b5e0b482d78bae0b5e1ba82d782b61a4216ac72105ab114424442d198720b4648282d198a60b4621482d192120b4667b82d191fa0b4661f82d1829a0b462b082479876091e0b6824798a2091e61582478202091e62a824798a6091e1bc82478b1e091e2a782478aa2091e27882478bae091e22382478856091e22c8247987a091e04d8243889e04720c1cc39030724140c1c329030712d40c1cc39030723f40c1cc3f0307314c0c1c083030724140c1c16d030731440c1cc2b030705340c1c101030731540c1ccf703070e640c1c58d0307312c0c1c2430307295c0c1c56d0305090e25a82439876090e1788243987a090e1308228830730ec0c1c183048730f4121c261045330ec114c09f046d060e628818398aa060e4928183976a060e2eb8183885e060e559818388fe060e0c18229865607ce0f9850a82db161c629414d98720536482814d98760536629814d8a2e05360c88328824b1dcc092ca5718a104062bd8c528107020c080cc3b0203241461c409b8136) (ReplayFast.packedGroup 6 0x152e87f854b896e152e042854b987e152e48e854b98a2152e5d0854b90be152e051854b85f2152e303854b8a9615f6064857d8bde15f61b58c388a9731542a5d0f50a970b1c2a5c5590a9743fc2a5c4b70a9702142a5cc3f0a9724742a5c85f0a97052c2a5c0a30a9731442a5c2f90a970d142a5c14f0a9705042a5c37b0a970bec2a5c3b50a970db42a5c6d70e590216628808582ba02160518085810a152e623854b8d02152e05a854b8d66152e20c854b8aa20dea042cc51010b152c042cba1010b028c042c2f9010b3154042c607010b12bc042454b82ba152e051854b8006152e329854b8ca2152e618854b89d2152e018854b80ae152e0f2854b8392152e24d854b884e152e2a7837a810b052c042cc55010b028c042c15d010b150c042c515010b1b84042c345010b152c042c169010b2ed4042cbb3010b072c042c005010b02142bec1650afb1bc42bec23b0afb04ec2bec1410afb004c2bec37b0afb31242bec2cb0afb03fc2bec54f0af90216051808585f2021636280858b76021619a808584da02164fd80858a16021609d808582820216009808586f602166248085810a169616585a581fe15f6161857d80c215f6159857d846215f615a857d892615f6227857d863a011a2a5c14b0a9731542a5c3450a973a942a5c15d0a9737dc2a5c3d30a970a842a5ce950a973ab42a5cec70a9705842a5ceb10a970bb42a5cecd0a9709542a5c2bb0a970edc2a5c2d10a973cfc2a5c87b0a973cac2a5c00f0a973ce42a5c51b0a970aac2a5c3d10a97043c2a5c0a70a972e842a5c0a30a970be42a5c6ad0a97426c2a5c54b0afb05942bec6f10afb04ec2bec1410afb0dec2bece2b0afb13a42bec4870afb03fc2bec2fb0afb0b4c2bec2170afb008c2bec5250afb0db42bec4670afb0f2c2becff90afb14a42bec9250afb12142bec2830afb3d1c2bec2510afb157c2bec50d0afb0ea42bec5230afb3cd42bec2010afb14142bec28b0afb14842bec1810afb07fc2bec3a10afb3fbc2bed0050afb40842bec0010afb15f42d2cc490b4b08ec2d2c6030b4b30e42d2ced708a915f6715857da1be15f6276857d9dae15f686a857589560eea2a5cc550a97028c2a5c6c50a9716ec2a5c3350a9709b42a5c9fb0a97142c2a5c13b0a9705042a5c37b0a9731242a5c0ff0a970bec2a5c4ed08cd137e0fa84df8cda137e26f8704897312ec25cc3a908a910e632a8439897210e6256844e86bb05a41aec39d06bb0d7421cc2b5087307b421cc2790871115679a81748843028c210cc3d0843314c210c58f08431634210c57b0843161c210ccc308433104210c43b0843312c210cc5508433144210c92508432ed4210c2f90843031c210c5cb08430bc4210c47f084312d4210c14b0843217c210cba108430d14210c32b08430db4210c2fb084306e4210c54b0843079c210c0410843311c210c379029f09b41904131976a14da040c15d0103028c040c16501031084040c42901031064040c42701030c84040cc490103124c040c0fb0103010c040c03101030a5c040cc3101033374040c653010319b4040c96701030204098c5750263053c0e540c5986203160b280c58852031620c80c5884e031619780c58642031622a80c59892031624980c58e4a03164b380c581f603162db80c58086031638b80c5818a04c6098857d8aea15f60568c5886430594190c4210b7505ce61f81738c0e05ce2e58173882a05ce5d98173829605ce42f8173974205ce0b983208adb00c40bf441f82ba107e051841f82ca107e20c841e8ab7028c2adc55b0adb000c2b6c6510bf5156e0ae855b8146156e1fd855b8dd2156e330855b89d2156e0b2841f8926107e2dd841f81f6107e20f83448a9319442a4c66b0a931bc42a4c3450ded150e0158543817603ea235c42908d5008e340802380461aca297cbb30a5f072c297c4eb0a57194c295c4d30a57128c618449588b2125624a85c08a3f1abc28fcc570a3f041c09f44f1988e13c626384f1808213c6186835889db1384276c4e30d5d13ae0d284eb99ae1b4a26eccd71861131e62384c7808212921fdc3fb063110ee620843b985e10ee625843b8b1a314a20fc66d09bd0e5e1e3839785220e5e71583978d92029a190c1cb06430dac190c0c90bdd0c0e29e827e844f085c1e5415d82ba089e62082278b1e314a0aec15d044f241461c41639896058e62881639846058e58a81639406058e0a885ca82bb05740b1c58f18a5057632e815d986205761cb815d98920576033815d8cae0576051815d89ba057662a815d98a60576214815d82c6057661c815d87d605760ae8c4a82c70e5c0b1cc4902c7028c0b1c65d02c719340b1c66302c7195c0b1c4c702c713740b1cc5502c731440b1cc4102c7306c0b1c2c702c715640b1cc5302c710a40b1cfa502c743d40b1cc3102c7019c0b1d02902c712f40b1c46302c7311c0b1cff902c7298c0b1c41f02c704ec0b1c43b02c70b940b1c43f02c71dbc0b1c30302c730fc0b1cf6f02c7043c0b1c58d02c7312c0b1d09b02c719140b1c34502c710bc0b1c31f02c70e0c0b1c45b02c7114c0b1c32102c707dc0b1c1cb02c7058c113d0ff044f404c113c4b7044f30e4113c663044f30f4113c657044f38ac113c5f3044f0f1c113c2a1044f0344113cf47044f3144113ca63044f1934113c605044f))) (q (q (ReplayFast.packedGroup 6 0x116332804580ee0116023851e805f314c017c00d005f055c017c43b005f056c017c57b005f3154017cc41005f161c017cc51005f10fc017cc3f005f0214017cc3d005f0bfc017ccc3005f0564017cc4b005f295c017c32f005f00bc022c47f008b11e4022c481008b115c022c535008b0de4022c54f008b113c022c1cd008b09bc118402f82ae00be21d802f82b200be625802f82b600be628802f94ae00be197802f98aa00be11d802f988200be21f802f987e00be2f6802f8e7e00be042802f9e8e00be61e802f85fe00be0a9802f82aa00be275802f805600be01780458a6e01162958045892a01160b4804582a201163bd804584620116159804593f6011602280818362020606c808198920206040851e805f3a94017c515005f0574017c6e1005f37dc017c15b005f055c017cc55005f3104017cc51005f10fc017cc3f005f0f4c017c2a1005f3a54017cead005f043c017c0a7005f0564017cc4b005f08ec017ce2b005f085c017c3cb005f11d4017ca57005f0cbc017c607005f3e94017cf6f005f0584017ceb1005f0bb4017cecd005f0954017c2bb005f0edc017c2d1005f3cfc017c513005f1494017c529005f0a0c017c2c7005f1564017c87b005f052c017cba1005f19a4017c37b005f3cac017c4af005f0bec017c54f005f3ce4017c485005f1434017c251005f148c017c3a9005f0804017cf35005f0a2c017c505005f1484017c1ff005f0e84017c02f02e701ac0b9c65302e730c40b9c56d187100be0ae802f82ae00be7d2802f82b600be62a802f988200be21f802f9ede00be752802f8a2a00be0b0802f9d6200be176802f8dc200be6fb802f987e00be1e9802f854200be74a802f9d5a00be766802f84aa00be15d802f879200be1db802f85a200be79f802f8a4e00be1e8802f9fe600be296802f805600be0ac802f989600be52b802f865e00be11d802f805e05ce3298173986205ce2b68c38805f40a4017cc49005f0564017cc4b005f3154017c6ad005f426c017c15b005f437c017c3fb005f0d14017c645005f0cd4017c50b005f00bc0b9d0d702e7119c0b9c3bb02e72ecc0b9c5ff0201059e05a8167817e059e6248167873e059e22781678362059e0db8167988e059e020816782a6059e0aa81679892059e25281678872059e25681678616059e26c81678d5e0842042cc41010b24942f64081808e020626c808180ee079202ec2af00bb32a4158402f82a600be0aa802f89c200be271851e805700ac017c1bb03cd0036006802f989600be2c68c52801b1084006c0a3001b314c006c58f001b1634006c57b001b161c006ccc3001b3104006c43b001b3154006cc51001b0be4006c00d005f11fc017c48f005f1204017c22d005f14d4017c415005f311c017c02f00bb30fc02ec91d00bb05cc61c402f988e00be11d802f814600be17c802f805e0176136805d810230e2017c37b005f0504017c54f005f0b0c017c2cb0c21003687f800d81460036628800d85f2003662a800d8d5a003621d800d858e0036620800da1ea003684d800d9f4a003628a800d82ba0036370800da1be00366fb800d9d4a0036042800d882a00361ba800d83320036178800d976600367a3800d82ce0036623800d9ff60036020800d8bfa0036340800d81e200360f3800d816a003605c800d87de00360db800d8d660036088800d800a0036297800d87660036336800d9c560036618800d8946003624d800d9e560036038800d9872003676b800d8ce20036006802f80ba00ba0b3cc5502cf31040b3c4eb02cf14ac0b3c0a302cf0be40b3c43b02cf2c440b3c41f02cf08ec0b3c16705d730fc175c91d05d704ec175c14105d701a4175c2eb06bb19b41aecc3106bb128c1aec53906bb17041aec3d718910bae61f82eb98aa0bae1a282eb8a5e0bae36b82eb97d20bae1da82eb8ba60bae41f843684771ba42a441678876059e62a81678146059e17c816782ba059e27581678a56059e20f816789d2059e0a0816789be059e21d816798aa059e051816785f2059e0ae81679882059e27581678a56059e20f81678282059e07f81678276059e03481678026059e27481679622059e5d9816782d2059e2a18167868a059e297816782ce08ee223823b892a08ee159823b846208ee249823b836e08ee0d8823b85d608ee11d835d98920d76030835d86ba0e76357839d8a160e76023839d863a1362175c34505d71914175c5bb05d7250c175c9fb05d72674175c9a105d73124175c53905d70074175c5ab05d7187c2ca41678876059e62a81678146059e17c8167883e059e0a0816781fe059e00981678276059e5d9816782ba059e27581679882059e2a181678bda059e11981678e26059e3928167899a059e11d816782ce0bae62482eb88c20bae03082eb89da0bae28582eb873a0bae1ae82eb85d6147a266c069099b3154266c6f9099b16ec266c335099b27ec266c99d099b2684266c50b099b3124266c539099b13b4266cc39099b30c4266c595099b1184266c817099b13e4266cbe50c41107e213841f84da107a042c15d010b43d4042c43b010b0b1c042c559010b43fc042c4b7010b3154042cc51010b3104042cfa5010b028c042c085099b30fc266c91d099b13342a5c54b0afb311c2bec6810afb02d42bec1c30d65152e62a854ba1ea152e163854b8ab2) (ReplayFast.packedGroup 6 0x23e04781fb9d5a07ee2d481fb857607ee16881fb88ea07ee79e81fb9e7207ee25d81fb8a2607ee28681fb875207ee29281fb8a4607ee79a81fb8a5207ee10081fb8a0a07ee14181fb851607ee29081fb830207ee7f681fb83fe07ee80f81fba00a07ee1d081fb8a7e07ee80d81fb83f6083e123820f8a7a083e800820f84fe083e13d820f8aa6083e1cc820f8572083e10782598b1a426a107c047041f0c8c107417398a205ce1bd817382e609660a88c4684a3139c62b4173888e05ce6288173808205ce078817387de05ce1578173922e05ce61e8173808a05ce0028173883205ce0e1817386f205ce00d817284970204125c00d049730e4125cc53049733e4125c58f0465020662980818102092e2c78c4084231bc4108c6e904230cdc343408182ba0206108808181460206040824b9896092e0ac847c8287050c125c13b049710640114081801a020662980818102092e61c824b9046092e2c7823281030844040cc5301030034040c0a301030944040cc5101030964040c9ff01033124040c42901030204125c2eb049704ec125c665049730c4125c4bd04950bae0ad82eb82ae136a161c72305b10abe02b82af987e0abe16c82af89d21c9a12cc25104b3314412cc00d04b3314c12cc21104b1058e628816394ae058a12cc15d04b3010412cc0a304b330e412cc82304b31cfc12cc259055f2494157c91d055f30f4157cc3f055f0114157c47d055f015c157c2f9055f012c2ad42598af63152128c58718a508466298211842209462c78c408423084461c424f82b6093e0ab85ec84230844127c00d049f208c127cc53049f163c119421198a60846108824f8b1a312a108c00d0423208c108cc470423314c108c57b04233154108c2110477280c11dcc5104772c5411dca5704772e7411dcc030b9508462c38c5282e731440b9c4d302e717040b9c07b02e720fc1c6415187b6314206dc4e505690206033808189ba1012023cff9008f311c023cdf7008f3a94023c6e1008f1454127400d801a011e12f8047994e011e62080479872011e48280478876011e39f8047801a011e65380479882011e61c8047920a011e21d8047858e011e27a8047a1aa011e76b80479f4a011e12f8047a1be011e0ae80479bee011e75280478146011e62980478b1a011e2bd80478b0e011e6258047a136011e62a80478ab2011e6288047a1ea011e356804784b2011e1198047872a011e1bf80478e26011e39280479252011e48e80479c56011e61e80479e8e011e61f80479ede011e37080478a2a011e087804787a6011e17c804782c2011e05380478542011e27480479d62011e10b80479d2a011e17680478796011e75680478986011e23a80479d9a011e1db80478576011e25d804785a2011e1e480478752011e79f80478a3a011e79d80478a26011e1e880478a1a011e29280478a46011e29480478402011e14180478516011e7f980478a5a011e0228047988e011e7fc80478302011e3038047808e02061ba8081882a02066028081962202060a780818c82020609d8081890a02060348081849a020679b80818a0a0206290808183fe02061d080819fde02068028081a04202060008081a1fe020625b808187760206255808182da02067958081867a020643b85aa808f3dbc023c161008f3ac4023c2ed008f130c023c2bb008f0f24023c51d008f0f44023cc3f008f0574023cdf7008f0f4c023c2a1008f3a54023cead008f3b34023c3b7008f0b44023cf3f008f144c023c525008f14a4023c283008f043c023c0a7008f085c023c3cb008f11d4023c4bb008f0ea4023cf3b008f1434023c523008f0804023c28b008f3fcc023c52d008f3144023c87b008f2e84023c669008f3cac023c6410ae901163408045816a1aca01dc475007712ec01dc3a900773cd401dc50500770a9401dc29900770804234400d801a00ee629803b8b1e00ee620803b920a30e2017cc47005f123c017c4c7005f10b4017c417005f0c2c017c06308a500360ae800d81460036006802f82b600be0ab802f82b200be0aa802f82a600be620802f9f4a00be21d802f858e00be629802f8af600be2c3802f998600be62a802f8ab200be628802f810a00be17f802f987a00be7a3802f8bda00be21f802f987e00be017803b988e00ee7fd803b891e00ee020803b8bfa00ee275803b805600ee0f3803b807200ee13e803b81b600ee01d8045892a1da201dcc3f0077145401dc6e10077314401dc87b0077052c01dcba1007719a401dc04500773cac01d4039836e00e601c8047988e011e2478047987e011e6618047874a011e0248047852a011e62b8047820e011e20780478aca011e2a780478aa2011e22780478626124a01dcf6f00773a9401dc16100773ac401dc2ed0077057401dcdf7007730fc01dc3d300770a8401dce9500773ab401dcecd0077095401dc2bb00770edc01dc2d100773cfc01dc5130077149401dc52900770a0c01dcf390077143401dc5230077080401dc28b00773fcc01dd00900770f2401dc52700770f4401dc55f0077312c01dc6ad0077426c01dd0df007701ac01dc4070077194c01dc6510077301c01dcc31007738ac01dd0d70077065401dcc3900770eec01dced7007700ec2554045836e0116247804598920116214804586f6011623180458a9e01166188045889e)) (q (ReplayFast.packedGroup 6 0x1164016c57b18a9007e08280a68027004c00fc307003f056c00fcc51003f30e41f240138146004e00680139876004e625801398a2004e17c80138e76004e61c80138026007e378801f8dd2007e2dc801f8b02007e22e801f93fe007e623801f9892007e3a7801f8c9e007e333801f868a007e2bd8c548027208c009c00d002730ec009cc5100271cec009c0a30027004c00fc3eb003f1c8400fc57f003f0c0400fc961003f315400fc91d003f116400fc925003f30fc00fc2f5003f13a400fc4b5003f146400fc4510e6d004e0518013801a004e62880138e76004e41180139876004e17c80138026007e618801f8062007e142801f8a72007e02b801f896a007e2b5801f8a32007e624801f88be007e055801f968a007e61f801f81d6007e315838c8027028c009c00d00273144009c73b0027208c009c2f900271324009c01f002730fc009c05d00273124009c4290027105c009c13b0027004c016c061005b02ec016cc47005b280c016cb15005b00b4047c043011f13dc047c573011f25bc047c5b5011f047c047c39b011f1304047c1a3011f067c047c5c9011f12d4047c57b011f0de4047c2fb096500b661d802d98a200b617c802d811e00b661e802d899200b601680db846e036e28384ee805b03ec016c02d01b7208c06dcc5101b7069406dc2ef01b7047c06dc5ab01b7007406dcb4301b71ecc06dc39b01b707e406dc4ff01b7039c06dc0db02570de4095c06d0257146438240e785f6039e66480e78a8a183a05dcc510177028c05dc00d017730ec05dc2f90177132405dc05d0177312405dc061017710a405dc04101771a0405dc47b0177008c05dc72f017700b405dc005017701bc05dc06d017702ec073cc3d01cf036c073c32901cf08dc073c1e901cf15a4073c34701cf0d341c440db9046036e62880db8e76036e0d280db85de036e08f80db8b56036e5a180db8f7a036e1bc80db8736036e25a80db84ee036e0fc80db960a036e2e480db89fe036e0b480db9762036e25480db98aa036e2b880da8177208c05dcc5101771cec05dc91701770e3c05dc57f01770c1405dc71d0177315405dcb0b01770f7c05dc2f101770d2405dcbb5017706d405dc2a90177052c05dc15f06550176411805d87ba01764ff805d8c5601760d2805d8b6a01762d8805d829a0176582805d8482017628385fc803f30ec00fc4c9003f314400fc2f9003f1cec00fc4e9003f007c02ecc4900bb105c02ec02300bb311c02ecb1500bb023c02ecc3d00bb098402ec1e300bb08dc02ec4b500bb146402ec5c900bb1c1402ec49300bb05a402ec1d500b9023e628808f962a023e116808f8af6315200fcc3b003f0be400fc3dd003f27fc00fc1a5003f007c047c329011f08dc047c5190e4d007e020801f8086007e17e801f8c4e311a006c00d003f161c629400d98a600362c6800d98a20036006801f811e007e00f80bb90de02ee67080bb82ba02ee05180bb989602ee0a880bb988e02ee05d80e79882039e0ab80e78afe039e17c80e798aa039e1ba80e7976a039e61e80e7808a039e27480e7987e039e4808c388177003405dc08f0177007c05dc9051871023e629808f984e023e628808f8b16023e2c4808f9882023e6168c4a803f314c00fc587003d02067528081987a020628a808182c20206758808185da0206766808184aa020615d8081879202061db808185a2020679f80818a4e02061e880819e8e020628980818a4a020629480818506020679c80818a1a020629180818402020614580819fe60206296808188ea020625d80818752020679a80818a0a0206290808183fe02061d080819fde02060808081a01602062008081a0260206808808184ba02061b4808186be020612b8081888202061268081890a020675e8081840a0206164808181760ada00fc00d003f020400fc01f011f056c047c157011f2e4c172401f98a2007e040801f98a6007e006801f8146007e61c801f968a007e67c801f9892007e00f808f9862023e29c808f82ba023e374808f89ae023e13e808f85ca023e2c9808f8afe023e1088c54803f314c00fc01f011f163c620401f8146007e040801f801a007e61c801f968a007e624801f8cca007e20b801f8ca6007e66b801f98a6007e214801f967a007e125801f8982007e0ae801f803e023e2c9808f928a023e625808f82c6023e0b9808f988e023e1668022803f314c00fc01f011f1634625401f8496007e040801f801a007e61c801f99f2007e628801f85ca007e073801f9f4a007e0ae801f98a6007e260801f9686007e59e801f968a007e624801f8852007e66b801f888e007e051801f8992007e2d5801f8256007e332801f8276007e030801f8026007e20b801f8a72007e715801f8cda007e329801fa052007e87f801f9dae007e87a801f858e007e6fb801f9d4a007e17c801f86de007e392801f82e6007e664801f859a007e215801f890e007e62a801f8ab2007e011801f987a007e7a3801f8c12007e48e801f896e007e623801f9ff2007e370801f8a2a007e2a1801f987e007e58a801f82a2007e303801f87a6007e0b0801f821e007e07f801f8596007e29a801f90f6007e320801f839e007e19e801f8542007e758801f856a007e795801f8032007e765801f884a007e253801f9d2a007e00f808f8986023e25f808f832e) (ReplayFast.packedGroup 6 0x1b6150806d9c5601b609d806d828201b67b6806d9d2a01b610b806d80da02f675680bda02202f608a80bda04e02f621c80bb89b21aba059c25f016730ec059cc5101670a34059c1e301670a1c059c6d901670884059c45901670694059cc39016730c4059ccf70167205c059c5ed0167093c059c71301670be4059c4c901670264059c36501670664059cc4701672c44059c06501571c34055c2fb06f1023e12f808f8dc2023e6fb808f84ea023e752808f8a2a023e0b0808f9d62023e176808f9876023e051808f84c6023e62a808f8d5a023e163808f8ab2023e7d2808fa1ea023e628808f9e5a023e007808f896a023e0a5808f84ce023e146808f83c6023e143808f8db2023e61c808f9dae023e22c808f987e023e7b6808f834a023e0c8808f9862023e67b808f902e023e410808f8986023e373808f8c66023e2f6808f849e023e15d808f9d96023e374808f8e26023e17c808f8992023e79e808f897e023e715808f8a4e023e168808f878e023e1e8808f9e72023e150808f8a36023e74a808f8a4a023e756808f8a52023e763808f8506023e25d808f8752023e79a808f8a22023e291808f8402023e145808f9fe6023e296808f811e02ae7a380ab844a02ae0ff80ab874202ae7f780aba01602ae04c80ab988e02ae7fc80ab80ca02ae80280aba04202ae00080aba1fe02ae1bc80ab896e02ae17d80ab877602ae2e380ab8f7205b204cc48f0133010404cc68101330a540f3408f9862023e127808f8992023e25a808f98aa023e628808f8536023e5da808f845a023e340808f830a023e239808f988e023e17d808f86f2019613680c480c715ec031cc5500c71634031cc4b00c7163c031cc5100c71cec031c00d00c730f4031c92500c7018c032c72100cb133c032c5d700cb33dc61c406398aa018e61e8063924a018e6288063976a018e06380638146018e0318065889201962eb806582b6019617c806586ea01962e58065896a01960a58065830a01962188065848a01962fb867880c730ec031cc5100c73154031cc3d00c72ed4031c0a300c7097c031c05d00c7018c032c4b500cb09dc032c5370d2d018e62a8063987a018e492806398a2018e5da8063818e018e05180639872018e67b80638bda018e12780638dd2018e17c806386ea018e2e580638296018e0c280638862018e33c80638bee091202ec92500bb314402ec28d00bb12d402ec2f100bb30e402ec2f900bb33dc12740138b1a004a02dc0a300b702fc02dc49300b7198402dc0050d1500b6223802d8602175a009cc4b00273144009c73b0027016c009c4b50027004c016cc4702a1004e02d80138ac2004e00680139876004e28c80138ad6004e25a8013805a004e009805d9872017647e805d8dde017661f805d99ee0176625805d81460176020805d80ba018e0328063987e018e130806398a2018e39d806386ea018e0b480638112018e0ab80638afe018e180806389d2018e031808f98aa023e3958736811305a4044c0d30113175c044c4930113111c044c89505650196051806582b6019634d806389d2018e236874080bb30f402ec2f100bb15ec62a405b805a016e009805b9872016e47e805b987e016e625805b801a016e628805b8146016e0f1805b987a016e02d805d988e017658a805d845a01762bd8c5480b7314402dc0a300b7003402dc01300b730e402dc8fd00b730fc02dcc3b00b7078c02dc28d00b7088402dc6d900b730c402dc28700b7069402dc02d00b733dc02dc6ef00b7312c02dc73b00b7016c02ec1f500bb109c02ec2f300bb0fbc02ec3cf00bb0c5c02ecc4900bb27fc02ecb4500bb18a402ec5e900bb05ac02ec05d00c71c84031c69f00c7192c031c0b300c7101c031c57900c71654031c63900c72a6c031ca9700c702642e1405d80820176628805d987e0176135805d8e76017601f805d86b601760ad805d8bae017622c805d8af6315202dc04100b7004c02dcc3900b723f402dcc3f00b7003402dcc3b00b7028c02dc28d00b709ac02dc6d900b730c402dc02d00b71bbc02dcc4b00b7314402dc73b00b7016c02ec4e900bb00fc02ec1c900bb0e4402ec72100bb103402ec64b00bb07dc02ec0fd00bb04ec02ec62500bb08e402ec06300bb0de402ec9ff00bb0d5c02ec3811891016e009805b9872016e006805b8146016e61d805b98a2016e146805b99ee016e39d805b82b6016e183805b8bae016e22c805b8af6315201fc4e90d6500b6009802d987200b6006802d99ee00b661d802d989600b6628802d8e7600b6051802d85f200b61a0802d82b600b6016803f846e00fe2eb803f88b200fe2bd8c54805b00b401fc561007f003401fcc3b007f146401fc517007f12d401fc013007f30e401fc8fd007f1bbc01fc0a3007f314401fc341007f09f401fc6a1007f312c01fca57007f311c01fc3a5007f010401fc2f9007f054c01fc155007f056c01fccf7007f1cec01fc17d007f09dc01fc03f00b730f402dc3f300b7140402dc50703cd00fe61f803f8bae00fe069803f888e00fe492803f858600fe207803f85b600fe62a803f80ca00fe05e803f80b600fe083803f8aee00fe044803f807e017612881cc805b004c016cc39005b0034016cc3b005b028c016cc51005b0d04016cc4b005b0be4016c15b005b33dc016c73b005b0a34016c5d7005b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39e2eb80e7805a039e1b080e785aa039e1b280e79a12039e22c80e7980a039e0de80e788fe039e14680e7846e039e18c80e789fe039e2b080e783a6039e19a80e78e0e0b6a062cc51018b004c062c58d018b312c062c029018b2974062c721018b0034062cc3b018b15ec062cc55018b330c062c58f018b1cec062c0a3018b0314073c4b501cf1584073c3c301cf1cac073c36101cf039c075c45901d717b4075ccf71871039e12f80e79876039e05180e7846e039e0c780e79862039e61c80e78c96039e67b80e78ef6039e2f680e7888e039e48e80db80f20b6a062cc3b018b0a34062c459018b30e4062ccf70bd902ae22380ab923a02ae16c80ab823a02ae02780ab817e02ae0ea80ab8e6e02ae02a80f4811f015c047c4fb011f07541584089988e02267b6808982c20226758808985da022661f80898dce0226765808984aa022615d80899e7a022628980898a4a022629480898506022613a8089878e022615080899d2a022675680899d8e0226129808985a2022679c80898a1a022629180898402022614580898302022600780898a3a02261e880899ff202262af8089844a02260ff8089874202267f7808988020226802808984ba0226810808984ae02260008089849a022624280898796022610b8089814e022670880899c1e022636a80898d9a05b202dc27d00b70be402dca5700b7055402dc15300b7311c02dc48f00b7010402dc3a500b7012402dc1e700b702fc02dc29f00b7110402dc44f00b7114c02dc20905bd011e5838047962202aa014c063005315ec014cc550053163c014c00d005330ec014cc5100531cec014c029008f30e4023c05b008f1164023c261008d016e051805b801a016e628805b8e76016e61d805b8026016e2c7805b8af6016e62a805b80c6016e014805b80da016e61c805b80b602262b080898a3202262b580898b1a022611b8089811e02260ad808982aa02260a980898e7e02262eb8089805a0226377808991fa0226492808985b2022604480c5823a031629b80c586ea03160e980c58376031613e8038811f063c047cc31011f312c047cc51011f028c047c2f9011f0dd4047c2f1011f05a4047cbb3011f0314047c141011f023c06dc8fd01b7034c06dc70501b7075416b408f8466023e11a808f888e023e32f808f87e603da02dcc3b00b70a3402dc1e300b501b661d806d814601b625a806d851a01b60f1806d9872016e22c8047987e011e47e823280530034014cc3b0053018c014c0a30053098c014c013005315ec014cc5500531634014cc4b00531ab4014cc5100531cec014c2c700531564014d09b0053163c014cfa50053330c014d0df005343d4014cf2d0053097c014c08f005302cc014c56b0053145c014c51900531584014d0ff005318cc014c4b700530eec014cc39005333dc014c81700532084014ced7005300a4023c221008f1164023c261008f09dc023c5ed008f093c023cc3f008f3db4023c5fd008f1ba4023c713008f0be4023c4ef008f1b9c023cc47008f38ac023c365008f0664023c759008f00c4023cb11008f1c34023c1ed008f30c4023c04700b70dac02dcbe700b706fc02dc6d100b7060c02dc14d00b7188402dc14700b716cc02dc6f909f100a679680299d4a00a628a802982c200a6758802985da00a662580299dae00a62618029857600a679e8029904200a640b802999ee00a612f80298dc200a66fb802984ea00a661d8029814600a613180298d5a00a684d80299f4a00a66288029801e00a611b802980ba00a60c780299e8e00a661880298a2600a6155802987a200a6014805b988e016e7fc805b94ae016e29b805b86ca016e0b4805b9766016e588805b8e3e016e765805b897e016e168805b8d8e016e79c805b8a52016e286805b8506016e2af805b818a016e715805b878e016e150805b9d2a016e756805b9d8e016e25d805b8752016e79a805b8a0a016e152805b8402016e145805b8302016e255805b923a016e127805b80da016a062c6e9017b0cdc345405b988e016e7d2805b9d4a016e28a805b82c2016e758805b85da016e261805b8576016e79e805b9e8e016e289805b9d96016e25f805b8d8e016e294805b8506016e168805b9e72016e286805b8dc2016e6fb805b84ea016e053805b8522016e150805b9d2a016e756805b9d8e016e25d805b8752016e79a805b8a0a016e152805b8402016e145805b8302016e007805b8556016e1e8805b9ff2016e2af805b9862016e356805b8146016e715805b8282016e255805b923a016e02d80bd8bda02f67b680bd8e26011a036c11100db0414036c1d500db02fc158405b8146016e02d806d858a03da014cea500531454014c16100533ac4014c2ed0053130c014c2bb00533cf4014c00f0053144c014c2ab00530f44014c0a30053123c014c0410053079c014c44f005319c4014cecb005312fc014c6c7005314a4014c283005300a4036c24f00db111c036c91d00db0fcc036c2d900db0f9c07a40299d4a00a628a802982c200a675880299d9600a625f802985a200a679c8029891e00a6020802983ce00a60db8029805600a661880298dc200a66fb802984ea00a6356802998a200a6051802985f200a633f8029808a00a6340802986ea00a6014806d800a01b6029806d817201b65d9806d852201b6345806d807e) (ReplayFast.packedGroup 6 0x45622c8115987a045610e8115896a045628c81158ac2045616c8115881e045605f8115824603da063c007018f0034063cc41018f0444063c147018f0494063cc3d018f2494063cbb5018f031c08ac157022b056c08ac159022b093c08ac5d7022b312c08ac81d022b15ec08accc3022b04ec08ac2f1022b051408aca45022b10c408ac1510229055e09281578222055e6208157987a055e4928157801a055e5da8157818e055e0038157828e055e05181578af6055e2c681579986055e62581578276055e17882f88277310409dc4b50277052c09dc43102770d1409dc67902770cfc09dc36d027717dc09dc91102770bec09dc24502770de409dcb130277062409dc18b0277059409dc4290277172c09dca45027701ec09dc59b027705c409dc5ad02772b0409dc5ed0277175c09dc81d121904960888125828e04960958125800e049661d8125801a0496620812581460496046812584c2049625a81258ad6049628c81258b1a04966258125824a04ee623813b8276055e0ad815782ae057e492815f8bae01720abcc3902af028c0abc11102af051c0abc12b02af30ec0abc08d02af15ac0abc51902af31040abc4b502af00340abc26102af15840abc58d02af312c0abc12502af311c0abc13b02af056c0abc22902af20740abc5d7015504ee33f8660800f001c09dcc410277241461c4007828e001e003813b801a04ee620813b85ce04ee40e8c3882271d842e540078222001e0a380078146001e00381138dd2044e33281139862044e2c681139896044e10881138a92044e13e8113988e044e01980f0820b2f94388402589d200961f7802587ce009633080258aca09c2003c111000f051c003c12b000f028c003c4e9000f0034003cc41000f30e4003c81d000f2414003c37f000f30f4003c58d000f312c003c007004b21ec012c125004b311c02240079e56001e87f8007a1ea001e0888007828e001e16380078af6001e2ac8007896e001e2c68007a136001e62580079986001e0958007801a001e62080079872001e40e8007920a001e119800785d2001e1bf8007987a001e3a680078146001e2748007804a001e86f8007800e04160928105892a0416623810581ee0416249810587de04160788040800f0034003cc41000f0444003cc39000f2414003c81d000f0dfc003cc3d000f04ac003c0a3000f13a4003c007020b2c74082cc47020b1a04082c493020b0fbc082c0f10081001e05180079882001e00680079872001e40e80078e9a001e48280078222001e0a3800785f2001e5d080079f4a001e1198007923a001e7b780078256001e08780078be6001e7158007878e001e150800781a2001e6fb800786fe001e61e80078dc2001e0538007842e001e10d80079d66001e17680078e86001e766800784aa001e15d80078792001e1db800785a2001e79f80078a4e001e1e880079e8e001e28980078a4a001e29480078506001e79c80078a1a001e29180078402001e14580079fe6001e29680078d5a001e76b800789d2001e2e580079762001e6018007980a001e2578007a1ae001e76380078776001e25d80078752001e79a80078a0a001e290800783fe001e1d080079fde001e80580078802001e12e800784ae001e1268007820a001e0a080078276001e081800780d2001e2d58007803a001e1158007800e044e0e78113853a044e62481138226055e01f8157879a1552082c427020b053c082c493020b1a046234025801a00960a380258146009658b8025804a041620a82f8804b0034012cb17004b30e4012c905004b1d34012c81d004b0444012c147004b04ac012c0a3004b13a4012c2f9004b172c012cc05004b0094082c565020b0504082c13b020b01a4082c3dd020b001c6244025896a00961bd8025820a00962058320800f0ba4003cc3d000f12d4003c2f9000f0dec003c535000f153c003c2cb000f19bc003c2b3000f0094003c493000f0c74003415198a2054648e815185e205465da8151828a166a0a6cc51029b072c0a6c07b08c904c613f813184f611c2095cc3f025730e4095c131025704ac0a3c59118a504c647e813198a604c62c78c40825730e4095cc3f02570444095c00d0257314c095c58f02573104095c91d0a1104564868115867e2442082c4290209044662a81118af6314a083c53f020f0b04083c6dd203504161bc8105898211aa006c00d020b3104082c58f18a5007e7b6801f82c2007e758801f85da007e61f801f8dce007e765801f84aa007e15d801f9e7a007e289801f8a4a007e294801f8506007e014801f8542007e74a801f9d5a007e763801f84a6007e168801f9e72007e286801f8a46007e100801f8516007e7f9801fa012007e007801f8a3a007e1e8801f8abe007e625801f8d5a007e84d801f844a007e0ff801f8742007e7f7801f8802007e802801f84ba007e810801f84ae007e000801f8772007e126801fa002007e242801f9fd2007e1e5801f8666007e00f8216801b0034082c58718a500360068c5281f70f1c15040eb81121bca073c3350a15031624780c58872079a031cc51026100a613a83968027116462a400d98a2003600680139876004e05180138e76004e00980298b1e00a62c680298af600a66618029989600a662a802980c600a601480c58e42031652e80c5818a039e3b880e780da)) (q (ReplayFast.packedGroup 6 0x7600e804f8222013e629804f809e014661e8051924a01462eb80518e4201462c68c4a809f30e4027cc41009f0444027c01d009f05cc027c177009f23f4027cc3f009f2414027cc53009f0984027c17b009f00b4027c051009f1634027cc39009f3104027c8fd009f2414027cc3f009f3144027c5d7009f2494027c4c1009f312c027ca5d009f013c029c08300a73124029c40700a73014029c36100a712d40464051987e0146028805380a602c610a80b18ac20e12027cc3f009f0984027c0b1009f12d4027c519009f0fd4027c04f02ad02c661f80b1889602c6058818b83a6062e08e815682f700740bdcc4102f7314c0bdc72102f71634625417798a605de3b881778b1a312a0b9cc5302e731040b9c01d02e730e40b9cc3b02e724140b9c77102e71634625417180c2096a0b5cc4106f905167fc8145988e051676b8145987205160bd81458e72051630b814580760eea00ecc53003b161c00ecc53003b00740a2c58d189503c62c68c52803b03c400ecc53003b044400ecc41003b30e400ec01d028b24140a2c14502d7056c0b5c5d702572494095414581e2051604f8145987205166208145803a051647e8145987e051662981459212051627481458fe605163f68145920a05162bd814598a205160888145800e051617c814580ae051661e8145976a05164928145828a05ae116816b85e205ae25a816b850a05ae17a816b844205ae013816b8b8a05ae623816b887a05ae084862080af027c02bcc5100af0be402bc4e900af310402bc08d00af098402bc4b500af146402bc56b00af08a402bc2f100af198402bc2d700af075402b4145835205160d68408803b0b9c00ecc51003b03c400ec09f003b314c00ec111003b001c00ec01d0289058e0d78163967e058e8098163a05204020a8c09f02a3063c0a8c03102a30efc0a8c6950451051604f8145988205161ca814586fe05161198145987a05162238145923a051622c8145987e051610e814589d2051625a81458a32051624980f6803b314400ecc41003b006c00ec233003b0b9400ec0b7003b0e5400ec37f003b247400ec459003b30f400ecc3f003b0a4c00ec1a5003b222400ec2f9003b063c00ec65b003b0074618412b987a04ae04f812b923a04ae22c812b987e04ae10e812b845204ae28c812b8ac202aa078cc5301e3161c0784093812604ae050874081e30b1c078c12b01e31564078cf2b01e3003c078cc3901e33104078cc3b01e32414078d0ff01e3314c078cdf701e31304078c11101e33e94078ced701e3001c078cc5101e343d4078c23301e3106c078c4b701e30dfc078c2e701e3111c078c91d01e330f4078cf4701e330fc078cf6f01e31b84078c10f01e31474078c3d301e3029c078c3d101e30a84078c0d101e31634078cc4b01e3426c078c6ad01e30e54078ce2b01e3085c078c21b01e31d0c078ceb301e33b34078c2ed01e30954078c4bf01e30aec078c2d101e33cf4078cf3901e3144c078c50d01e31494078c52301e314a4078c20101e30a0c078c28b01e33fcc078c52d01e30544078c0f1028b30c40a2c75d028b160c0a2c491028b11340a2c515028b0f2c0a2c01d028b024c0a2c0a1028b05640a2c157028b15440a2c0bf028b04740a2c41d028b01540a2c05f028b03cc0a2cfdf028b07840a2c041028b3fb40a2cea5028b3fe40a2d00b028b40140a2d021028b00040ae401d98a2007661c801d89920076274801d85f2007600e81458b560516022814482bf181c0e7415d9dae057661c815d88ea12e20acc5a106f5055e22381578392055e16682d881e330fc078cc3b01e3001c078cc3901e33144078c41b01e30274078c03101e314e4078c0f102af31240abc27d02af00940abccdd02af2cfc0abcc4702af181c0abc1cf02af0c940abc1770921054662981518b1a054662581519882054608881519876054661c8151920a054662881518466054648e8151987e05461bf8151987a0546223815185ce05460038151883605461728151967a05465a28151971e054662481518852054608d8151986205463ae8151822a054624881518aa2054609d8151817e05461ff815189920546022815185f205462d58145988e0516303861c82771cc409dc535083904ae2bd8c52824b30e4092c5db024b334c2f5411598a6045662081159872045661d8115920a045611981158eba045620d8115888e04562c1811583d604563068115896a04566248115885204561bc8115898204562628115896204562f5811591c2045661f8115840e1352088cc55022315ec629406d987601b63a284d0800f001c036c58f18a5003661f800d9eda00361d5800d8a42075a003c007001b161c62940079882001e0068007800e01b640e8c38800f001c036cc5300db1634036cc4b00db3104036c72100db0444036c14700db0574036cc3b00db0034036c0a300db00b4036c5d700db1164036c23700db3104036cc4b00db1c84036c5d700db0574036cc3b00db1164036c92500db30f4036c06d022b076408ac4510461044662a81118af6314a003c00702233144088c58718a5001e62980078b1e001e2c38006818f4354063c5f1018f13cc063c077069d001e62080078222001e0a380078256001e0518007800e031e61d80c7818e045637481158dde04562f6811585d2045648e8115924a) (ReplayFast.packedGroup 6 0x3cfc040c51301030a9c040c52901030a0c040c9430103056c040cc53010315ec040c58701030624040c7e701031304040c05301031ab4040c25f0103295c040c60701030604040c057010310f4040c09d010315b4040c05501033fe4040c1c30089015e07280578232015e1a28057839e015e0d486fc80ab3e9402aced700ab30e402acc4100ab051c02ac01d00ab207402acea500ab058402aceb100ab0bb402ac4c300ab0aec02acecb00ab12fc02ac2d100ab3cfc02ac3c900ab144c02ac2ab00ab0f4402ac27500ab0f1c02ac2a100ab3a5402acead00ab3b1c02ac4bb00ab0ea402acf3b00ab143402ac2a700ab14a402ac28300ab3cac02acf3500ab141402ac2a500ab080402ac28b00ab3fcc02ac52d00ab208c02acc5300ab163402ad09b00ab161c02ad0f500ab15ec02ad0ff00ab437c02accf700ab0b1c02ac00700ab002402ac07100ab073c02ac06d0955014e62a80538af6314a016c0410189007600e802d8b0e314a00ec053003b027c00ec111003b310400ec01d005b3144016cc39005b0154016cc53005b1634016cc4b005b1c84016c5d7005b2494016c053005b1164016c02d00af297402bc8fd00af241402bc90900af0a3402bc4b500af146402bc56100af034c1fa4055803a01563b8805598a601562c68c4a80a73104029c01d00a730e4029cc3b00a72414029c77100a7314c029c58d1895007600e80538b0e314a019c1c70201009e61e802784c2009e27480278cc2009e249808e803b30e400ecc41003b014c00ec8fd003b30fc00ec905003b242400ec033003b314c00ec09f003b0074013c111004f0154013cc3d004f2494013c5d7004f056c013c4e9004f009c02bc58d1895009e6288027987a009e5da8027924a009e04f80279872009e17c802785e2009e1168027896a009e0c280278b7a009e14680278652009e61880278442009e0138057834a015e26480578b8a015e62380578bd2015e07680578382015e2bd80578c42015e0e2840880ab30e402acc4100ab014c02ac8fd00ab30fc02ac90500ab242402acc5300ab00cc02ac11100ab04ac02ac0f100ab175c02acc4b00ab056c02b405398a6014e08880538066014e00e805398a2014e04f80539882014e61c805385ca014e173805386fe014e1198053987a014e2238053923a014e095805388b2014e61f8053816e014e00d805381ee014e1498053817e014e0d2805383260a02019cc53006700cc029c58d189500ce6208033822200ce6288033987200ce61d8033920a00ce1198033923a00ce61f803398a600ce87f80339bee00ce0b58033987a00ce370803387a600ce150803381a200ce7d280339e5600ce00780339e8e00ce7b780338a3a00ce1e88033821e00ce0538033888e00ce172803382b600ce0038033883600ce87a8033803a00ce16380339dae00ce3568033872a00ce7158033842e00ce10d80338e8600ce75980339d9a00ce176803384aa00ce25f8033857600ce16880339e7a00ce79c80338a2600ce28680338a4a00ce29180338a5200ce1008033850600ce14580339fe600ce29680338a2a00ce1e5803380a600ce86f8033998600ce2bd80338b1a00ce2ac8033a13600ce25b803380aa00ce6248033a04e00ce04080339d4a00ce23a8033897600ce1d480339e6a00ce28280338a4200ce0ff8033874200ce7f78033a01600ce2a0803382f200ce0418033892e00ce0198093823e024e25a8093864a024e358809385f20662041cc3f0107001c041c16501071594041c42701070a5c041c2af01070274041c6b101070564041cc3101071d742264033988200ce6298033987200ce48280339f4a00ce24b803386f200ce08f8033859a00ce3ae8033864a00ce6188033828a00ce01980838b0a135a040cc49010330fc040cc3b010330e4040c9050103001c040c22f01031d34040c41101031134040c49701030594040c5650103109c040c2970103056415740559bee015661e80558dc201566208055923a015661f8055821e015605380559876015661c8055920a01561ca80559c56015610b80558a2a01561e5805587a601561508055843601563a180558d5a01567b78055888e01560ad80558836015679580559f4a015676b8055885201560b880558236015661880558eba01560928055823e01560f580558b06015622680558eaa01562358055892e0156085805586f601562b380558142015681480558c2e0156166805581fe01562298055877601562498055823a01560408055882601560f0805580aa03ca029c11100a730e4029cc4100a730ec029c90500a705ac029cc3d00a73144029c39500a708cc029cc5300a7111c029c2e500a7056c029c00700a70074029c23b00a7311c029c04100a7014c041cc490107020c049c0930137069404dc75d013730c404dc5070add024e08f80938c1a024e03480939862024e04e8142810730f4041cc3b010730e4041c9050107001c041c74d01071044041cb17010707ac041c49701071bfc09d40539882014e61d80539872014e4828053872a014e629805385ca014e0ad80538466014e21480538236014e61880538eba014e08a805388d6014e1668092803b0074029c58718a5014661e805198760146223805188b2014616680518a8a01461478051813601460c88242809f1634625401d9882))) (q (q (ReplayFast.packedGroup 6 0x26e2e3809b852a026e17d809b81ea026e1bc809b88320e42049c09f0127314c049cc3d01273104049c43f012709e4049c5ed012730fc049c54501270de4049c4270155008604f802198a600863e980218982008661e80219882008667b8021828e0086003802194ae0086197802186f2008617d80218042024e0958093811a171a010c7e700431f84010cc4100432074010cc3d004333dc010c25f004310fc010c5ed004330fc010c44700431164010c2cd00431514010c26900430a4c010c56d004313fc010c1bd004301f4010c65f004301d4010c0d90043037c010c49300430084039c1f100e70f3c039c47700e701cc624408f8102023e620808f9872023e0a3808f803a023e411808f98a6023e2c3808fa1ea023e87f808f858e023e2bd808f8ab2023e25b808f8b1a023e84d808f9f4a023e76b808f903a023e752808f987a023e28a808f82c2023e758808f85da023e261808f8576023e3e9808f9d7e023e765808f897e023e168808f9e7e023e1e4808f9e8e023e289808f8556023e1e8808f8312023e3f0808f8982023e370808f80a6023e356808f9bee023e25a808fa1be023e410808f99ee023e12f808f800e023e61d808f9e56023e0f5808f887e023e79c808f8bda023e61f808f9ede023e286808f9256023e087808f87a6023e226808f8a4a023e291808f8542023e294808f8402023e74a808f8506023e145808f9d5a023e7f9808f9d8e023e296808f8976023e1d4808f9e6a023e282808f8a42023e0ff808f8742023e7f7808fa016023e0478093988e024e7fd8093891e024e02080938bfa024e8028093a042024e00080938046024e61880938126026e13e809b818e026e1dd809b8802026e0b1809b8906026e12e809ba002026e12b809b9fd2026e126809b9fc2026e7ef809b890a026e1e5809b83a2026e212809b877a026e124809b839e026e056809b8b46026e4c883e081273b5c049cea501270584049ceb101270bb4049c4c301270aec049cecb012712fc049c2d101273cfc049c3c90127144c049c2ab01270f44049c525012714a4049c28301273ce4049c50d0127148c049c20101270a2c049cff3012714b4049cfef0127402c049cffb01274014049d02101270004049d09b01270624049d0df012730e4049c1470127024c04dc3bb0137100404dc1630137120c04dc25d0137400404dc25701373fa404dc24d01373f8404dc48501370f2c04dc1d10137109404dc1cf01371d242194093828e024e86b8093a1aa024e6018093980e024e279809396da024e5b780938b96024e18c8093880e0c22011cc5300473104011ccf7004717b4011c81d0047097c011c09d004715b4011c54500470de4011c74b00471064011c1210045023e411808f8b1a023e84d808f8b0e023e0c4808f8fce023e3f0808f8982023e40e808f8d5a023e86f808f84be023e0a3808f800e023e52b808f8c0e023e197808f86f6023e2a2808f8ada023e21e808f8232023e30b808f839e023e0b183ba81033104040cc390103051c040c01d0103208c040cc530103161c040d0f5010343fc040c2c7010315ec040c559010312dc040c58d0103426c040c18901032074040cc3d01031b84040c51501033d1c040c05301031ab4040cdf7010312d4040cea50103437c040c8210103205c040c25f01033e94040ced70103056c040c71b010338ac040c081011f1274047c09f011f0234047c287011f0a34047cf2d011f0644047c09901d502067d280819e8e020676b8081987202066208081828e020600e8081903a02067528081987a020628a808182c20206758808185da02062618081857602063e980819d7e02067658081897e020616880819e7e020628980819bee0206370808184ea020638d80819c5602061e380818542020674a80819d5a02067638081897602061d480819e7602062868081854e02062948081850602064a1808182b60206411808198a602062c38081a1ea020687f8081858e02062bd80818ab2020625b80818b1a020684d808187920206155808187a202060c480818fc20206260808180a602063568081a1be020667b8081800e020661d80819e5602065d180819e6a02062828081854a02061008081851602067f980818a5a0206040808f988e023e7fd808fa012023e041808f8096023e026808f821e023e053808f842e023e1e5808f890a023e14c808f849a023e0ff808f84ae023e1d0808f9fde023e802808fa042023e083808f848e023e04780939ede024e255809384ba024e1dd80938512024e17b80938c2e024e80e8093884a024e15f8093832e04c2047c1eb011f30ec047c4d1011f2104047c8ed011f0d14047c461011f06741b8404d9e56013676b804d9872013661f804d803e013626883768097012c026c04d011f02843594083987a020e04e808383860112040cfa501033d1c040ced7010330e4040cc410103051c040c01d01032074040cea5010330f4040c51501030584040ceb101031f4c040cebf01033b2c040c4bf01030b44040cdf701031b84040c27501031c6c040ce2b01030f1c040c2a101033a54040cead01033b1c040c4bb01030ea4040cf3b01031434040cf2b01033cd4040c50501030a94040c20101030a2c040cc3b01032e8c040c00701031f84040ccf7010307ac040c2ed0103130c040c2bb0103) (ReplayFast.packedGroup 6 0x1004019c25d0067095c019c24d00671214019c3cb0067085c019c1d1006738ac019c42500670e4c019c6230067073c019d029006700cc2ef404d828e013686b804da1aa013630b804d980e0136279804d8db60136203804d80d20e0a01fcc39007f30ec01fcc31007f1d7401fcc41007f051c01fc01d007f208c01fcc53007f161c01fd0f5007f43fc01fc2c7007f15ec01fc559007f12dc01fc58d007f426c01fc053007f437c01fc821007f205c01fccf7007f001c01fcff9007f015401fd005007f38ac01fd021007f188c01fc001007f177c01fc6db007f0cf401fc61701010036620800d987200360a3800d803a0036411800d98760036629800d8b0e003687a800da1fe0036163800d8af600362ac800d896e00367d2800d9dae003640e800d9d4a003661e800d8a2a00360b0800d9d620036176800d8986003615d800d9e56003679e800d879200367a3800d8a260036155800d87a200362c6800da1360036661800d974600365d0800d804200366fb800d8dc2003613a800d80a60036356800da1be003667b800d84be0036003800d82b600364a1800d8e26003638d800d9c5600361e3800d8542003674a800d9d5a0036766800d897e0036168800d9e720036286800d854e0036294800d85060036006803f988e00fe7fd803f891e00fe025803f8abe00fe041803f864e00fe618803f83d600fe026803f821e00fe053803f842e00fe1e5803f88ea00fe25d803f875200fe79a803f8a0a00fe152803f853200fe100803f83fe00fe145803f874200fe7f9803f9fde00fe804803fa00a00fe810803f800200fe01f80959ede025622a80959fc202567ef809586660256229809580da02562ef80958216025630b80958776025625580959d7a025632080958f82023e4c8808f932a0f82036c06900db18a4036c567189100fe0f5803f987600fe61c803f91d200fe036803f91da00fe420803f8bbe00fe1a2803f8c5200fe230803f989200fe1f8802c801b3e94006cf47001b3b5c006cc39001b3104006c147001b0074006c81d001b3a94006cc3d001b1454006c161001b3ac4006c2ed001b130c006c2bb001b3cac006cf3d001b144c006cdf7001b1b84006c275001b1c6c006ce2b001b0f1c006c2a1001b3a54006cead001b3b34006c4bf001b0b44006cf39001b1434006c2a7001b14a4006c283001b1c4c006c943001b056c006c823001b30ec006cc53001b161c006d0f5001b43fc006c2c7001b15ec006c559001b12dc006c3c9001b0aac006c3d1001b1634006d09b001b330c006cba3001b2e84006c021001b014c006c6ad001b437c006c821001b205c006ccf7001b097c006c007001b295c006c607001b1904006cec7001b12ec006c3a9001b3cd4006c505001b0a94006c201001b0a2c006cff3001b0604006c52d001b003401fc10f007f029c01fc217007f0f2c01fc485007f0a6401fc24d007f07fc01fc257007f0e8401fcfef007f015401fc48f007f17f401fc327007f07ac01fc03f011f30c4047c08f012b3dbc04ac25d012b100404ac3bb012b435404ac617012b17c404ac4f3012b1b6c04ac845012b01dc04ac069012b18a404ac345012b053c1c1408f98a6023e52b808f9746023e474808f9082023e2ef808f868a023e034808f829e023e09f808f85a60dea01fc041007f027401fc095007d01567d280559e56015676b8055987201566208055828e015600e8055903a015675280558a2a01560b080559d6201566fb80558dc2015613a8055878e015615080559d2a015675680559d9a015625f805585a2015679c80558a1a015632080559d8e015625d80558752015679a80558a0a01561528055840201561458055821e01560538055842e01561e58055853201560ff8055874201567f7805585da015626180558576015679e8055879201562898055855601561e88055854e01562948055850601567f980558a5a01560c080559046015662980558b0e015687a8055a1fe015616380558af601562ac8055896e01562c68055a136015661d805580a6015686f80559042015640b805599ee015612f8055800e01567fc805580aa023e802808f8ada023e810808f9862023e000808f8eba023e047809b9ede026e255809b88aa026e1dd809b894e026e30b809b8c2a1b6a047cc39011f30ec047c75d011f07ac047c8e9011f01b4047c5df011f185c047c615010305b41dd400d9dae003661e800d8a2a00360b0800d9d620036176800d8986003615d800d9e56003679e800d879200367a3800d8a260036155800d87a200366fb800d8dc2003613a800d878e0036150800d9d2a0036756800d9d9a003625f800d85a2003679c800d8a1a0036153800d8a520036141800d98720036320800d9d8e003625d800d8752003679a800d8a0a0036152800d84020036145800d9fe60036296800d987e0036036800d86d6003630b800d839e00361dd800d97ce0036044800d801a02063878081809602061e5808183060fda010c02101033144040c58718a500860a38021803a008661c80218fa6008626080219882008640e8021987a008625a802180a6008667b802184be00866298021810200860478021813e008613380218042026e623809b891e026e020809b8bfa026e0f3809b8322026e227809b8126026e095809b811a026e132809b851a)) (q (ReplayFast.packedGroup 6 0x20e4019c83b00670d14019c32b00670db4019c2fb006706e4019c3790067073c019c41900670634019c1a1006708b4019c5cd00670be4019c7310067030c1ff4023893a008e0ad8023924a008e25a802399ee008e0a38023800e008e62980238b0e008e66180238af6008e6288023976a008e5d080239746008e010802383d6008e41c80239076008e1a280238656008e1b6802385f6008e0dc802386f2008e0e780238832008e2138023831a008e24980238e6208b2010c81d004333dc010c25f00430694010c327004317f4010c03d0c5d0036006802198a200862c38c52801b30e4006cc41001b051c006c01d001b2074006cc3d001b12d4006c053001b33dc006c25f001b0034010c0210047008c019c08d006730fc019c91d0bd9008e04f8023987a008e25a80239882008e0a38023800e008e43c80238bda008e21f802398a6008e223802388b2008e61f80239986008e13480238526008e0c88023831e008e04980239862008e27f8023889e008e03e802380ea008e08e8023816a008e06f80238086008e020802381b2008e0ab8023988e008e2648023884e01ca010c00d00431274010cc4100431c6c010ce2b0043056c010c05300431ab4010cc53004312d4010cc3d00430234010cf2d0043027c010cc3900433104010c14700430074010c81d00431b84010c51500433d1c010cdf700433a94010c8230043437c010c8210043205c010c25f00433e94010ced700430b1c010c587004315ec010c58d004343d4010c5590043426c010c26300430a1c010c28d00430644010c099004318cc010c0890ce90036010800d98720036620800d828e003600e800d903a003661e800d8dc2003628a800d9e8e0036029800d8d5a00366fb800d896a0036752800d9046003686f800d99ee003612f800d9f4a0036163800d800e003661d800d9e5600365d0800d98a6003687f800d8b0e0036661800d8af600362c6800da1ea00362ac800da136003625b800d801a008e2f68023887e008e22380239256008e61f80239ede008e087802387a6008e15080239d2a008e75680238066008e62380239ff6008e24780238082008e2fe80238056008e193802383ce008e0f58023889a008e0d88023836e008e011803f986200fe01f804d8bbe0136085804d8c2e01361dd804d809a0156715805580aa01b6281806d841a01b6105806d889e01b603b806d80da020613e808197a202060248081869e02061d780818942020662b808182a604ea036cbb100db3b5c036c16100db3ac4036c2ed00db130c036c2bb00db3cf4036c51300db1494036c52900db0a0c036cecd00db12fc036c2d100db3ce4036c50d00db148c036c20100db0a2c036cff300db4024036c3c900db0aac036c3d100db14b4036d0f500db43fc036c2c700db1564036c4b700db426c036cc5300db2e8c036cba100db1ab4036c5cb00db066c036c18d00db3f84036cfed00db4014036d02100db0004036c15d00db0f2c036c1d100db0ef4036c0e500db1914036c34500db0594036c6bb08cd01562a3805585ba0156094805582460112026ced7009b30e4026c81d009b3a94026c161009b3ac4026c2ed009b130c026c2bb009b3cf4026c513009b3dbc026c525009b14a4026c283009b30fc026c3d3009b0a84026ce95009b3ab4026cecd009b12fc026c2d1009b3ce4026c50d009b148c026c201009b0a2c026cff3009b4024026c3c9009b0aac026c3d1009b14b4026c10f009b029c026c823009b085c026c4ab009b0f2c026cebd009b1904026c475009b1f04026c4bb009b0ea4026cf35009b1414026c521009b07fc026c3a1009b3fbc026d005009b4084026c001009b05d4026cfe1009b023c7ef403f9e8e00fe76b803f9d4a00fe61e803f8a2a00fe0b0803f9d6200fe176803f898600fe15d803f9e7a00fe289803f9ede00fe292803f8a5200fe141803f9bee00fe370803f987e00fe1e9803f854200fe74a803f9d5a00fe766803f897e00fe168803f9e7200fe286803f8a4600fe100803f851600fe7f9803f9ff600fe804803f988e00fe247803f879200fe155803f87a200fe296803fa1be00fe12f803f987200fe3e8803f8c4600fe314803f80da00fe75f803f9c5600fe624803f820600fe086803f895600fe016803f872200fe03884f080673e94019ced7006730e4019cc410067051c019c01d00672074019cea5006730f4019c51500670584019ceb100670bb4019c4c300670aec019cf2b00673cf4019c3c900673d1c019c51300670aac019c3d1006730ec019c05300670034019c43f00673dbc019c525006714a4019c283006737dc019c6e1006730fc019c3d300670a84019ce9500673ab4019cecd006712fc019c2d100673ce4019c50d0067148c019c20100670a2c019cff3006714b4019c10f0067029c019cc53006733dc019c5ed006724ac019c8230067161c019d0f5006743fc019c2c7006715ec019c559006712dc019c58d0067426c019ccc300672e84019c02100671ab4019d0df0067097c019c0070067295c019c1810067181c019c32f00671904019c37b00673b1c019c545006712ec019c56d00670ea4019cc3100673cd4019c75d00671414019c521006707fc019c3a100673fbc019c03f0067123c019c041006717f4019c1e70067113c019c07700670134019c3bb0067) (ReplayFast.packedGroup 6 0x464019c14d00670d14019c5df00671884019cbe5086d0096628802594ae009620a8025962200960cc80259872009648e80259082009641f802586d600961278025829a00961a280258c4200962648025820a1bea011cc3900473104011c14700470074011c0030047001c011cc53004330ec010c81d004333dc010c25f0043051c010c58700431634010cc510043312c010c58300430694010c327004317f4010c03d0eb10036625800d953e00364fb8318800730e4001c14700070074001c05300070034001c4b500073104001c81d0007208c001ccf70007097c001c1470007314c001ccc300071634001cc4b00071c84001c4cf000717b4001cc3d0007111c001c91d000730fc001c00300431164010c02100470144011c1e30047103c011c12706f1008661e802198a6008661f8021888e00862c3802198a200862c680219896008652e80219986008625a8021828e00860108023988e008e24780238082008e0f2802383ce008e0c88023889e008e2a7802386f2008e16d802382ca008e03c802381ce1c52010cc3d0043111c010c58700433144010c58d0043312c010ca5d00431c84010ccc3004312d4010c1470043001c010c32f0043027c010c37b00430a4c010c545004318ec010c4ff00431ad4010c0c100f9000e12f80039882000e67b80039046000e62980038b1a000e6258003899e000e61e80038b0e000e628800394ba000e3908003903a000e61d8003828e000e2f680038046000e62380038082000e247800383ca000e48e8003987e000e00380038042000e226800383d6000e5d180038836000e22380038af6000e66180039042000e0f380038066000e2e58003808e000e1a2800380060096012803f81d200fe06b803f814200fe0ac803f882600fe0ab803f8a8a00fe02f803f889e00fe03b8352804b3104012c823004b314c012c587004b3144012c58d004b312c012c721004b2974012c007004b33dc012c4cf004b051c012c5ed004b0084012c1eb004b30ec012cba3004b2074012c821004b330c012c57b004b2474012cc3f004b106c012c023004b30f4012c44d004b311c012c033004b172c012c047004b0d14012c0d5004b1ad4012c0e1004b0394012c003004b2a7c012c25f004b123c012c041004b079c012c1b1004b0794012c92b004b12d4012c03f004b30c4012c5d5004b0f84012c1dd004b1854012c1df004b0094024c1550093054c024c0ef0093012422040258b0e0096628802580820096223802599860096012804d82ca01361bd804d8a8a0136166804d889e01361c8804d8626013624980fc804b30fc012c587004b3144012c58d004b312c012ca5d004b1c84012c147004b001c012c715004b1c0c012c4e9004b0094026c0fd009b0ec4026c3170925011e2dc8047880e011e18c804782ca011e19a804786f6011e17d804788ce011e0c68047825e0c2201fcc41007f207401fcc53007f33dc01fc5ed007f247401fcc3f007f111c01fc25f007f05fc01fc54f007f1d2c01fc379007f085401fc10d007f109c01fc121007f0e4429d4033923a00ce6288033989600ce52e80338e4200ce25a803382d200ce5e28033980a00ce2098033822600ce2dc803381ae00ce0718033817e00ce05a8033989200ce0b280338cb2055a011cc3b004733dc011cc3d0047001c011c58700473144011c58d0047312c011c72100472974011c021004707ac011cba30047106c011ccc30047051c011c32f00470dec011c5450047312c011ca5d00471c84011c81d0047208c011c25f0047051c011c56d004730c4011c5e500471ad4011c0c100470354011c41300471224011c345004705a4011c53500473124011c42f00470d8c011c319004718bc011c99d0047142c011c21f004704641f840219876008667b80218b0e00866288021800e008620d8021923a008661f8021888e008661e80218b1a008662580219986008640e802184be00860a38021834a00863a280218eba00866188021806200860f2802188fe008624780218902008623c802189fa008631780218226008629a8021988e00865d88021989200861978021839e0086033802186f600860048021863e00861668021839a008622780218926008613782ac801b0034010cc4b00431634629400d80a6003661c800d988200360a3800d803a003667b800d801a008649280218bda00860298021988200860068021987200860a38021803a00860ad80218e260086010802398a6008e61d8023813e008e40e8023924a008e25a8023902e008e67b802384be008e0a38023800e008e2c380239986008e2bd802398a2008e02e80238b7a008e1438023976a008e17c80238442008e6188023834a008e0c880238b96008e31780238992008e0c28023804600ce2cf80338b8a00ce0da803383ce00ce0218033808200ce2cb8033819e00ce6238033821200ce195803386da00ce0dc8620804730ec011c09f004716f4011cc3100471324011c28700470694011c22100470be4011c08d00470264011cc470047019402340218042008e62880238b0e314a010cc3900433104010c14700430074010c05300430034010c02300431274010c4b500432e84010cba30043314c010c57b0043330c010c58700432ed4010c15b00432494010ccf70043051c010c00700430084019c1eb0067)))) (q (q (q (ReplayFast.packedGroup 6 0xb6035802d951200b62c0802d8e0600b619a802d8d7e00b6285802d878a00d2013c48f004f0104013c1e7004f06dc013c5fd004f0694013c3a3004f00b4013c4d9004f14c4013c02700770e1c01dc38b007701ac01dca8900770c4431840278266009e02c802780c2009e250868080233b5c008c51500230584008ceb100230bb4008c4c300230aec008cf2d00233cf4008c3c900233b2c008c4bf00230b44008cf390023146c008c2ab00230f44008cf4700231b1c008c52900230a0c008c55f00231434008cdf700231b84008c3d300230a84008ce9500233ab4008cec7002312ec008c3a900233cd4008c50500230a94008c20100230a2c008cff300234024008c00100230234008c5190023043c008c0a700230d0c008d09b0023027c008cc39002338ac008c0270023085c008c1550023054c008c3cb002300ec008c29900230ccc008c32d002307fc008c45300230e84008c13d00233fbc008c4010023004401fc249042500f60ad803d8e3600f633f866080533e94014ced7005330e4014cc410053051c014c01d00532074014cea500531454014c16100533ac4014c2ed0053130c014c2bb00530094014cf2d00533cf4014c3c90053097c014c823005300cc014cc470053123c014c0410053079c014c023005317f4014c1910053113c014c67100533b2c014c4bf00530b44014cf390053146c014c2ab00530f44014cffb0053000c014c05300530bc4014cf4700531b1c014c52900530a0c014c55f00531434014c57b0053330c014c499005330c4014c3430053426c014c6ad005343d4014c6e1005337dc014d0df00530b1c014cc3f00533db4014c029007b148c01ec2a1007b080401ece95007b0a2c01ecead007b3fcc01ec225007b402401ec1ff007b000401ec3a1007b3fbc01ed005007b408401ec03d007f00fc022c519008b43fc022c071008b1004022c483008b007c022c25d008b4004022ce2b008b095c022cfe9008b1b24022c24d008b3f84022c485008b0f2c022c1d1008b0ef4022c249008b02b4022c5a7008b168c022c1ef008b0cd4022c12d008b142c022c3e1008b14c4022caa3008b4044022c40703f900fe40e803f84be00fe247803f808200fe0f3803f8bfa00fe0c8803f889e00fe04f803f843a00fe132803f852a00fe1d2803f872200fe20c803f8a9a0de201ecc41007b30e401ec147007b007401ec823007b15ec01ec81d007b097c01ec033007b311c01ec48f007b010401ec1e7007b008c01ec5fd007b064401ec44f007b0d0c01ecffb007b009401ecf2d007b43d401ec6e1007b145401ecdf7007b014c01ecea5007b437c01ecfa5007b3b5c01ec2c7007b056c01ec71b007b012c01ece2b007b007c01ed0ff00e100ce6298033988200ce0a3803380a600ce0128033804600ce61c8033803a00ce67b8033825600ce01985ec80031504000c001007b1b7480f4033987200ce6208033828e00ce00e8033903a00ce0118033813e00ce012803384c600ce41180338b1a00ce84d8033858e00ce2bd80338ab200ce661803380a600ce001803380c600ce7a3803398a200ce52b80339e5a00ce3568033a1ea00ce37080338a2a00ce6fb80339d4a00ce86f8033904200ce40b803384be00ce7d280339dae00ce003803382b600ce38d803382a200ce0598033882a00ce7158033986200ce28b80338a3200ce2b58033859e00ce87f80338c6600ce25b8033877600ce0138033811200ce2fe8033933e00ce4d28033834a11da013c02708dd00960198025804a00f62c68c5280673104019c0230067027c019cc390067051c019c01d00672074019c0030067014c019c823006733dc019c25f0067001c019cc470067123c019c499006717f4019c327006730c4019c17d00670644019c27900672224019cc530067311c019c48f00670104019c1e70067113c019c1b7006700ac019c5fd00673144019cc410067051c019c007006700f4019c15b00671c6c019c033007f1a0401fc143007f192401fc0b9007f312401fc0bb005900f6623803d988200f60a3803d8bda00f621f803d888e00f62a2803d987e00f6207803d821a00f610a803d81fe00f6022803d872200f60aa80388067056c019c71b00670114019c005006713a4019c14d0067210461f402598a600960118025800e00966208025987200960a38025803a009667b8025800600966288025903a009652b80258eb20096193802591120096110802584be009625180259862009629b802582d20096029802580c6009604f80259986009600d8025804a00ce0fa80338c9200ce4b68033989200ce1988033885200ce543803386f200ce019803d85fe00f6127803d859a1de2019cc3100671324019c141006711dc019c06f0067010c3824025987200966208025828e009600e8025903a009604f8025800e009667b802580060096628802594ae00963ac8025864e009644480258442009600d8025852600960c88025904600962bd80259986009612f80258946009661880258a6e00960b4802580a600960318025804a00ce61f8033806600f62f6803d888e00f6602803d8cbe00f618c803d889e00f619a803d8a9e00f606d850a806730c4019cc510067295c019c41500672c44019c199006730e4019ccf70067056c019c94300671324019c43d00670394019c0570067) (ReplayFast.packedGroup 6 0xecc002cc31000b0e94002c005010b0c54249407f810601fe033807f866a01fe1d6807f989601fe614807f80fe000a031c063010b163c629407f986a01fe316809480c7019c031c08300c70214031cc5500c715ec6294037811e00de0128037891e00de13e8037810600de0338037800600de0318037989600de52b8037948a00de01b807f80fa30c2031c58d18a5009601280638b1a314a012c25f004b2074012c08f004b1264012cc31004b123c012c27d004b024c012cc51004b000c012cc35004b188c012c147004b17f4012c1a5004b0104012c1e7004b020c012c067004b312c012ca57004b2914012ca4f004b0af4012c063004b0cd4012cab9004b0d44012c69d004b100c012c07f004b0be4012c67d004b13fc012c0250117314c045c0130115018e6258063986a018e6188063888a018e04a80639502018e62480638396018e34580638746018e21a806381ba018a04acc4b012b30d404aca890889024e2c38c52811f311c047c08f0127295c049cc510127161c629407d986a01f661d807d8cca01f2042cc1b0109023e625808f8b1a314a03ecc3500fb30ec03ec75d00fb188c03ec13909210186030807d989601f62c68c5280c329740304027988e009e12f8027903a009e61e802788fe009e0f280279046009e25e802787b2009e159802780fa009e0dd8027847e009e29980278356009e10c8027811e009e1868027861e009a047c23d06a9004e0a380138b1e004e2bd80128107020c047c71b011f30d4001408d903a023612f808d8eba0236192808d98620236004856c81132ecc044ca490b9501b60368e108107312c041c58d18a5020654c8081956a05ba03dcc4100f7111c027c147009f3104027c067009f17b4027c71b009d01d603a8c5280f317842ec4077986a01de35e834a80eb161c628407398a601ce61d807386f201ce17a807385f61a12038cc3d00e3000c038cc3500e330fc038c2e100e31b04037c63f081d01b63608e0e80cf2424033c003186901962878c5280c7311c031c1df00c7165c031c31100c7010c1a740239fe6008a030cc5100c3161c629405f8e6a124202ec4b500bb006c2c1405b81220cea01bcc47006f00dc02dc30f0949004e00985ec80a701c402940598ab2014a02bd02102b901561318055889e015638481cc80a7051c16340519d9600e2026c9090729012e39085ec80933b1c024c475009319c4024c693044d00ee1f482e280730bb401d4019803200e2023c0d11d6101160b08eb0807f085c10d403d84060a0a01dc255057500e626182ba806b094c1684033897e0b42017c3350be900b62378c3a8057106c61d4029903a122a013c1a5034d009622386ca803b051c00e4023a012008e0c08ffa80430884010c4590b3d007e29f8246802f14a414140118782004600b82a28007314c001c58f0007000c008c58718a5000e00880038006007e029801f9872007e0a3801f803a007e629801f9882007e628801f9046007e67b801f84be007e0a3801f800e007e661801f8b1a007e625801f8e42007e52e801f899e007e228801f86c2007e2f6801f8eb2007e61e801f888e007e48e801f980a007e61f801f8632007e19a801f8a16007e00f802187f200860d280218b060086139802180f200860c3863a803f111c00fcc3d003f163400fcc4b003f297400fc721003f1ad400fc0c1003f127c0104011800600460298011987200460a38011803a0046008801f803e008e2c38c52803f310400fcc3d003f249400fccf7003f051c00fc007003f314400fc2f1003f018c00fcbb5003f09f400fcc47003f1ac400fc24f003f17b400fc041003f11ec00fc0f9003f30ec00fc583003f16fc00fc7e1003f1f7c00fc837003f20ec00fcc3f003f314c00fcc47003f010400fc27d003f051c00fc57b003f190c00fc3fd003f2acc00fcabb003f2b0400fc07b003f00bc00fc33906d90046008801f8b0e314a008c011003f312c00fc58d18a500466298011987200466208011828e004600e8011903a004612f8011904600460198011988e00462478011808200460f38011804600462fe801183220046227801182fa004624c8011986200460158011868600467fd8011804a00467968011a1ea00466288011813e004637080118a2a00466fb801180a600467528011a1be004667b80119f4a004676b8011858e00460038011998600462bd80118022007e13e801f85f2007e1d2801f82b6007e0aa801f82a6007e154801f82ce007e14a801f853e007e01c801f9e8e007e314801f85ea007e28c801f8ac2007e87f801f80b6007e038801f803e009e71580278d12009e54487028023008c008cc41002330e4008c14700230074008c823002315ec008ccc300232074008c25f002300cc008cc470023123c008c0410023079c008c5fd00230644008c44f002319c4008c1b7002305f4008c1a500231264008cc3100230d0c008cffb00230094008c05300231ab4008d0f500233144008c09f0023000c008cea50023437c008ccf700233e94008c2c70023001c008c2f1002300a4008c27300230234008c54f00231464008c56b002343fc008c071002300f4008c011004f188c013c027005b04d4016ca87005b07bc016c331005b0cd4016c973005b25ec3554027891e009e020802783ce009e0a38027800e009e013802d9892)) (q (ReplayFast.packedGroup 6 0x184000c51900030014000c065000312d4000c2f1000330f4000d0f50003000c000cc350003001c000c03700030094000cc4b0003020c000c06700030164000c01f00030984000c02d00030294000c69d000330c4000ca870003188c000d0ff000301b4000c435000312dc000c6c1000300ec000cf6f000301c4000c0010017111c03740019ff200067968001903a00067528001800a000661d800180c200060328001896a00061788001987a000628a8001808a000600180019c5200062f9800181f6000674a80019d5a000676680018072000679e8001801e00067a380018a26000615580018a4a000600580019f4a000600b80018abe00060418001804a00066258001806e00066148001988e000600680018a2e0006003800180ce00060ed80019892000625e80018dc2000661a8001866e000635680019046000612f8001809600066fb8001814e000611380018092000601a80019e72000628680018a460006211800180460006000803d807a01461d38051868a01460e58051976601462e480518ba2014623f8051962207ca01ec007007b019c01ec083007b30d401ecc31007b188c01ec435007b009401ed09b007b207401ecea5007b205c01ec821007b208c01ec6b7007b166401ec077007b129c01ec43d007b3fb401ec763007b401402b403b985200ee477803b923a1a3200fc823003f207400fc25f003f30ec00fc5fd003f3fe400fcc47003f018400fc517003f3a9400fc005003f019400fc4b5003f0bc400fcc3d003f145400fc045003f3d1c00fd0f5003f020c00fc007003f009400fcc4b003f019c00fc003003f076c00fd029003f312400fce29003f30d400fcf2d003f003c00fc037003f30a400fd0df003f205c00fc821003f30fc00fcf6d003f1b9c00fc6c9003f247400fc51d003f3b2c00fc051003f17cc00fcf3d003f03ec00fc513003f3a5400fc525003f3ab400fc00b003f3b1c00fc035003f3ce400fc50d003f148c00fc03d003f157c00fc05b003f015400fc367003f158c00fd0ff003f014c00fc01f0077173c01dc06b0869007e7fc801f988e007e041801f800e007e012801f9896007e033801f8006007e0ed801fa052007e61a801f8d5a007e84d801f902e007e410801f8d72007e361801f894e007e7f8801fa012007e80f801f803e00ee01d8063a142018e2a980638606018e80d8063a00a018e7f680638846018e2c78fa480b730fc02dc00d00b7000c02dcc3500b70cdc02dcc3b00b7312c02dc0a500b71a7402dcc3100b72a1c02dc06b00b71a0c02dc43500b704dc02dcbb300b72a6402dc11700b71ae402dc6c300b70fb402dc1ef00b7172402dc5af00b701e402dc99d00b501860418061800e01860128061989601860338061800601860ed80619892018601b80619852018661a806198a6018625e806180c2018e61f8063923a018e031807382ca01ce543807380d601ce21a807387aa01ce346807385f60de2035c00300d730d4035cc3b00d7188c035c7d100d71b8c035cc3100d717bc035c18f00d70294035c221046d018e0418063804a018e625806380ce018e0018063806e018e6148063800a018e2c080638b72018e0408063850a30c2030c08300c3001c030c02500c3312c030c06700c3000c030c1db00c33124030cc3500c330ec030c03700c330a4030c4bd00c30a14030cc3100c3188c030c59d00c30594030c37900c3163c030c54f00c31544030c76d00c330f4030c1e300c3112c030c26100c302a4030c09700c30644030c4ff00c3124c3a84007804a001e6258007806e001e61480078106001e03380078146001e030800798a6001e0038063896a018e43d80638b1e018e2bd806398aa018e3b68063987a018e0f180638146018e030806398a6018e003806390f6018e03380638106018e01280639896018e01b80639852018e2c780638af6018e62a80638eda018e61e80639986018e0018063986a018e0a58063896a018e0028063987e018e48e806380c601ae0b2806b8dbe01ca003cc53000f001c035c57b18a9001e030800784be001e40e8007804a001e6258007806e001e6148007800a001e3ac80078946001e618800798a6001e04180078b0e001e1ba8007800e01ae5d9806b817a30d2031c5b900c71604031c00300c7028c031cc4b00c71914031c08100c7032c031c6f500c70324031cc3100c71f44031c18f00c717bc031c261046d018662980619876018603080638af63152030c02500c3312c030c03700c330a4030c00500c3020c030c81d00c3208c030c25f00c30184031c33500c7018c035c00700d7330c035cc3500d7142c035c73d00d71994035c66b00d71944035c1e500d730c4035c06b00fb191403ec19500fb059403ec53108b5018e01280639896018e01b80639852018e00280638106018e31780639766018e031807d800e30d2031c337076501860418061804a01866258061806e01866148061800a01861fd80618ca201860038c34806f314401bc58718a500962c68c52800b0014012cc51004b161c6294005800a009662580258b1a314a002c067000b020c002c061000b023c002c025000b00dc002cc49000b018c002cc3d000b123c002c041000b09f4002c07f000b295c002ca45000b0d3c002c003000b30ec002c27d000b30d4002c1db000b01f4002c0a3000b) (ReplayFast.packedGroup 5 0x3e005800f88b6003e543800f866e003e2c7800f8b0e003e3b6800f8c0e003e61e800f811a003e2b6800f8922003e043800f81c2003e285800f8396003e5d9862e80170e9c005c0e1001713f4005c4a300bd0026000800998a600260418009800e0026012800998960026033800983b600266248009897a002661a8009903a002601b800998520026002800984be002603480098c4600263ef80099862002602e8009801600265d1800997420026007800982ca00260098009892200260108009988e00260088009874e002642280099076002661e80098ada00262c380098012057a008c8230023020c008c00700230094008cc4b0023019c008c1db00230004008cc5300233124008c4bd002301a4008cc350023188c008cc3100232074008c005002300dc008c7df0023002c008cba30023003c008c16500230084008cff90023311c008cba1002330a4008c33700230174008c01300231244008c01f00230654008c5f100231f44008cebf00233b5c008c01900233a94008ce2900231b8c008ce11002317cc008c0fb0023011c008cecb002300cc008cf3f00230f24008cf2b00233ce4008c51b00230aac008c619002340a4008c6ad0023426c008d0df0023205c008c8210023097c008c373002315ec008c01500230164008c5570023163c008c5870023013c008c6690023004400bcfa5002f1db400bc43f002f24ac00bc3bb002f00fc00bc3d1002f30f400bcf47002f3dbc00bc4a7002f3ab400bc515002f15b400bc525002f157400bc227002f0d9c00bc017063500860d98c48803f207400fc031003f009400fcc4b003f000400fc037003f30a400fc005003f097c00fc5fd003f00a400fc1e5003f311c00fc47f003f181c00fc089003f08b400fc1cb003f30f400fc845003f1dd42b64013831e004e052801380260a4a007c05d001f312c007cc29001f16e4007c5cf001f2a64007c645001f088c007c0cd001f0384007cc3f001f1244007c3e3001f063c007c293001f1134010400b800e002e012800b9896002e01b800b9852002e002800b903a002e12f800b80ce002e2c1800b8eb2128a000cc53000330ec000c06100030194000c4b50003020c000c00700030094000cc4b0003019c000c0030003076c000cc4900030014000c037000330a4000cc3500030cdc000c81d0003208c000c25f000312f4000c51700030004005c1a50017063c005cc310017188c005c59d001710d4005c16500172a1c005c00b001f03740a6400b9892002e21e800b83be002e2cb800b988e002e188800b8086002e247800b87461aaa000c57b00032074000c25f000330ec000c5fd0003))) (q (q (ReplayFast.packedGroup 4 0x1674007ca87001f10d4007c005001f00dc007cc29001f0cdc007cc53001f1244007c0e1001f07bc007c1cb001f161c007cbb3001f172c007c4cb001f0004007cc53001f208c007c25f001f2074007c025001f312c007c083001f00dc007cc29001f30d4007c005001f001c007c067001f0024007c435001f002c007cc31001f1d74007c491001f0384007c1ef001f1674007ca87001f0cdc007c1cb001f2ecc007c62f001f163c007c04f001f10fc007cc3f001f0d14007c1db001f2084007c02b001f161c007c5cb001f00bc007c5af001f1db4007cc3d001f0304007c443001f1134007c07b001f3124007c4bd001f0e9c007c75b001f07dc007c165001f311c007c041004d002e041800b80ce002e003800b8012002e2ce800b82ca002e21a800b804a002e625800b8002002e629800b83b6002e624800b897a002e61a800b903a002e01b800b9852002e002800b9046002e12f800b8062002e005800f88b6003e008800f801e004e6238013891e004e2fe80138caa004e0ca85308023020c008c06700230004008cc530023006c009400f8106003e033800f800e003e004800f8b3a003e0b2800f804a003e625800f83b6003e000800f98a6003e624800f897a003e12f800f903a003e411800f800a003e01b800f9852003e61a800f886a) (ReplayFast.packedGroup 3 0x24002c59d000b0594002c00b000b30c4002c75d000b0174002c00f000b0de4002c58f000b013c002c545000b0014006cc47001b0104006c48f001b0524006c3590ca90016000800598a600160338005800e00160058005986200163ae8005804a001662580058106001600480058b3a001601b8005985200162c78005986a00160278005925600165438005886a0016002800d866e003640b800d904200360068011887a004606e8011815e00461a280118396004662c8011976600462468011812216ba007c001001f002c007cc31001f1d74007c025001f312c007cc35001f020c007c067001f001c007c009001f)) (q (ReplayFast.packedGroup 2 0xe2c78c5280033104000c07500030004001c58f18a500060018001989600060008005809a001661a801c8007163462940018002000e62a80038af6314a000c00300030004002cc53000b019c002c81d000b020c002c025000b312c002c007000b208c002c25f000b30d4002c1db000b3124002c4bd000b) (ReplayFast.packedGroup 0 0x61c80018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000010000000000000200020000000000001100120002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000010000000000000200020000000000001100120002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000010000000000000200020000000000001100120002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 41, 44, 56, 60, 113, 129, 184, 252] 0x1000000000000000010000000000000200020000000000001100120002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ false
    have hv : Q7.OrbitH7.ext p d 64 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
