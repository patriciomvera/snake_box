import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x150870)) (leaf 0x1722d44c839)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x340580a012223846010) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c434831) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a631461883)) (.fork (leaf 0xf21a433865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43d83d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x85)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15787e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda1a432825) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce38c51863)) (.fork (leaf 0x1722844c889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d439835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15e2b45588b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744888d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c456891) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1538f6)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xd619431823) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x116a2b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61cc29833) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21e434865) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13224444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4578ad) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1a433827) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea39452865)) (.fork (leaf 0x17627c4d893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e434859) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc3582f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xda19416825)) (.fork (leaf 0x16a2cc52895) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x176ee65ca)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1021842e821) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13a2644a893) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61dc39863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433829) (leaf 0xb6565234))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ae34c63897)) (.fork (leaf 0x20220430841) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x5d03a)) (.fork (leaf 0x1de2bc4782f) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2b9)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca19422825) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13e2744d81b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17a2b45582d) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43582d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4e821) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c6589b)) (.fork (leaf 0x11518d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1558fa)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c31843) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d439865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1722a452889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac2582b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x13623c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c457891) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x110a1f)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da374668c5)) (.fork (leaf 0x1de1bc3582f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16629451883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16224447889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x102159) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x173ee02a0)) (leaf 0x17e2f45d83b)) (.fork (leaf 0x10815f) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a625449883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61d439863) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63cc69873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de39c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x4f01e)) (.fork (leaf 0x15e29c4782f) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x18ff1862e)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da39471865)) (.fork (leaf 0x13e2744d893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762b45582b) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d234464889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4e899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x13a2540e815)) (.fork (leaf 0x1762d459893) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1548f8)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xe61ac33863) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023846c8a1)) (.fork (leaf 0x10e195) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15229c52889) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf61bc3686b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19226444809) (leaf 0x12c828))) (.fork (.fork (leaf 0xe214427849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578a9) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x101147) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622bc5588f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da344668c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x121812))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x114a27)) (.fork (leaf 0x1822844e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xde19c17827)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1528f4)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xce19431843) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61ec39853) (leaf 0x124898))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1161a5) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a432849) (leaf 0xb8569236))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x73066)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x63e)) (leaf 0x17a2d45689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b62744d88b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635469893)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x102145) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2c45682d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f891) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19e27c4888f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1141b3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(finish h)⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15687c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1c61cc35863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e639471863)) (.fork (leaf 0x1422644b889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c48851)) (.fork (leaf 0xea1cc32855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac2582b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045e8a1)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3a473867)) (.fork (leaf 0x1ba2744d895) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c43786d) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c629c51883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a224446889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45a839) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x172ede2a0)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x10115f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13625449883) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be344678c7)) (.fork (leaf 0xee1d439863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x19631c61883)) (.fork (leaf 0xd219c32829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ce38c53867)) (.fork (leaf 0x17a2844e81d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c698c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x87)) (.fork (leaf 0x1de2fc578a7) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x18bf102ae)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219422825) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1131e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d42a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d232462889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23b4728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be3746d89b)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e22c456831) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e6f52a6)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619431843) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023846f8d1)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f88f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19224444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c4578ad) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1822fc5789f)) (.fork (leaf 0xee1a433827) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e42c839) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844e899) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e27c4780f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xea1941a825)) (.fork (leaf 0x16a2cc4a835) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1776e75cc)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd619c32863) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433849) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x14622c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6b056)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2bd)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239462865)) (.fork (leaf 0x1b62744d893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635469853)) (.fork (leaf 0xfe1dc39837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622b45282d) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844f899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19e2444788b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1857032aa)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac31843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c234467891)) (.fork (leaf 0xf21d439835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf61bc3584b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x1e22c457831) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045f8b1)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422744d895) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba35462855)) (.fork (leaf 0x1f61ec3986b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc4782f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3746688d)) (.fork (leaf 0xde19c2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63d479873)) (.fork (leaf 0x15629c51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c23746689d)) (.fork (leaf 0x14224446889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1518f2)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1021842f851) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a625c49883) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c4784f)) (.fork (leaf 0xf61dc39853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2a452825) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c634c61883)) (.fork (leaf 0x1d21c434867) (leaf 0xb5563234))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2744681d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x5702e)) (.fork (leaf 0x17e2bc4782f) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x2b5)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1b432845) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ca38c52865)) (.fork (leaf 0x17627c4e89b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d432855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762bc5588b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f89d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19a2b44680d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x181efc2a8)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2644b893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf61b43584b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a899)) (.fork (leaf 0x11e23445883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc54831) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4d81b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1622bc5388f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227448821) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x12223c46889) (leaf 0x130830))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2d452895) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17aeee2a4)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe61ac32863) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61cc31853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a432849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x79072)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3b472865)) (.fork (leaf 0x1762744d81b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b633c6584b)) (.fork (leaf 0xe21bc35867) (leaf 0x120890))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c48821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15e27c4788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x1722d4598a5) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca19431825) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644a889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233464851)) (.fork (leaf 0x1ea1d439865) (leaf 0x12689c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b232463889)) (.fork (leaf 0xd618c2582b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a472869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c456891) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17a2844e895) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x102a03) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c436869) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a228448889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1722d454839) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1508f0)) (leaf 0x1f22e45a839)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c237c6d89f)) (.fork (leaf 0x12e25449883) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c631461883)) (.fork (leaf 0xd219c32849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ce38c63867)) (.fork (leaf 0x1422744681d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f43685d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1b434865) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x1b22844c889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233448851)) (.fork (leaf 0xf21d432855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2b45582b) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b448831) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17def42a6)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1c61ac32863) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023846f8dd)) (.fork (leaf 0x1aa2744a815) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21a432849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e2844f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15224444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc56891) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ca31452865)) (.fork (leaf 0x1b627c4d893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e434839) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba334658c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844e899) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1776e72a2)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1021842c821) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be36c4f85f)) (.fork (leaf 0x16a2644a893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61dc39853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2b452825) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee35c69897)) (.fork (leaf 0x12622c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6a054)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2bb)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3a472865)) (.fork (leaf 0x1762744d893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc33837) (leaf 0x12789e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15a2ac4682d) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b435865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da3345686d)) (.fork (leaf 0x1822844f899) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15e2444788b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x184f022aa)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619c31823) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d439855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac3184b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c54869)) (.fork (leaf 0x13e25c4781f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b859)) (.fork (leaf 0x19623c45883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x1622bc48831) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b235462855)) (.fork (leaf 0xf61cc3583b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e2c45782f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c629451883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x151872)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1021842f859) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c6b85f)) (.fork (leaf 0x13625c49883) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61d439853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c632c61883)) (.fork (leaf 0xe21a433829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ee39c53867)) (.fork (leaf 0x17a2744a81d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc3785f) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5602c)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x2b3)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xda19422825) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea39471865)) (.fork (leaf 0x13e2744d88b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae35469893)) (.fork (leaf 0xea1942a835) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d236464889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e891) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xea1541a815)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1816fb2a8)) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c31843) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x115195) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde1b43582b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1be2844f81f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1922a444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce19c31827) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4d81b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a23346288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e891) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10d18f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2d44a835) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a6ed2a4)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xce19431823) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744c895) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61ec39833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21c434865) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x18624c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7506a)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43282d) (leaf 0x120810))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1422741081d)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1568fc)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca1d432863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1cc32835) (leaf 0x12681c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a232463889)) (.fork (leaf 0xf61ac3184b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b454831) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x202304588a1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2744d81d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c437831) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c62cc51883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3746689d)) (.fork (leaf 0x16228448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1736df2a0)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x10615f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16625449883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de344678c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x123816))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c631c61883)) (.fork (leaf 0x1d21a433865) (leaf 0x11a804))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021fc3d85f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x4e01c)) (.fork (leaf 0x17e2bc5382f) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x18c7112ae)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d239471865)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762b45588b) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b234464889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xba1540e815)) (.fork (leaf 0x1762d4598a3) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x154878)) (leaf 0x1762cc5589b)) (.fork (leaf 0xe619431823) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023846e8d9)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12589a))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1101a7) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1b435863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14227c4781f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15226444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc56831) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce1a433847) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e635c69853)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x128820))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744c821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2e45a895) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x152874)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c32863) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2744a893) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61cc29833) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ee37c6b897)) (.fork (leaf 0x18622c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2bf)) (leaf 0x1822f45689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1d239452865)) (.fork (leaf 0x1762744d88b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17a2c45682d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b63346588b)) (.fork (leaf 0x1da1b435865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4c821) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x15e27c4888f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x10f1b3) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x185703604)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e6394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e234467891)) (.fork (leaf 0xfa1d439855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae33c63847)) (.fork (leaf 0xf61bc3582b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23a472869)) (.fork (leaf 0x17e27c4781f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0x13a2444688b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x15222414809)) (.fork (leaf 0x1822c4568a9) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045f8a1)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17a2744d895) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1de2c45782f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108a0f) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16629c51883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba3546689d)) (.fork (leaf 0x16224446889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822e45a899) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 60 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x176ee62a2)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1021842e859) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be36c6789f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a433849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c698c7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x5b036)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2b7)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1b432825) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ea1d432835) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19e334658c3)) (.fork (leaf 0xe21b435865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f636c698cb)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62d459893) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15587a)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1c61ac33863) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2644b893) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c66891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a452889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf61b43582b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a473869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0x13623445883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x14620c11803)) (.fork (leaf 0x1822c457831) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f636c5d87b)) (.fork (leaf 0x17e2c45788f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1ac2782f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14e29451883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x14224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ea2d452835) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x153876)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xd619431843) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21a432829) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4d897) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x10ea1b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2102202402803004)) (.fork (leaf 0x1622bc568a9) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62744d81b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b839) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da344668cb)) (.fork (leaf 0xe21bc3584f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e27c4788b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2d459895) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x188f0a2ac)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xda1a432845) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e639c71863)) (.fork (leaf 0x1b22644a889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c234466891)) (.fork (leaf 0xea1cc2a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762bc568ab) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d232463889)) (.fork (leaf 0xf61ac2582b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239464869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c456831) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x18e31461883)) (.fork (leaf 0xe21a433865) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c71867)) (.fork (leaf 0x1ba2844e895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x10c17b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c436831) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a22c448889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f22e45a899) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd164ff8a0717510d0e2ac8b8e867f26a419f434197322d144558aab15210ca6194897d067f26b4106433d8d362e1a19dcb8f0aae029c1524337971a1e746258796866b04b4097820a86672d2c5ca4331884628e45cb4329972625e40eb897c863b1c845c7855717310c6e1da83b303f90b4e4a282d286330ff44a289d8862f412482c429385263a8218ac2931d3d0c4e1498e9c86230a4c74d430f85263a62130c2611b690c0e1308db285ff09846d842fd84c236ba17dc2611b5906460c88da685f306446d242f78322368a17ac1911b410bce0c88d9e84db09b46c442f184da361a177c26d1b090bb61368d8285d709b46c042e9801635e2147c28f1a410b9e1478d1e85cb0a3c68e42e3851e346a137c26f19fd0a1e1438cee85c30a1c676428985123382135c28919bd098e668826304d6330a16fc263197d0b765c0862485b72e142f440ad970602b2055cb8301550b664ea8c6913b10b5e5cc8b4b116a2a3a16ac95d05a728144e942d1971a1e74618879a859f2da442142c18e3e1e6a15fc79f0e121d8a15ec6d90db62ea2157cb9711362a8453542ab91362a84466429b842218644a9860e8533048c5c442939d2a000474b428b84262e320c9cb83031e064a13accf719f2028631180a1172509c631a8b9484db35f41158d7e8323366c6ce818f831e1c8c5c781911731063e5c6818f171d09a66c58be31b1909866d482511b55097e6b48d671a762f6c69e400b9a4e002c146828f1ac6097c6888d211a66002c147826f1ac6097c6b28d491a9634ec69e8d2f1a3e0a4c687425f9aa635446838bcf1a11002e14c829b051e348c1468d15051634141438cf504ea0984134826d04e2097c005905720aa3212005c00b1925097e12f8ca084e309c4655426d84da32e2134c269199109861308cd884eb09d4673429b9a6e349a14cc28f051a09bc6a68d4f1a7634f46938d331a42344c149ccff19ee2f2467c426384c632b41078cae84c7098c658428f9a2e091c68c428d84de0a2c681426f851a0a3c137826b04c6334c66a8ccd1982330c65e8cb1026e32ba147c28919c50a361438cf085170a2c144827519c90a2e1438cf28513336c0018cdc850f33a41088cea84eb09841378cd684c309a41308cc684d309b41348cb684db09c41368ca884e309c413a905520a6320a13ac00b192109c612f8c9e84df09841358cc484c309a41308cb484d309b41348ca684db09b4137905320a23202137c00b191d09b612f8c9c84d709841318cb284c309a41308ca484d309a41359051209e31fa135c00b191909a612f8c9a84c70984651826304d241348258c7a84d3002c644426384be325a130c26104c6413c8268c7c84c7002c64542619932097e5c18c9480172dfc643400980123094005425b8012308c00542578012308400542558012307c0054253801230540054007801230240054005800a2ee40034251800a2edc0034247800a2ed40034003800a2ecc003400180022ec4001422b80022ebc001421180022eb4001420f80022eac001420d970a2e045d2420b97062dfc5d1420797022e145d041fd96fe2e0c5cf41fb96f2002a0f9cb59001507965aa800a83c32bac00541df9196001a0eec8c9000d076e463800683b3231400341d79186001a0eac8c1000d074e45e800683a322ec00341cb9172001a0e4c88d000507064448002837f220c00141bd9102000a0dcc87b001506de43b800a836721d400541b18e6e001a0d6c733000d06ae397800683531cb400341a78e56001a0d2c729000d068e37d800283431bdc001419f8de6000a0cec6f10005066e37780028333191400341958c86001a0c4c641000d05f631f800682f718f400341798c76001a0bbc639000d058e31b800682c31834001415b8c12000a0acc6070005055e301800282ab17f400341538bf2001a0a5c5f7000d05262fa8006828717cc00341418be2001a09fc5ed000d04ee2d98002826f16b4001411d800e16ac0024113800e16a40024111800e169c002410f800e168c002410d800e1684002410b8006167400041098006166400041078006165c00041058006165400041038006164c00041018012164400540ef8b1a0022076c58b001103ae2c3800881d3159400440df8abe002206ec4ff0011036e27d800881b3104c00440d78822002206ac37b0009034e1bb800481a30dd400240cf86e60012063c371000903161b6800481870d2400040c18686000205fc33d000102f619d800081770cdc00440b9866a002205bc1ab000902d60d48004815f069c0024095834a0012046c1a3000902260d08004810f067c0024085833a0012041c19b000902060cc800480ff054c000407d818e001203dc0c3000901de060800480eb02fc0024073817a0012038c0bb000901be05c800480db02dc002406b816a0012034c07b0001019e03b800480cb01d4002405380e60012026c0710009012e0378004809301b400240398072000201bc037000100d601a8000806700cc000403180620002017c02f000100b60168000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x13c40df820702b6276a200cb8902462f345c743ff942a2e521eecc130a550e6620e8524837f2e6445781bf03910cb65c5885109260e6444c861d0c2e0cb21abcb8b072d0cbe0d6844303910b6e0d48a9882370b6c0148019004e013408d8a1517290cb6103820d0e8a06aa16dcb9b007a2e1c1078029004e00ac029804d007e006408d8b8b06ad02c65c385010d9e1b345cc849f01610b3e249849508da10f40d6820c82372e240918bcd171d03be5c88b69107902ae5b488d113ad006601f8b8b007a2e1c10780ab05b6142400c8271023603bc196832f04e2046c28483dd17160b3c5c8432f973a2e6c2ba8b910e7e0f0a196c67d08fe13e20eec1cb03ba0722080c481205903ae240902a8163118427d40ad89722e4a00cc0ab0a1203bc029802b004e006c08d8271001a02b40588019065e101c5cd8b8d01d6142408d8b9107fe100420284ef020221bc10c829d0659143e54f8a9d1751142e4378b908a13286c5ca4507968e2d045d444bb882e02ca077c0ef015612ea0e4ca951731067e0e4819e897709c408d8453172107760ec81dd11ed0b3e428873f10ce12ec167896908c914065c388510d29072e0e581d111ed0f7633f83dd08ff30b4361435586aa11fa27fcb99171621444378443035a11bc24a84fd152a244448588fa89fb2e7421c8523180214b227dcb99170e214424f869502f61b34367820d175222a45a08aab153113e633e86c089ef124c106889b172e1054260449f96ca2d1c4368b7c88c3127c5cc8ba908c22ab454b449f973210f45478aad168e2ea223fc8a3172d06ae5c5875f03561d720d6c1ad171510f621e8b9888db2e6445481d9087b2a4463c8a9481df03bc5cd43ef82fa0fba1eec67f0d8103be016802b007e2e2c0138053007a2e1c055811b001a006c13880ad0162006420383dd173a10344f78041087a03ba1f7c3ef041903be5ca8a1b023609c45c8886f0d7611b407783fe88db245448688fa888711b45c5443d8056009c02980ab0236003400d8271015a02c400c8407172a286c1b6840501da0ffa1eec20f172a286c1abc27105ae2e545c68b9110a221bc221845904321d14273841317320b765a5849e8327064c5c341ad836206b43ad42db807e2e2c020803d0879064e4f7843f1721045e2098998815700fc01e8041005600b41ee8193015613dc5cd40ab83260f745c48117015211fc01f803d00a60104015802d004e000c5c6821d06da2fa4055829717362e3410e836d17d22e640c78b9d172a2e1c107840509e2285c45a83cd05b617ac2cf862905ba15d44f788d113ad0b765cc8b9d172a2e2c5c3820f001e10344f78b910926214446888fb13b61a54494815b037a25b44b0817b041a081c5c9835705ba1d1437f819689ef2e745ca8b8709ee15d44f78a0b11a2275a27bcb8713de2e44271cb8b173a10345c388510e7e10243af81ab170e214426644dd8a7e093429443ef87de076c47b44cd91a21a5447d817b06b112f65ca861102b6083445389a0832f1f1c37e4193807e2e2c01e8041087902ce5ce8557079102ae00e801b001e00340558193016613dc0cb43dd80a600fc015803d004e01045c480a9022e00b410784bd17362e5450b8b8705ae0f744f78b9116da10ea1eecb8713de0f745c844bd807a010401f8b8b07962e420e9cb9516960dc40e9817d041912ee5b489d889730f5c60583d887bb2e2c5ca8a1708060e342498b870006214439f84090ebe06ac1f783dd114e08340bd869487df05f41f74411841a0d64467889111f910165c684ef06d9100e5ca8b99080a22d45a58403082112de3af84b58f421e945d444b19fa2121c7e944ada02e153480c44ab924a30c449142d7972a2e3410e836d09e2063c27382d7078e2e6463c8965093f22d44cc44959212243c47d449391f2319447b448d93722ea2240d02704ae40a21cbc397170d11fe01e8b87014200fc5c58041087911be35d8b8888db06940d3875a88a72e242f1845288cb1f4c3e8820688c32d0453d840b17522b1c3dc8aee8827259420944599076315c42044539712219c35d44478d262e1a221c29d171d10fe5c388510d2510f61e58b90882310445ca443b91a20f12212c2070e8a066c3ae4397972221441cb441392c6081a208c721169622d410389631331087610e8b8c881f283c4eb440d95962b4c5cb841d0985102e495892d175110265c5875d189a1d6a202cb9517322b7c45a8b4b078e100e4b28998833f067c10343fd915a246a1f8c4591816116a1c6cad3071a306426143c9973a09341e443ef83ae08321eecb95134231c44cd41df83be08321e7c18d09ce087a1e6c91d18ca246a1e5cb8710a20e5a1c6cacb15a60e345cb432986522e4a1e4c53b0a550f1e5cc836505ad0f164ae8a0513b90f0e433883a877f25a4103417582ea1c4c5cb40a981522e3a1cec52717390e66467889311f10e5e5c389ef0d250e3620a84c686fb08341ac88a712450dee5cb845508ba0254241820a86f32e340c684e705150dde5c585c50f461d920e9c99903a6267a1bac18d08e10dce5c687210f250dc64d08c63133d0dae1b5887c86df2b7c570836d842e2e321b5c7f706d31fd41ac4367923e31844914365947628f41034359925e24a410643578392081c5208a3d14622e745cb85390a490d2e34b8b86869310a41a3c5570a45) (ReplayFast.packedGroup 6 0x12045cc8b9108c22db40b185010d92083420888a908ca20f428586a506de0f320b1cb8717222e644fa89fb02c6119441e88390a16218c4368745043a0dbc103818f037e08343648611067906fe5cc88a9087a064e5538aab1751058e5cc810b08222e1c3648509067a058c08b40ed971e00fc5c58029004e013401e8b87003203b45c68b8902520c9c5c888510e7e1162076c46f171d02c601f8b8b007a0104015802d01622e74138819301da0d5c5c840ed805a00ac0588b9d171a13045cc8b8d005200b4015803d008200fc013804d054203b409380b100a6000c10781bf15c20dbc10c8be7171d06fe5c78b8b173a09c45c384390326070422189ef092606b40df81ab02220ffc1968b93076e2e443a2820702ae10920efc99d172907065c389ef038103be1ac88fa816303bc05841dd9be638220ecce3d057638fa077c03d008200b45c389ef005600fc5c583c7088e03bc0ef8357172103be0148027009a0a8407681270006083c07741cb97321b24271820d06b222a447f81d9153103be1cb81dc816300a4013804d054203b4093803f008200f4001802b005a083c0e58b8b03be2e645c389ef0a0e02c435183ee81632e1c4f78b8d0a0e1b245638ad103be2e6c56984c306622e642628ae109da1b3436784e301622e644548a9915562ea450e849f172102c610683c7141e2e445c389ef088e2e6c56984c509da077c5cc8ae109860cc405881a9153222bc23280ee8a0f2e1c1e3869489c71b3436785068397014c01f802b009a00a4013803d00820a84107802d01da072c5c78127170e2e2c1e38481035a06ac22189ef088e124c0df84e302ae081c3a28b9089c712041f78b98865b0cb45c843ef972a257450a82dc839700a4013804d054203b4093803d007e2e2c0298041000600ac0e58b8e83a730bc36241cb970e27bc1e38481088e2e641f78b95169625740e98c3902c6072c4d141d3972a28540e942cf972a2d2c4b188b1134630e44ce4127824e2e22076c03f007a0104015802d059e138c0768b8e8a232e4439f884089c72e1c4f78b910a22138c5cd451187962e2a0e5c1cb041913fe5cd842909ca0e3227ec981172505660ac819d040d13ee20e83c889f322d456f83cc898313e45cd41bf973206fc44a8ae1098113e621484f789ce0e320e0cb8711a223ec34a86c906b106f60de81c111f113061d18b96815727bc05542cf859e2e3a250c4a1174d100e2018b86897b2e3410e8be906d911fe5498c61152d104e38286fc87470e8c5cd44038d421a521d1c4c1182e13121c6c4c117350c8e800825520050b3e014802b007a2e1c01f8b8b078e03b4150804d008200b4013820f059e000c2018b9117162e1c19181df07190c8e5c5873f0356178c284886706460e345cd8b9507462b9c4f784f688072e2c5c48129064e2e4439f8458859f0b3c5c843c790a22e421d1c5e30a12219c191820d114e0d644688926871b14240ee432382c605ec36341dd972a100c31981dc859f00fc5c5803d00820f2a0efc38d173507765ca8b9908062b7c45a8b4b06ca0f1c54c87210e3e104c4d1819f82f2077a076c2a1007e00f40268053008200ac01680270052083c25e8b8d08de2e2c5c38003033e2e445c38b8b171a11bc23f84811732142400180ed17ce0c8c10c845915c20e8c3a281dd02c6055c1b28207119e22bc48d89250d420d6428088ed065d07765c584590a122e643a2811681db2e1c5c58b8d08de11fc2408b990a1208741b6836f031e03b41d189ef0a0205ec05882cf079a22d45ca419f973a09c44f7819f031a08642738b9a833f2e745c38b8b171a11fc2848b99033e2f9c10c8b9115c20e8c1968501172605ec1db8b9503ba10920cfcb99173a2e1c5c5847f0a1208741b68b9106de063c1d1832d0a022e4c0bd83b7172a07740cf44bd807a2e1c01f8b8b08fe01045c389ef088d11865c6846117ce08642778b9a88c310145cd442589262e2c0cf844307de083425e88910849077645a8460833f2e645ce8b95116a067c19781ad17362a442ac84fc833f2e545cc849317160fbc1068371097a0774448819f040e1d143ae43b7876e133646889da89733f447e98ab11566083208bcb95116a2d2c08b40b197322b1c5688ad31736130c2708a3f0161125616b8b9a89032e340c6821909ce2e6a23fc851172111be5c4846d863e04a2230c6a10799114e0948b88887321445c8440d841a22644c04401972a28241b842a1971e0a8408c803f1716010401e802b005a100413881190052009c0268019080e00b4015803f1716083c01e8041054210045cd838d170e27bc5c88b9d0152140420680a90d56100a206ca0f08a5101e5c48bcd024510061ab8b90872f28545ca4357970e27bc5c588510e7e06ac26642a1807a010401f8b8b072d09c62068b9a815302a41388b88853b3ca479f411b9f2a094c7cb40eba04603aa08ccb9b02362e7401e8b87023215d44f788d113ae28145ca4119804e00b400c811b007e00f40268053008200ac0148003041e0d5c2008b9117162e742068b8713de2144280817b11a223ec1ac81ab02322084207411997162e74206885103561d1422181ad11a223ec507832d172609c42498407023211bc24a890b171e04645c5885104e22e745c6829505420a7410c84e7065e13fc21c83dc880f2e3410e836d17d2))) (q (q (ReplayFast.packedGroup 6 0x14945ce45958d822e221b8c3711729164e108860e8b231b145c4458f8d762e222c6c6c31711162e4208b908b131afc5c4458790762e42247c83717211226004858e85df12242478ba685cb2e2c3d28ac70ec1011e02385cd17150a2617782e51ae235cc6b48d6704be161c1728d7104be359c6b48d730da2354c6ab8d410512349a2c3cb87026a35446ab8d410512349a172c2e50b0e16241728d270512350c69482e30a8609d4170826b0abe0b7c65d8bbd197916261728d3d1a82349c14445879a76350469382888b073d641938f5a8b032e4441c8c51107900a65c88851005107fe0ff8b8a8aff0dfc1c081fc8afb2e340e38187051515ee4e98c6713b10d1e5cd84c9098e2dbc1a34579971a0604110821c879f37b43d38dee80cf10840fe404b80ce012c1e74125824a2e222bbc20f11a617842da42c1971a1e7c160455f8abe333a08bc117203915d608b901a85cb0b946ae427584ea33ea2a1c5431a150a0613e8be5050115ce7ac89af1eb515c65048b888adf23744ea456b8f66090c10680050415159e73d826f1cf115967268e291c61158e78289311e0d15865c380f717a203d2274c867106d11d64248838868f23744e9432b95c213a45cc42e9831a11e2031c0630bca2e2210dc21b17190a361a38b9c84df2e44137832b10d62e32137c86f171109b61f389af172509a623a8b9882eb083c2da417382e605d45c542619e0a0ec4783419193ae31b44e9400b84d215841308191050e3664136800b1a4e09bc69782e904be3512005c2e904be0a346a48d61001635ea2b0c1c51b8509a66eb8dd50ac237141348dc68ac30a1c6ca82f906060bc60e28dc0850f0bc42b082e51ac20a1c1468d4a8ac335dc1728d5b1aa2354c6ba8d6917ba359a172c2871a8e349c144c2631a550a1e131826f1a61098e17285610ac60a1c144855f04c5158e13a8cfc8ac3150c686455f8abe2e2466585e51999157e66580631999156e74380071d11154e76080051d85153676788dd1da10cc67c583311f1114062808b971fde2b347f645019fda0b5c7f74117822e40642809016822f2e5c08b90190a36405a08bc11717390b9e81c825b20750a3e820800920850a361378d35051e150c1468d1084df0b9c2a6827504dd15362a18d0e84eb33dc13a8b87013e33e20e2cdb7038a36dc5c887491b7107165c58db9038a2e6a2a4cb951d6622dc75a409b8136025c5c989eb170d0a961528b8e8a8b2e34112805506d9150e68380a91a1115066b38d690dda1b9c10642179dfe3c4c78a8f051e0e3be46088ef08427235c4f785bd11f1020e5c682130106085a29ec247041514d630d87f289373f4424d8fd28a53147c3fb840a8a4f25dc5c94245848a2e9a290cb8d02ae069c3cb451f8ff61ffc1ac451d80fa01dc13d451b8a7a14662808b968a2b14a45ce45139712142e43386ba8a131d7c5c545078e922e42280cb310a822e72278cb890d7e0fbc271c6cb0419135e124824b03f912b65968a2d1639127e45a89a2892b1a645c34481979609fa230c2b502d60a02223c545057209f2031c5e700c62e3221ccb9709aa107c22a4425890612141054411886e10d40fe440389a213645d343ff927a250c10643ef97121afc0bb86ba878f25e45c943bf94ce2e5a0cfcb951346067c4cc4397856e082a1c1c09d01ed0d5e37486eb17510cbe5518a9f153a2a8410686e30dca2ea2196cfd1154a3f4a16dc27b178a09fa16bc4d717350b3e0b683f085430e0c26341578f262e3208ccb9b0992303c26140b1940228345d4404196d225ac4e9403f8f7e1f145d4403d92d60efa014cb910e8a1f4441c4019807a02c40208019173a0a845cd401980822e74058803f171600f45c381190032055c5cd4019971201340138029053200640944119809a009c0148b8d023211bc5c742a1970e15d44f78a0f11a2275a0abc5751722214439f886b107503b646a8206808300f45c3803f171603b40208156839725a40e541bd837a072e46a89d482af2e4442882a080832e6c07680b1007e2e2c01e8b8700a60104001802b004e083c5c8885116da2e3c2408b990382055c1678ad1158e2e645c388cf147622bc4f7850109c60b6c0e542cf88ca20e43a289ef040e10fc0ad82d882af2e1c5c58b9110a22e3c2408b9903822db40ab8b99170e2e2c4288a3b115e0cbc20886c9067a05f4167415788ca20f441c850b0e8a081c4f7843f0a02055c35482d6824725ac4ea4117a02e40642568b35172503b60148027009a03b40938b8902462f345c740ed804e00ac029803d007e2e2c1968b9101622db45c780ed0a1201041078b95170e2e4442882a1173612042308b99116a07041e681170a161ac424a4117972a22d41e68b871722214422c883d0e8a119408b88cf080623b449242db85b62a3a196c029004e013401e8b87007e2e2c00c832d171a2e240948b9110a21cfc43584588663282c5ca432d88de2e3a0b1c95d172903b601f803d01da2e1c5c58851172103b60b180ed007e2e2c1504327937a26dc10642a197221cfc433845882c700fc5c5803d170e058c4288b9082c703b40b18053007e00ac0138041171e06b4221848117322e6c0e0843d116a2e520e0cb8d06de13c40dfcbe70431058e01e8b87016200fc5c580530082000c0158027041e058c4288b9082c72e2c5c78509170e) (ReplayFast.packedGroup 6 0x97428a44dd89ba2e7233fc26704ca07f233ec351069919ee43188450bd119e60c385c88cef10cc21881fc8ceb0884112820a8ce70fdc4fc8b928ce328d451b82068cdf28d445685fc8cdb2e4439f88490b3903fe5c380ff178e03e2335cfb11f850c467d28f81062119a67ae8f6e8ccf3ccc7a746399e663d22313cf0b1e4118967708ef48ab73b8477d454d8ab61532311ce431cb118767218e5e8abf157c71646179c2e38b2308ce171c650bee17d8e08838b07146f2460f9b963792306c1c51bbd159e6e58dde8aa715243138f5e8a930c3c3128f4a861f0c3c3118f34861f0bd430e8f2285eb0b842b38f0c85c30b842a98ef685c3152417082f5061e3aaa2a4c5491dc50b8630682e10c2e39c2306c60b0c22396a305c56b0c1e39122b5c55f0c1a38ba2afc55f0c1638622afc2fb0abe382a17dc2f305f637d2179c1c505e637820e2c2eb038a373223acb91036a073c23a8b8a8a031eb411d856a832f1d2c518822b0e421c1c0cb432395d2291218bcb710e4d098e131863884eb098c6ab82750a0235ba175c26305d60c5c6ac41178646045a31ac3230c6918a631486348ccb3f3c7ef46639f9a3f7a330cfcf1fb9197e7e68fdc8cbb3eac7de465b9f563eea32ccf790629195e7ab8f6a8cab3d547b546539eae3da2328cf551ed1193e7948f408c9b3cac79f464b9e023c5a324cf031e2d191e7818f188c8b0bfc77642939cca0a4a321ce670525190671c8e4e8c7f38ec728463d9c22388a005c00b1c0118ee0058dfe8c73355c17542638c72098c69646399a52350a147d031051d0c0e817828e85f340c481a42f1a05e40d2143c2871bd10b7e1438de680170a1c0058dea85130b7c6e742878c720bc418182f905120a1c6cb463985be374a31bc2df1ba10a3e819828e820340940804117a02a045a31ad013022d15d680885748c57403c2ba43239fd60c8a314cfe90645150e7f38542885f3f942a143319fc610ba18acf8706290c4e7c2831282373e0c08d83311f1d046e08d8f9a8c4f3d1c312cf310c473c7c30ecf090acf3bcc2a9c5491dbd0bfe75882fe85fb3abc17e42f79d5a0bda2a6cea905e91526187854d0aa63a9c2a48eb68aa7154c762454d8a9a3b4a149ce7705250bb673a82ec85c739cc171455b9cde0b82187c617061e156c73685671cf9156e2ad8e8a8c2f395c308ce410c1f38ac306ce150c17381c2afcdf105f73774179c1c51b910bae6b68274838b14040e282fb05e6363c6b582ea838b07146dd45019aaa0c5e6948d3e84d732f413542e7997609aa147c317051e0b9c81f428f851e411a18bc3170a020b9c81e4501851e4112191c3231ffe14047fa4323864640222a1c5431ffa14047f945438646401a217c42f1ff614047f8442f8646401218ac31506623e4a18ac11b1f3d0c4e18983311f210c4e08d8f9c86230c441988f8c8623046c7cc42ff85fe0c442a48ebe8623154c76642ff8a9a3b6a17ec2fd05fe152475e42ff8aa63b2a17ec54d1db10bde17b82fd0a923aea17ec5531d910bde2a68ed685eb0bd417b85491d710bde2a98ec685eb153476a429385260bd42b38e8485eb156c74942ed862a0bb42b38e8285db156c74842e386260b8c2b38e8085c7156c74742e186220b842b38e7e85c3156c74642df85be0bfc1448d9305ed0b7e0e28dbe84eb09d417e82f505da364213ac1c51b7909ae171854304ea0b8413582df0abd108e2178b99084628cc5cb46099fee0cac7fc4607942e2e521b5c007108a0daa2acc5570ab2127c5cc41c195be07020aec22b038e061c0ae44ad80022364457888e89032e444338836883708ac20d816702b9022e10880cb014e022a209cb9116d220da203c2b502d6120423043578456104a167cb97090a0b3a1a4c4ad17390cbe54e8a9f06ae0cba15fc2bf17150aae00282aa85370d245ce41298f920a6a032cb8900ca01240944127880e049a1f8c3f1172d116622c8b908193091c06446058f2e2e32301c79d171914ae2958b9c8a47148c5ce452d8a5a2e72238c471173118063cd8b8c8bff1d945c543d387a62e4a2fec001111d17ee12a8aee8bf329a45cb45f795222e622faca99173117ce5498b988be3095c5ad45ef951e2e622c2ca971731096e12d858481f703ec5c345ed8d262e1a2f5c695170d17a641e8b908bcf20e45c845e592fe2e4a2e8c99b1729173e4d18b948b9b063c5c28724869b00041a6425384a628aa22ac455172d1726115815c87a30f445c943d587aa2e4a1ebc3d717250f6e1ed8b9287b30f645c945c184a21cea2ddc211011503d607a8b8681ff03fc5c340f781ee2e1a07cc0f9170d03f607e8b868077083c01d421984322e3222ec45d172d115e22b8b9688b7116c5cb447388e62e6223dc47b173111e623c8b9888ef11dc5cc450384aa140a10ac215171908061008b8a80f3000c03c420384062e2a102c205171513262648b9a8987130c5cd44c7898e2e6a262c4c5173516de11586fc85530aa45c742a7854e2e3a19cc00706710ab61568b8e8997132c5cd45b594d62e5a2d9ca6d172d16c63b08b8a8b5f1d6c5c545ad8ec62e2a2d5c75d171516a65378b968b4f096c5ba45a5933e2e522d1c9991729168658d8b9c801300245be459f96262e722cec83f1721166e5328b968b332c645ce4597962a2e72090c1211711047e08f8b888a4b)) (q (ReplayFast.packedGroup 6 0xf5241ec107020620f45c8483f93e22752050cb990bea312c2f9409f813e028241ec8490d46179a412c825171920ee001820c907322c42fe4837940a13e2154cb8f055a2f341544835971a08645df821a90670594418c30504f120be46a8692905b0c2c13c449f940a127a415c73f0785209e4f889e707a5209602a8823863e0a2a40fc73f0b590f2e5c385c7079520765168b4b163d0806424884f040105fe0bf81bb0b911b2614c806d023d090e2b18f0e82a724040a981db041908ee6f68def0476090c10544e38d92138a40cc8d113de275a046c279011a09f240bc13102662e9a1cccb9d0a720e6240ac07b00e609da340cb9d102a10dc3408410902b2e7429f852b0a5a096418d468186361a021fbc3f711a2276a408c25f05d604d46a8480f8e8e177c350480b8a7e0f4a3adca0f13a51ca65c681830442086237acb9116d21602173c6f505ce1d6a37acb9705ce3f2c33287e30de90a262e58ddb171a2e2c6e3873d0512378c6fb465985ce1bd2304c7290cb10c46304872906210cc6173833082371ca408d46378b9618da2a6c7270a990bde39382f685fb1c9c17e46458e4e191216fc5cb05bd20262e58288838b09ac2e581c4850f172c143430f84d61c9c2e5830f1e910b862e5872704d60b822afc5cb04d6157a2b5c5cb04d615aa2a4c26b0e4e172c2a442f584d6172c39382f51e41183613585cb0c19182e13585cb0c16396217dc5cb04d60bea179c5cb04d60bca175c5cb04d60baa12fc5cb04d6097a31ec00b0c7918a61738628822f0b9c08b463585ce18d22a1c2e70a8510be173842e8cbb182432e465b8c12196a189c72906250c563948f7b062920163048fa6900718247d4435591420d545c94801831617220ffc1ff00a60812274c4e917211ff60c682ac8ff7076472547f981fa2eec07d47f581a2082a3f7cb8b0bfe311c28447ed842a2fd410e47e9973613bc0e6838c8fcf178c56f891a8fcb2e4c04e854b07a11b466b486d11acd1f8e7ec8fdb065a3f047e247e190b216aa3efc26b0b960bcc0ee82fb079e376a3eeca0513bd1f6e46b89e713a903e65c380f9178a03f23e7c18d04351cde2a587368f9b3be476e8ee48f830b9c7e587590cca18d421787bd820218ac07587b88f6b2e6423f88b50a1e2b6c2f74755919e234c1034497954a125c5cc463b90a202745c3400b8b9618ec3aa8dd90e5a1ed4005475585be002a396c73d1b8918265cd8fa108463e8a2e5cd8b02e63632173c609173509ae1358755170e172c17347278e4e1cb45c947299efe3df439489fd170d1ee681b828e8f6b0a2414347b38bba1a823d7c3cf1b8d1eb627284708f3b2e2c02184d50f3705c40ff479987e60fd45d346bb8d762e5a0bac5dd02e904d66b481351acd1e5e02e879483a3076c0e885ce8f2b010c01d479393e2276a3c5c7030b551e1661985ea8d9f1b343678ba889e32e2410685d909e1014600c805100751df645a8a9a85af2b3416b477997162b2c388840885af0b5c5cb477186a21db20eac8fb03aa23e23b6c36106991dae06a83ed0415130e26a84c28ecb02d4105476386b2083444d890087570eac105476197161e7c38482bf185617fa3afc4cf174d1d763cf820c8e27168c38985cf02f208323adcfcb0cca1bd43accfd91fb612c47df8fc48e6f027439b47579f8a3f522a3cded046e37ba13ac3cf1bb6159a131c54704b5097e131825f04e91d56173804704d51d467728ef88e9337b43dd8dee8e873f445608fd2809b03ec02680f68e7b37b41148dee84d32e641348c0d08f11cee5c587090f7616b239ccfb31f891cde0b882788e6b05c422d43c789fa05f41e34733814a0322398c91f18be2482397c05504291cb675183551d491cae1a881fc8e533df43398f7e8e4f3a8c4508ea48e4b173c0bc85a28dff1bfc2db47238bc62e220a6c70f1546166a0a3cd691ace051c0a6820a8e3716dc10347198a0e2e2a38bcf511ec91c5627284ca86c70d8c1a64713972a229c2e781db12491c361ac820d114e24920a5c5ab029616b237ecc450a111bee7db86f99f923f6237bc26d04151bd6314842f020218ac17880eb06051bce70d8e308de31f0c2d7441f883e2e6a377c8e709551bae2f184f88dd305e42ac8b8e8c3f187c4c146e78b7e081a0aacb870b8623ec3618155186612522dcc6150b2516462dc8174881b164461c858882a723e40a9890086532e4c194833f0c3e1032370cb9b09aa046236dcb890d9218c42ca46d98a7e149236acb93113e2cf41e346d38b8e2b2c47c46c58c66164a2a7cb8713ee171c5c3862110b217b228cc54f0a311b0e0aa81530bd51a665cb86870d311b0642485108d7f0cac277891a8d7b081c35781748d771c3c560859a82a3212439f8842829f05440a78ba68d7316f40ba46af8e9a1d2c10346ad837607f2355cb8d15b21e9430246a990c621b428746a587de16240aa868688ff11fc5cc46a38e8e1d1410346a18b7e05d234fc165035e17221abc74506ad1a6e10683591152249234ccb970b5216cc44d870f04191a5e4f189ed0a1d1a565178a31040d1a4e44a85fc8d2306d45c588490a0e162a344c1fd09ae0572343caa115460832342c423082a10a45cb8b2f0b2d02860508b868d0709bc2f441bf971a06fc1b6441f89862fd42654067883e019a1c1cb87060a0e0a340cb9d0a7e) (ReplayFast.packedGroup 6 0x407c5a890209343407c18590208acb3c6c4488f1c867b38dc2b242cd869630a419e42c9859a0b24105499f82ce19e24cece03049e38123fdcb8f1c5238d43fd424f849e2e3a4b3cf6112cd266e4378fc89333236446d82068d5b070c35649978c4615324cace1303b2386c442498f883a14ec39a498d9a4e2e246a9813505e5262e5ca81df18de17424c1c2d70989260610382ef0bf920460b4815c85d7349c175881092ff3874718894e92fb178c50a892692f7157477e4527972627dc310852692f314e420e8399180a14b24bbc96107311cd65cb84d50e6925d63e387c9040d25ce0b7827a85d70bac12f86d11aa525c62de88d713de23fa3a0c8510b0d161646b874083930724631858492df2e443e5858092db0b8c7238e5c92d702bc1054967914a3eca1edc16708a901de1e9807707b5106e0c5841a8237200c08d85cb0e4e09ac2a98f7285c7200c171454d90061532176c80305d9190e40186428527200c14942e190060b8217ac80305e914de4f789de85cf3efc5cc82ff1f920b9c3328fb30cb23ebc1968fd88a6714cc29b807284b714dc12d496597221d2c2404963973610a426346fb97361054326c4d5098d11f60c6847c842f3b9477f82170c8e3c9c3268f3b0ca23d4445e8f650cbe231c37d86588b3f2e745b4895d0b3d25662a582788847108c5cd49578bba1ae21a1c3430aae17da4a9cb8d0e3e1ea430047c39bda1f0c6f74521971a178c433852092733c1449c8f06929f0764723494d91b6178448d4947973217bc63a85f69287279c46889da88c73efc2318fc0927b282449e493f9fa23f4c559848684c33c14783826107551c565cd871517e213fa49ec20711ae276a49dc5ff185616b249bc9e7099924d642388531751247e2ed87a30c090d163d087a506892476002820c922b025422e49138c66163a399c0970e651eb63d68b9890cb2e640c6886490f72da443d44cd940a133215cc2b905662e9a092c0a502490ffe78283ff1e0d24465cc84f506e9200e73583071cd10a1e4018287121e378a143c2871bf5243e6f68def1bb62fec6ec44879fa2121c7e946dd8b3631d41df46d78dae1b7410640b984f202e413d490b849210b44004909813a0c1413c80c797fa09da062c0c5018e0f62483c0d501a60f62482c9e713e2215c06883d286bb0d741a643759732155c1ba459191ae164236ccb9d06361b6238ac4290e291dc60e187708bf32e5c2fc8c5b0b6513ee27d8b9c92072e340da828a80e7089c1118ba680d701cc450806b019123c66e3860f171637dc6fc873d1bb2159a474cf611ec615cc7a2863891c71fbc3d087a5091b26c424648c997161e7c38585ac916f22dc5ca48c3912a1b4a42fc95d1412274a3c5ce3d059238fa354cb390be118fe31f8e291c6905ee2f5817b0bd91a962c3888a83cb0efc0f285b48cbb1e545c5820f0076081c023878a8cb72e2435486a48c13182432e4315862a197217bc3150cb50b8e17182f685bf0b7c6fd4803850e37f232ec8030cb90bfe4018fb885fb0bf439382ff1ddd201617e8eea8abb0bf4774411b82362012189cf7706250c2e2ae8b8e860f0c1c5c5830b10be2e1a3d9c10f1185072e62b81ca8f2f2e1c097883b01f905fe4fb88c882bf057c0bf47418e821eca3b8c0cd0f2d106620c87708d9b218c36685888d831b045c8467b8cf62e42337c9630cdd23863e486190b250ba65cc855705d110ae1bf842a8d8b257c36248798b7e21e2243c4a5090d1fb63f68b8c8c5b1f2431686130b25146e445851b15ea1452307c6370c1d237e5ce84110a49232631088c8919b170c47f48cb88220d32464c89f167a260a3b6c8b5173110ae215876c918f3dd418948c391862e5a462c05f0075230e343870f0bf1230638385b6917f2e6455088ab0be522f6304865a91770cb45cc48b985e60bec0ee873d1bb11f8e3f18b950ae62e4a092cb89024a2f04229406b80d601bc13e48b39ec222964028f71023515be4f3856e914737b401f8dee914301dc03e827c80e701cc03d827c8ebb1e8c3ae47338046008400d83970e6521f6054887c8fc73d641f68f5a8273008c0108d691ace051c09c8b870da22e223dccb971f5a3ecc7e586650c5204043dc80eb0c561f8c217488d80e6223244ec8910af628145ca48999e0a24c478348979e0a304478346698cd20c42449c9d3112325845ca40ed91ae03b2447cfaf1f65223603d827a91172dbc5c848899712283c2c74887973212140c282688ff31fe45c3427f84f201d413f48859c62391a3f0cb8b0b8e1f82441c54b013a0a0a408cb871a7a204237dc8030df522067ec842e90ff011411282088e670cd43994397856a0e5a43ec0c9056e2e3a23cc471019e11e2177c95b12be081a099c13102660bbc19a475f89a61d7a43dc95d141215ea1a4cb4b0691058e30381630af521e63a0857690ef2e1c4f785c70bd50f0e1e18b9089433f447e9849b094121d65c38351107603fa439c23d04822e9a41dc0cb019a07f2243c48709462e641058ab1107521c67b28fd91eea3f24189886f90063eda2d3c84d1592169a0e5c1cb13aa235c232486b831609a2432cb9909ce11c242ecb9909ce11e242dcb9306a621020e8c1d10955048608f8bd10241216605485a290af27c44f383d690ab26344c1484f940a168a421c8d90eb521065c983db178e)))) (q (q (ReplayFast.packedGroup 6 0x2a6e27787e9071a2a660e381fc952f05bc16d4a958f9621242f34a938b3231e42cb4a919096179a176ce4705d92a3e022812f00f1297e2ae8a5e950b0bac5424a8d9142082a195c32b17352a2e5c38d3d1319149e635852695133c4c3274a87913e26fa542c60f144923e644f88f88f37107437043ff9de2158c4f0426184c2091c1ff4723860a1e6a147c72311110406080828e94e7018c35f4a7181520482537c24f0f96148a20dc2650835085e2ae821694db40344e3853b14711bae50a86ea94d722d450a87e68d73178c1f744fd90ce1abc48943c78bc21ae20a9c3c702a613f24d6c3590d3617641b346a9968a1aa2398c8051df9022e133808a84b70c3412d461f935a187a386c3590e1a176c3984a69832e081a533c50f17522b0c2da471b8d5e1c6a51ec695105e081a0b2c1bb02c928ee12686d88e0322f451d45b7853a274451e43bf840e1a5438383be86071c042db42f185e20c0a37acb910f96212c37a47ab8e3e17da36bcd690dae359a3d4c7a90f562ea2532cc1b0a49298612f856694bf3bf452ecf1313a1296e7a18638946f28dc79b427d8a7e027413e414f9ad2053c6b34a59928628145ca4a579dba182a522c6af09d127d650289429397015c03c49af9ea63d9211fcded047e37ba305c55b0ac6288a2b5ce130ad6265c4d7860a8677099c19d45e5986e179219dcb8f063e0cea280c5011bd9199617f87b91f9212c47ec866513e9190e38785c085fb190c17e429385260bf2322c6430c890be614986448203040417c42f182020bc2327c9cb0c9d290e4e58f3c93a3272c79d42df85be2742143c28713a10bb673182ec939b37e44e6499f948a2e72274c4e91721263e4cf8b8a92f325e45ce49578e9a255a3d9c1110f651f562118a428a3f093c3ea4427884e147a36ac6d517250b361668b86839307245cc480f931e2e5a216c8d3101d057e216815e8d9b1b345c4497f92fe2e3a4d3c07d134d157e022812f044a015403c454d8abe153252ac18f0bed294e5c68b89142a178c4be852107de0d62526c9e70fb9254e5c6886112a5242629f89089497024404540059ad2359c0028146917322e47e9419b972e0d6c5cc820d0d0e0abc0cd81c886b72e64551871d03910d3629d852481470d6c1a6408f8146023a524ca491149182e305854c93d327a47e84009969e002230ece470c3925fe714897e94933d84523cf431e99291629c831b138d290634385f4947f24bc2ed8926836306c42fb4a3d8ca23d4445e8f651477231c51ccfbf17322e5c7d6832d13e51be632f86f88c470cfc0bf41dd83ba18422afc55f03b2188a101c2051776080a144c289139923c647889cc93bf3c444ef4a379dca28a2510cd69027a359a393cd691ace28840a3453d972e11745f08456894b1c9c2a644a39fa23f4c25c84a5094614f2002c0050dad147e0d7851e946b0c7c08f4a33815204a24a7c94f171d27e67e487c10cca3ecc7d7832d13f128ae463886f0f8124e617f8fc88e4f15d431145ed9e0a3c1c49c8726829305242f642438486277a514cef91445289e73082ec842f403410b4a259bee2732280c5011bdd288e78789de9443094436b42bd857a1a1a50fc56703b9287612c825d03f927a64f48fd29437195c7b288bd118e27ca505cf130ca2272c45e8f3b0cbe3d44505427b84f62f7c13e4a1983ba38722bac1dd0c2d03ae2ba80ea942f3b9c77c4a139e9a284678789df1e6d282e438865893ff00142a049fb90de40344fd42e39cba0b8a2ddc1dd1c3a38c2047c08f0b7527f61cb828293f73f244fccfd913eb10bc3de49f38cbe21bc37cc6f90cb127a625184a5041527962e188fa933f1e7c38585b0923f247c5c6451f84ca267a1b4c51f06d1174e5a285f48b23174c2c848e18c662382274c86709d2314c2c349bf937e2e5a4f0c6250c4d04860908b88801321a400449c9968a2ea24d0c24f0bcd26766ec899d171905260a4834a933b18344ce46d58c421b524cec1dd0f5e0c42485ca19001105960b2890a859338f41648e3e9267091c10649218032272245ccaa9155e2ea2401c921185e2492393c933041918ae4a28a0513b5172e31580ea8acb27ac4a285528a632e7429885510a55154e50489da842f15944d0821685cf26841734311933a349c45c411b8aca2674693811a84d71594693899d10060c44393826b0b96154c7b747b993421ee23e0c9a10f811f7e4ce8d270fbd19664d086588c4f1594313464f8aca193a14ec5650539071669381c4861f1594693899d10060c3a170cd27133a0b822afcd27133a157a2b5cd27133a15aa2a4c565133a349c40185488c1b349c306460b9a4e267430542fb9a4e267417d42f39a4e0bca12fcd2704bd07764ce81dc8c7b267431e400b933a002c7088e248203268408040eb934203aa4efc5651e4927464ce8e0e939b267470649cb8aca3c9a36ac9f70da9117e0b8853b08bd074e0e985948a5328542ef891a86d314a41b4840a9393013c01d49c7973a14b46028524938b138c34e49c397321c7c55181c89383093c2c049bf82e214ec22a44f19712285436d84f085eb26742b28d2705c2189c4d182f48f7b268431a87bc935f076471349ab92ea1b024d4c007174d187630e82e292b305a44ac49a781aa02dc1054449889211341e949a582e225624d1c8971de126865ca89a11732) (q (ReplayFast.packedGroup 6 0x37ba526ca67172d252e5368b9c90bb03b458e4329820a2c8a154c329172509a64a58a4c830b2e645c78185055202dc13442fb85f6217254dcae917212a5654d8b9a89fb13f45c44a9195c22e3226dc4db171904960928b8894df2cac5cd4a2f96622e322a3ca2f0a8d292e51788388df7139c37d464d8c9a2e6a478cafd1735200654a8b908b432bbc5c64597928a29ba1faca9117210f1e3a683c684b70fd412d414d829a2e5a004cadd001110ce219826510010f765ce83dd0a45123e5ce85a118e2165a186c48f1721022e1da808a828b0c340a2481184de2c42210c4211021092e1258a4a8ee30e043b848e19296238237bc6f71eb109d613a88f088e3007c00d823a88b70094010823a818703040618470840b18b410341ff88b607fc1024b7197360e345f884ca96db0c4c7b08f630ae63cbc31c4b6b90a21f02549cad70bf513de5ce8b9b1526165c5cc842309ed2ac65588b9096bf09442c14a1f96be2e4a4cec851078525ae4ce8a1e8b9f086c024896a86670ccc2e74b6597222d8e3518ab096bf14fc1268b21972602741e983d7011a0344035447b972e152c5cb8351164111de5cc847b17d611da044c0890415269645a86be80e301f403882a68ecb0d4c29e40c782e2152c06389a48def3d6c3f186f68a172e242ee850a83ff07fc3b24b0d844a2c32367c9b50d9d2d761a8845696b32d645cc42b180fa01c415840498436012414548cb941e0642247c58718a6123a2f5cacf042b2fb410a434b909617ac1a585c30c361a1a447c18f05151f065c5873f1191199646581fc8117024c0454349a016199417f8349111e1f025adcb6f17212d661af891096af3d4c32b88bd0cbe18a408085cb085e2d567ec8fc910de231c5a9ca471ecd2d3628c8b2f138d2d263a78b90943f37645c68b8b1b8a0f3c50f44ff8afe13fa5a3c08306da01941054b41936626ec5d4486b9732155c435493d820e040c082893c9073225441c430f95be25f2135c30f04d5119e233845c84d719a41358b3f8ae63cba582cb99160a082a040cb8f072e082c16d808105512cde44588d105aa2e5259acb9915be251a4bfcb910f9619b242ec97f05c50b7650282dc813f027c04e83ca90b32e64105842510b91bbe42c84528bfb2344502843b115a1bbc2fe43fd940a0ff2599cf6311491db611b8214895b00643cb4389871201e2092c31f0249127e273876c874f127c5ca4365874e0ae201ec365040e00f4256485591ba131a30cc0990ff104a62bd81290c32215257bc57f15ed2cc6110818104352cb65cb84d507b70f6c5cb4a019402275a595c4ef0c992076597895d10392ca616b84c6964f2e443578480964b2e340da84ef09b52c8e390871a82d70c141cb806b02d60b6a590cb9702e210e2583cb0717392c7e4458b69138d098e5c684ef00c22bba0a2c3f504c5035e5c3809907e6051407a40c987ae035c064407580fa01d41ea4b1d840e1a824bfc2eb0c6e378c512897e96373f64349c42f0d251d865c5873f0ec12c662e38acb0ecd164e3e48592962f2e3410d84790ce92c5629f8b6f16d214aa51ac92f119922e645c8fd090632e240538a348407080c5c54091812220c2589c3530ce922be5c48d53026a183226bc06709ad1ef65cd841509ce13221ffcedd07fd1a4e31a87bd0b962dbc17845ff97161cfc25a85fe8a8f22bc349423b9bda37bc11d8b8b079e2e342a3822e962302a435a811e8b3f2e745a5859e961b08dc28447238e462e2a3cecb8b060a1e7226dc22500b206fa131c4db04c52c2e5ca89ef112213322b5cd3d170e2e246a981350ad519967e0866517312c262e287ee960f155c1ce4b05884a0d7c23d43b1973a2cb41d84a6f91a22932418c17110610ec6338859687570ec41d5449d971e15b42aa8a6e8933126424e8816922b245422a4aa9955217ea047c08f03f927d64a289f4811f287441d808e857f0afc39d836c959f09bc5674b03819a00ea580c29d0ca127de4fb828a95fb004c00b8afc95ff287436c490b969e242a57ec43715350eb61cb83ad05712be60da8675043d2bde3b881fc95eb2bd44fa8b9495eb25145ca4af3928a2b622d6c8490e2216b22b8c0610ae12bc64a28a0915552bbe18f857c95db15541fd848894e323744f389da905b0c1c41641df94e2077a36fcd690dbe359a575c7a30b6117fe49a85fe93ef063c4a3458985ae132a15ec58907de0af2035c39700d6082a408c2491021135e0fe84d71021124e4fb85c709252ba642885e6845f08bc1054949914a284c7b0482d818e20b237dc1b50df50d265ce8949069126564ca82e295cf087c571c1730f4e24ea30fc9450c3d2b8618f83788c9b06d432642d393320b4a56cca090af52b4e46a89748eaf2e647e084b10ead179628383a286530ca419f85e49533073454c40b585ae131a043c087016a20d2567c18f0f0e0a2a163c2cb058e082a566cb8f063e2ada564c72d14492b067f0842e90bb060c42e4abf972e1c2c55185b480d7025c0354a9f8c66168a15eca9d153e0af255ec06300c2163a55dc30710a203da1dfcb3d077d2ade5c78557054b06341524ab58aae11f23fecb8f0aae1ff2558c84912ea179a557c6c5040d2aae4f380ed13b5221670d888505c509d63078a2504ea2732092cb89025a0492553cb99030612141344a97856a2a5a37fc71d0dfd) (ReplayFast.packedGroup 6 0x2cdc214852e8913288c4ef89a30c490fee1fd84f30911255e5c6806109ea208a1b0cb9906c224423b5c95700061daa4b0cb790b61255e1938b948d370d641b38adf0bb61a6a4a6cb9b036a2c4210ecb8d043a29cc10d4785915a2e52202c06108091186182846080cf019c3704447813a111a24ac78509291e464c9879092972e2c0838103159616fc591490b86162d2c1ee486d85762e3a10ac21505150a6e7f08b9b173a0934806829b147210744a5482d973a2dbc126869f08522e6a409c4290d3d1c6e26a894c8d1f2b6c4368b6712151a2e4378b1a87530ea41b2427584ea371c4288b908a6f235c4ab4275972a1c6c5e4827505d634ec345868f178628244098945172625744ad8961173609d41758d3b139e2f1c5c585371721204e46889d68e370a244288b908d1b078c57e453791161a344258813101a299c0ba871b0a7e2e744ae8b690a6d1c6e5c7809d173a093414d84dd105a2e6418e871a9793282413a82eb1a761a3c46889da978f21445c84bc39412257c36289d9101a2e425d5cb8d1bb20f3c5144b5f8ff6289a06dc403174e132406d8202950f25144b08b930a7e0e7628a8c1d07390e9603183a50799253620e8a86824727bc0914903831e1c8448147df8fbe185a3fec7fd1719213e5af86f68c9322d456f894c819f2e345cc82e906ea033c037448397563d6223bcb95116a213a1afcb9906be120c23b46478c8e19244d18efc861f22d41874bc1973613bc5bb456785d6159a5d9c18d17652efe127888b0bd12ef6019867e9777281440c4823971a06344114a0b8aba192c77e829d14152ee65cb889b154216a25b9c24d171d253e4a782e2946b28d449785c317012d063d485fa86970bbc5db432f865e0d2a514cde3144920ae5138e528b5316a45cb4765884610a405042e590562e42012c023004a007c5cb85390ec907de0b981f705c91b7636e8b9693d72e4443385109267281445685a28c5727ac31546e99c6a392a2d2c6e90b49236e7788563145117ce3e189328b6f3b742ae85b689c7138c30d45b79f5a3bc42b18efd0c9616da234c423065611a42fa446b8846063c23585f2857b0af45c4485f87ba2e4a3fec181044201ea020c3dd0a462e4c4aa8942807b010401e4679830e19e40f1821a8ba317645b9459596d2217a147cb890c6216540ca85d083072e245048b8d10ce29ac14785e311b6236431984fd06e6081a037cb8f031a01243fe8ab700de060a30dc84b0c3526a67ac8f5b07c626a45a04bb397662e325dbc9ef09991de63bc8b8a976b050c4924bb389ea0a2a5d8c32b09ce13bc5cc8a31140a22d438e8695133214a2055ca0501552a7e5cc871f16691c764af8a9e8d3f2e742ab83dc869f061c34f40a3869e028a181c71d06052dae5b58b8a975f08a43dd8b8a8ce3081c0768670975b3d641f18f5a93231c2c58c4791932202822dac06306561e4414545a98b5231242da49d593ae31bc4ea4b7b8e221d9a2cfc423173a167c5b4895d16f510362068b888b7318cc2dc488f9182065c44745b79e2616da5d5cb411eb510fe2e3843e974b2e643d5871f166a117230dc61b05992e8e19584c897432e2c35187e195961c443f04b9f91de23b42d54b85912606441cc8b9292ef27bc4fa8a05099a2e4c05589768acb15944f78b9312ee154a118c231174d2e0e30a86c4881f234420747798b8e16aa2cdc32b16e11246565859a89172e2c4248778826704cc2458491102d0b1e5c48867051d0b161038755078d0b0e16382c5058e0b0c5ba42c596ea0b14105471996e21c641c64b8198b623ea5bfc71116452df62cf8b9896f71a145cc4b1b9f92198458d4b79989e16ba0f0c91b03c2248a549cb8d039a016c548461981da275a13fc0230c3105a60b48017143a14ec13f471b840e05cc0b8871b14622e5a350cb89141e0fba2ebc10301da1a8219bcb8d0bae1e8c19b4941942a22d439285a306b218cc3aa830e8f572acc3d547b192821ec4549405d80c6017402d883717192dde5cd857f07190a9e45a85f680f72e3410d8bc3043901b6036807b054d24ce3a489330475260610388ad13010a3612787cb0519173e2c180030ded060e2e78183041514de50788d10a6d123e2478b9c95f70b5c08c467185de292a247c671165e123a167c2cf01c914b628c8afb0a5923fe62d88fe8f7b13543de404b844a01540978045009601e25bac4e109da2e9a5b9c92f06cd10e65cb835108710ec65ce8951076123e64f388f896ab0d4c13683d096a32e7429c8417160d2cc65cc8557082e221a380cfad1ea6195c5a987008cb33cdc7a98657117a197c5aa86589657229452dca5b1ec51a863a386a094cb2e7453285148ecb2e5c20b80e5972e082c212876481c3038407283d2941b2d9c506881896472e2c35185aa963b0c2c27d8b8e8fd32e6c1c087e896232e6c273842909912a1e1aa8a8686e72e342f18adf06e52bf618f8061043d2bbe5cb84d5059d18665c383350c32082a3e7cb8d09ce1f3a39bc3050e6d2ba65c5816d0442080a4b5c26504ce15fa3efc2eb12d50c463ef831117150d361a68b9c86170c2c5cc8b5117292b860898111026a1b5c5c44a7b83b22e3a34ec5c710a21a7253aca7b14ea0f3256ec35906cd29b60ca81790b19299e10385dd0d790b7605482dd17290b7e16f8ded050e20246e38dc517f2))) (q (q (ReplayFast.packedGroup 6 0x386c5c683cf1bb2214469e856717be191c5ce8b69169212042b58ee7176211b45ca85731e86194417b831306923db44524c01972618ec55d89f108762e525ffc63b07ee2aea5fece531722070c5c588491c2607346e288091756386c5c683cf1bb2214469e856717be2e745b48b49090215ac7738a5686932e5c7f0834894573ebc5cb88e90cce22947b38fb314552df6211841516f9202e04e880a8c173b742ad860b100a1962033cb9b0026003c0dd80668b3f10742cf4ae997161354574406b8046008400d8307109221440358b8697f72e6c2778b7096ab3b945aa415780c6055a417c20705de22c44174a3d860a05c426a887f836a21fa2decb87171204d469e8d531ca62e2c1e78dc51c521532248cb8b0eba08342e28960873b12445cb42cd93de0b341ce85bd05de185451e4bf99116274a5fbc82913a525fe5c88b6912fd1d865c588490ec10576007867f02b9138e2718b8681df05ec0774aa99552115a5fac9ef0fb92fc6773855a937f2fc45ca495589aa26fa291c95512a2148a474c8e913bd225679b89e71e5d11f6273847c8cdf22543374b49839e2d245c6419183222e42236ca8908da189a5f9c2eb1756371a5bfca610ae92a6e7ac86f7077a25ce15a897293a337644e849cd9eca3d44301ca5d100a11b64d18ef88197063c0c68b8d0eba180a053cb89014e018419a80cb08d9243e4f785528a332e2c5658778892f1f4c54d42eb85d628944e6890f0acd11ce24b8b7e842b08545c640c5920e031423945158a322cbc28a4bf1940a0f6a5f7c30b0aae17d25f5c997047615d25f4c315114a1ee25efc1dd12da0b8c0ec8bd896ff22942e78f60959b2e246a886d10c1927e6512872d04bd1ee617f89f90f712a0e2ba872d0c2d28b65c7867f159905860b08b8e82af01840ab416182c22e6c5168b9d150609344094a8397262bd20c8c8510a2105865168b9d171e09340b08695145a2e745ef80a9146206445c88b9511162b345c6874d01da2fa450285778bc215dc4778bd2950303b458948fd813215820b0cbdf172a222c0b08a050af506465418a811712064438e869483232e245168b9d11fa222c5ef8b7f11ae06444498beb17252fb65ce896b16a12fae5cd84f3171d2dfe61c8b9491fb23f45c44abd8cfe1a7a47eca2d173a28c45c78557172a083c0818b9b15e21a045c945ad97162b2c5bf45718ae22af20ebc1d703b623f21d7c31b09e50eb62d68b8a86cb0d941d7839686cb0d941d64be993aa2e525f3c9ab0ff526d610781c315622e2a2f8c5f1137226d41064be597221d3427444f38aae09342794be38ace15d25efcbdf150211dc5ca8945172622445cd8a2d173a13cc2ab8b8e97c3222c0c84bdf97be2e3a5bfc5bf16fd2f7e516824d17392f76502895f13a52f6e43685c097b3389c2ba4bd395be22d4493441789ce2be21bdc9e90cc218a408085cb085e3f647e48fbf082e0dea5afcb8f1c52076471882ec950b394c5c58dc5079e202451487f684bf097c51289cd121e2982521cdc514c127465e58de3139a2eac6e38a608a4f149c5c946d5971637141e78a848c4b183c50c8dc7079e18946e24527913e2cf429386d4911f18f45af47f78c2226ac31f87fb17a5036e06d8b8a84a728c444740b18fee06240cc87ff175202c412941c597960712402cf1513a1193e78a8a428c4f3c5432742e185c2189a323c8050c8d2ec64028efe8abb15743234b558aba3bfa171ce4905c50b7e16f8e1e950f0b7c710400b85be002a143c2871c3d26ae1438e208c230a1c00543118622184230bc3110c2d183e1888e1c85d70bac307463785d618da12fc25f0c1d26065d88b948cf319e45c6494192822e52067c0cf171d01be0378b8c80cf019c5cd4933950e2e72147c28f1729234e5aa8b928f5726644c044ff93562e42194c4ff1735042e085832884d323441344405880a2e323cdc79b1735186e4ad89328baf186c5c345a79676169a24ac7ab1731041608285d683a7074c5c443a586560e921cec495170d0d3e1ce8b9c860728c4181424984920d3a38ecb9514121c720b4c00f02d1151e46785468df71bec5cd43c791a60f1a5ebc9f517252f5645a83da979f0bbc56c4a4b91aa256c52547dd91a21f725bfcb8b10922dfa5e4cddb05be0a245e48e5305262f3c5134b5f8c7e2d7a5e9ca2705252d7e5af8292979f38843fd4bcd971e38a40ec86409797097c31b46e9971e38a40ec86e89793002c710863e978f2e246a9813503892f0e16f8e130016387c31f496192c22e2a1afcb99082a0d7a199cb95116a0cca5dacb6f0fd2267a1b9cb8d0e962e344338372962727bc4ea493b92762e2a472c40b17522b5449245eb971a09bc0c785ea90671cfc3a786e1171510e621c8af68e27239447989da8ddf093454b43db93261c4a12cc09d0a7e096214cc2990c0e1bba12cc2591065024600a800d143a02420d7c09d1065059e5c58b9702ce06bc1ed8b13040502de05b82da96f32e2c5cb847b0f3a07f258dc05b051507fe58d81fe91d3199c4744b5d96ba2e5a58dc0d308a9013e5c4820b066a013c0934b0796d20b52397cb8d046e2e3418f872e94e710b45c54a5b9412276a409c8131739277e797866714b510365c485dd10ce10324c9cbb5123505ee5c385c702f5189639e8b8c8a5f2e7429d8417049a2c1a279c53f073a) (ReplayFast.packedGroup 6 0x6d41378379171d032e51888c0816728c41ab406b971202940968452809f233c337403992ba2fd201acb8b03fa1ab43ce4031971e0c7c152402b971e38a40ec84a4805300e40148b49172a26d44ad8a050af500a65c78b490056070c01a81cd171a2e2c01c80b31722027c01483c3157627c42074029972202cc0e18b8b013e2d240158031006a07345c68dd91ca637144048bab13561fec5138faf0072032c0e581791e5e002c31f82fd0c8e0a745ca8f4301d6158c0ec8d3d170e384c1e78b891aa603e409a8ee7176229747a88657024e2e4405981c31716027c5cb804f0a7209344b98b49006200d40e68b8d1bb2394c6e28809175626ac3fd8a271f5e00a401c80cb039605e4797800b0c7e0bf4323829d172a3d0c075806b0ac603e47738bb114ba3d4432b8b89170e04bc19a86f71eca0bdc0d28b9512ba281419983f711a506965cb80b306a600e40278539172a3ebc7b688c710de3f848068b9706f6234450284af1709049e07e812713e2181c7b68edd14ae38a44ec88bd05c23cdc4ae8fe1201a28aa035cb911716027c29c824d12e62e1c011806b05ca2e2419a80a508a609bc2c3417993ea2e52065cb910ace298469e899d1aa502ce5ca89f5172500e60598b9116d22dbc5cb80cb009e2e5c01481c3039a00d4018802b0022003c1078b490072279c1e440cb970e2c2c4bc8b8e81672e4c5ca8945126d00e65cb803913e20f2201ccf2f17162e345c88dc510122eac4d58dd91ca600e4137886710c2201c6a98b8f0ff61fdc5308a270396191c14e88d1172e2e445b78b6912f23d0c5ca8f2f083a14e44488b891eda2e447f08b6716c22da45b78faf172e2e2c2b18bb7140a2b7c26688b50b7a28fc4f18ee711722ec452e8f510cae22f4059812f0f2e0a641e08b45096a2ea4205893b158e05cc55440b3a01a213c7b288c710de1be40598fbe80733cbc5c58b8d172e10745c88b6f16d23db48068fe11f5e37144048bab1356394c6ec8b8f12f222445ca8e290ff61fdc5138039034a191c14e88d1176e28141a48adf074e11dc2c582c1123e05e412784590bc62854386835917a625f45cc88b7114e10a42ab80cb0f59116625c88130b7a3efc7738bb10c150f265c88b6916de0c9c4bc8b8e864f22442668b9485a71f3440241a59ca62e440e58567034a34f446a819112ea26520d2c567034a2982168c1d91109072e1e78a190761069669e890f1aa500e618583c880533db47f082d31e5e394c0e18dc510122e2c0e68bab13562e341e78dd9039634f42b38a19067a289c005863f05fa0ec4323829d007200a48068fc11732013c5a48b951e862e5c2b18e531b8a20245c58bab13562e341e78dd91a7a159c50c833d144e12c47d78b91034a2ec476e8ee4834b29747a88657117a197c3498fd91f9221bc4638f6516a63cdc5cb841d034a3b7477241a59eb63d644db8b8b171a26f43ae89bb1366158c5118b911bb23be477884e514ae03e443385e305a21aac3028ae5126a1a9449d8589034a14242e28326878b3d4443886928763394c5c78e2906bf38c4198c1d912d90c4e7b288bd118e1a2a16ec8e911490b4e4fa8b9483972e440e58b6f009e2e5c5ca8977049a2e3a0e5cb9501d504f64488b5081d7281440c40299722070c5c58b4916d203ac0148497172a266416a40eb81d62e5207cc5bd171d03ae5c781c31b8a20245c581cd175626ac5c683cf1bb234f42b38a19067a002c31f8e53144e0bf45c38b97009e00d40158b4901d62e445b4880103961202075cb891aa604d45cc85571a7a2e1c5c88b97083a2e2c1e78e531b8a0bec32382d310ce2e242de8ee7176211b40758887027a0cd45b4843b13e203e2075cdc517160f3c69e8e5305f62e4443385bd1dce3db45b48b97173212c47e08faf1de23be42b189f50876288c44a864f1ea63f8432b8b53117a231c32f886f1f923f642178117020203ac19887571f6622941ff89de85a725745c88b69172e25fc0e5859d140a0d244fa8b9284d328141fb41cb970e093429d8a9712ba2e445b4820f08ca2c3c0e5895d17222da442141cb9712072c4f888d90789072e5c380f9066a04f42fe404f973a2e445b481cb1692179c5c88b9d041e013c23288d90cde2e5208fcb8b159623243ae8b090419013e1078b9d1722119446a8969039a2e345b481cb16920f0c5c4803500621164434886104d2072c5ce8b4908b209bc5cb81c3171607345c68b9116d21f2c1e18b8f041e11944b4824f006a00c40b18b95024e1b2408f82d3013e152c4b9804f05ba04f2169cb9d16d2165c5c9426984d22da4303857a84d320445ca861b140a22b43ee8b43095627b4205413d973213941af404f9712013c105813d10ed072e5c88b9d03862e2c01a802b041e09a4232896903962e545c98b9d0fa21f4c5b482d284d3070c5c58b91006a00ac1078313173a2da45ca895d140a0d245c982690761072e31d8abb13e2072a1a4c85117fe2e1a189c02b006a070c5c58b91173a2da460081c317162e444288b87173a00d40158951172a28141898bff1e590c4e5ca85731e862ff47298b9103862e2c4248e13039a37144048bab1c362e341e78dd910a234f42b38bdf13561fec5138b9d16d22d24240856b1dce2ec479b8f4d1ec227347d78e53038637144048b8b039a2eac4d58b911092384c3fd8a27111e)) (q (ReplayFast.packedGroup 6 0x18dc3088b8700c6242c1ee85510aaa3d0c0a28b99027e22d45028519201a2e1c2ef85e30e3a1a54103819b0bd6224429f89c6833708ac2aa8fe1173222d42b181b500c613240df82d709aa136426881ef046218ec48c8bc10336251c0458622828b2e245e3808b063e289472989ab0c7e162419584ef09c2251c77887890362376c2bc8225115e1bdc50c833d144e0a4c325829d0ca20d7c3988a5d1ea23d944638315147205141cc835702f2205c44880370531162618f8fe1173222d40da832d1f7e132476e84d51f5a186c77885890b06213c54f85448c472b3c147461b8992180c5bb460590922b2c5bd45fd902e0a622f5c32b13020d222f4c6970b4e143a291cb9b171e155c2148523171e204c5ca88d116d20b52291cb930a46250c5028b948bab251452d45bd85ae2c42296c9450c4504ee5c78b95027602c401c8557173610a412683dc827727d45c94127971637143a48b7e81d703ac4fa8b9481d72e545c78b93016216f45cb851901d6093c4098b9a81d702c42de8b9702c2155c2ea80eb1712282436d8b8313de04ec5cd8ba1085223444a68a5b024e0b5c448852d0d3117565c78b93016203ac4258063063e16f45cb8519173604dc4098379049e1dfc2c545bd8b7a2e4a058c0b113ea2e522a3d00d054907760ee8330826f2d240da81a4824f049c62d81368a2b122479b44a59bc627e20e4cb9915461c3c1ad85f50392081c252820f0cfd138e08984e289e32b1c28441b180c6063c3c487ec834f069c0d84469865613bc492413f92b6151a09dc8d512b620e2058cb9501d6212c0588b6f162604ec46a89750bd102c65ca89ef0162257c266413782862332093c14313c902c65cc8b950bd62e5c28c900d065a3eb47f08b9b1eda3d0c7978fbf1096018c5c780b10f8e2a0407688291ca6069439e8edd0ac62edc4ad82ef0a9604dc2ef85d51bb63bc45c48d53063e2f2c1b78de3144a1622058cb8f17322e542f58b970a322e745cd8f2f172603ac348856317762edc4688b0b12b62e842a580b109e2049c259853f163d049e5c78b99172a2e5c28c900d1fc227bc7b680630bfa06fc093822504421bdc31d40b1972a17ac5c78b99172e2edc4ad854b17422eec28c8b9d17262c2c50288d1116a158c0758b9b0d2240347d68fe11eda3cbc0588ef1027e0cac4c9861b0cae18ec7ad8583130e2a8c23444f1972e2edc5cc8519173a2c2c46888b517762e6c4f780eb1232243409b896b05de1a54115870706b615fc278851517de293c528890089e317e45508605011613c232bc84b0d46162a31dcef11dba2e645cb832d1f5a3d0c7df8dc7051220242c48e528c3714fc58f413f9dba2e3c5cc8b950a3240341968fe113de3db47a18fbf00c617f40df8127044a08846e382890dee2024729858881632e5c5db895b17422eec5b088d1141a03ac4258b9b0d222e644f7806312322434277813713060bbc34a8bb911f62404383835b027e1d8c278831f1206072454e8a51016118165b08b6713de0cba301c1870d1a1722093c84b11861a8c09345fd80c61dd411481be8be3022c57b45eb972a2e4c2de8b8e8bc31f2c5ce45bd973600e45db85b3912225e217bc65105c20bda1afce2906be2e3a2cec60f0e5a28622cbcbcb17ce110c39e8dc50c1e2d7a2c4cbe70fee289c505454b8bc229a229aca770b510d5e20e83568a331f2c5b4881c89872e545cc82ef0d2a0d2225ec7ff0be112965cb830b14fa14542d94497928e0c2c340448197161dd440f4465918e2fa2221ca1916bd04de486813681d703ac3e487c70eaa206c5898b9486df06d45cc88b51eb6213c2c18987044a2a8c3f6836f14a907ee0fd89c8862738c419840eb972a03ac5b78bba859b035429e42a79e5e29720dbca230c9d06b65c58709088606b42d78baf097a0db45cc832b054d00e65b4803881d71e340318b9b08ca03ac189878d172a3d0c7b680ab141a28144fa8b93173a27bc193881916c2394c2328481092e3f845cd8821201a212c03184a50656139c27684e1171e22d450288d1124a24b45cb81b51e5e2e4c6ed8bcb1bc627e4137857917ce1fdc51385b71eb23d6c24185cf07d60f8c00381b7060626a4201825b059912961898bcb0f1a376c6f189f9150e2e547a18f6d015628144fa8b9313de0c9c40c8e5308ca120424b8b97173606d439e8821201a002c31f826f1096018c041836d044a08a437b81271b8e298450c833d144e0bf45c78f2f173606d47f083790b6d03ae0758b98892f2e6c4bc8b8e89032e545028b9b08ca06d440c8821176e27d45c980ab173a23443c68063121a13bc3cd85eb172e04dc177822b019623045cc84230e2a1fa41bf8afe826f27bc09b8b8112e111965ca8b9b176e257c4ad80ab13ea2e4c4f7832717422e5c4bc8b8e88b312344c543bf972e227c1df4453954e2c121e4c3310c1e38c2169c73105a50f167ac83eb1eb50b8677282e0825b376c0058a870c7e0be4325829d0ca222f45c78be706f2289c5cc8fbf12f60cb409642319eb23d6c42783eb07c608c21afca1906bd0dee50c81dc816302c429a4357884e267a1a4cb990e4a29020a0c141027e16ba19fc7b3067d0c4e6a986b71aa10bde7a8831285c32ec430142a59e5e19620d5c1ab01dd06965c587110a3105e65cd841d098504b632f8a5d0789049e3888b1881d7) (ReplayFast.packedGroup 6 0x13540da881911a22dbc27b84c9172a2e6405889a480d32e3c2ab818d0cfe2adc067806f0cee01a406244e1899e13842644499972e0d4c24c845c855722a449482aa8b3f002c5e6459d886e05722ccc9f1081d164e76e8ef10ac6297a117c2070d4616fc586822f0a11162652185748a8f265c299cb89026a354c4578a828a473b9446d44f796de2c42271cb9702c2196c14c431380c6178c1bc429991ce23b42d4417d96c205f212dc4d904b503ae0758298852b18dc6f182950c1a167418942318e921f0c11844c39406278c4eb44ad8222138a253cd690dda359a24bcef10e620a9223acee71df2090a22cce3f10da38f21f5c10d021e17b21f4c06505320dbe5cd8b9d0f962da423a435b8b9e043c1b7434997322e742cc8685061611e2152c56314b90a660328b9d165e1f2c5b48b9512ba13dc46e8b06852f3b74772429595920baa149c38d13060e8c2118bb88463247411d42159eda21ec2a3406580ca09345c741c99dba295c2ad864e8363160c3db8482835b09bc2c5419b972601cc299867501320fa41eb4199852a0a5c10a417d93da169a0a1c62f0c26164a0a0c8c7201a27ca06ec3610cfd02a622d800480cb2e6c5ca89f5172a050c5c58523173223444248acb0e2212044a58b8f17262e1c0318519140a22d409f897502fa2e24045831f00ca167c1cc853112160f7411883b31122155454c89db033206fc2d084c9107603740d840659a7a18dc0a18dc505d626ac5c3817d171204d46a9860f067a2e3c18f8b9301162e2c38888490a462e6456581411e8614648068a051fc223442408ddb0ace184431f8f6d1e5e018c0328435086e104454c883b1dba191405484231e862e6428c900d027e22d45028b8b1fc221245658711028212044a58d3d170e018c185819b035a0cac25983490076257c0238b22835b18dc3088dc505d626ac31f860f067a3b743228ddb0ace3db45cc81bf028a160c2cb85b68153137444883f713b627b44f1859701522e6445a8b8b0afe10140cd88c5169e2d1402381ac815316dc7ac884f077a12b2032cd3d0c6e371417589ab170e2e2409a8d530c1e0cf418f808b171621245cc8f430a32403445a8a0511a2376c2b386110c7e2b2c7b6890b046207241d988911532276c23b80a903323b742cb864517123f840df85a1107616dc032884e839314fc4e341b189a617f20d6c03f0b5d066e03184ef123227da0ccc32b08d20f6c47781ac82fb050c5c587111092252c2918b99027e25d445a8b93171e2b2c0a085190902018c0be8b990d1e2e2c3888849129604fc4ba88b5140a2b2c0a0851912320a4c211841d086a10dc5dc81991692073454c869108ea0eb418d821104de218c3588b6109ba072424b81b106160a620cccb991716212456587111296050428c8a05116a04fc4ba89190526108c20e8bb909de1a3c2408063037e0514106819906162d1426e8891064e18b44f689e30335066638e89470d462b3c2c5417d82fa167c1cc890b11221c7423b86a30d62162a0becb990d1e2e4c5c587111092252c7a18519201a04fc45a8a051fc2234469e8dc51bb6159c31b861105d626ac31f8acb1eda3cbc5c382a5084610d40be83b511220c9c4f689e317ce06645c58acb17721c44424894b028a0834392862d168a066a0cccded08860bf40cc8b9911ce2afc2c185b683332a640e0880282fb2b2c2118bb912ea2e4c28c87111092137418585050e3a20bc35186ff041a18c44c589bd136226e40be819910821fcc1aa8b3b149a218c2c542a592ea1464565890b0e3a1a5441786a317721bfc1068725112214fc4e34299841a1f1422c42939732242c3f4871d098608ac36c423184c614642778231039a1b62118c26301162dda0cdc6a3007e0eb20a2cb8b10921cec5d78abf0e8a16bc177871282872e540da873d171e3db47978b930a462e6469e86370c222e1c0318519201a158c4688a05116a3f8472981450006050c2ed85d908d2376c0df8b89178e22bc110808b0b42289450c86f713560cf431f8a270526066c20e84350be23d0c2db419b836a06fc7f0900d09922ddc26a81ef0c7505165c38b8f1ca6148c5cc8fe1027e158c28c900d0e7a3db47978b93065a3efc69e86370c22051420e8435086e3eb414c85231726051421185df17321a3c118832b09c213b450288b511a211a44968b87094e096c0cd8f591eb6160c1f5835b13522d845e7419b8336394c7f08519201a34f431b873d0bc6376c6f18a2517ce289c3fb841d1eda3cbc7a185b685332e246a98bc7026a022c2f88a2508223bc44d5820f0c7e25d476e82f90c960a745f38a2712f629741528a231df23b941af8a8b0c1a371c6ed88490f1a1dfc2c5423183361cf469e86370bc6376c6f18a250a462e640a28b8f1ca6146480681b51eda018c0df8221044a1bdc5f387f7144e3d0c797841d1fc216da0cdc5e3036a2e3c03184ef164a06fc42782211a7a18dc308873d0bc6376c6f18a25135618fc2918b99027e177c4ba8145083a3eb421b843508463f8428c900d171e3db47978b93170e24642f88e531dba354417c8be7144e157414e819b1a7a18dc6f18a2517322e1c1af8a610c1a371c570800515961a641ad87f1155d066e1708653117a28e44638f651e863d420a2c52317323f8445a85630a3240340da873d171e3db47978b931a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x3665cd8b69173a2dbc5cc8429171e155c5ce8b95140a2dcc02040cb93ce1752032cb69173a2dbc032407b807e2e6c0da8b69173a2dbc5ca884900f6292c075810512ea2e3c0ae8b8f172a01ec525803f173606d45b48b9d16de03ac08289750e2221241378821027e13bc57a8b9304b6032c1148227044607bc0f481ed1632132426284370afe024c1da84dd0aa2155428280730f320f5c06c80f481972e6c277821b06da063c0c3805f01962174108841116ed04fe4108b9514962e6c0da8b69173a2dbc075810512ea2b2c388884916ce05f450289f511a222d41b38b930d7e07840a88b190c0a23bc4ed895f05de1a5409f80ca82bb162c351821102ba13bc0d28437082215fc02f84c503de06fa0aecb95149600fc5cd81b516d22e745b780eb020a25d4424858b0e8a0bbc5658a0513ea234445a836717261afc48d892f13b6239c0ae8423083a0a6455f8a75033d05763888b9b036a2dc426484d503de07e436e81c1169a00cc1d9815d063506965cd84ef036a2fec2648bc106fe07e40ae4151925622d41378b9b036a2e7411481b304360db428781fb030e11ac5b880331475052e50288d115b901ee565803f173606d45b48b9d16de2e6421484e7129a130446881ef00f62e645ca824f171e0a3434f8891126e2e4a03dc14b0ea623e45c98b8f031a155c0df807b0d3d052e01f8b6f16d22e745cc894d03de2e6c42481b5171e06b43e7407b81862ef201fcb8b10921c445ca803f00f6052c39f893b0f4e1dcc0d28b8b10921c444a58a4b12ea05420d2c1a50e7e2e6c57a8b93171e06e45c484e8834b2e743e58150829701ec5ca81a5007e2e2c424871112962e540a5874505de28142bd414b971600fc424871112962e540a58a4b12ea179a0d2cb9d0a3221ec5c78b9906de06920dccb9908520d840c684ef01162a6457e41a592ae2e220a5cb8b173601ec57a8b93007e2124388894b172a2e3c0d88b89179e1d143e385e6828b01840e68381160501ee01f8b9b17162124388894b15962e5450288d117ba051403d873f090213e449d8b990eee139c214891b116e0dd45c7407b807e2e544688bdd17162124388894b00f6292c4ba86a30bcd05165ce87cb091d04fe5ca88b50a3227d45c988d1140a0fa4491891b11de23ac53b89db0b6616a203dcb9511a200fc5c588490e22252c2d38b8f17322e6c5c48a93172a27d45c9808b063e10a4139403f97162124388894b15962e545b48b6f007e1cfc240893b0eee1dcc03d813f149613fa09fcaf5172603745c7407b91a20ff427f403f96d22e745b78b9b17162e5409f8af517260b9c5048b8f01ba292c0a2803f039e208435180eb122500fe0a28b8b10921c444a58b9516d22dbc09f8b9b15ea2e4c5c780dd149625d417384ef173a2b2c0a5803f08461074157807b039a017c0df858b0e7609bc106825305de081203dcb9b16d22e7420e8b8b15961c4421182af086e2dbc42481a507d2052c4a58b95149625d45c78a091726104418d821109ba20bc1858303041a18c453688b5131500fe5b78b8b109206941f48acb0e2216ac49d8b9516d22e6c57a8b9301ba292c5048b9d16ce252c0be85350456005c0e3818711e20574177820702322374227871314b618cc36e89e30b1e2ce4137803f00f505165ca8b6916de04fc5c58b9b15ea2e4c5c780dd14960b9c50484ef173a2124388894b15960184131808b0afe06e40e787450e32179435181bf05260bbc211862d052a05120dccb8b173604fc57a8b9316d22e745c7808b04c615fc0308acb0e2221242d58047037214d65b48b6f15ea2e4c5ce87e9063614fc4e340dd973a2e6c5cc842910261fa406e42e797162e6c09f8af5172613bc5b48b9d16de2d9c5658711109205f45ca8b8900c22e3c131808b0afe06c452585350d46073c38c895f037e0a4c20882951606011c2d787c50f7e1eec1068a050c5e0b9a29acb8b10921c445cd8b69173a04fc57a8b9317122e3c04582630afe018456585ab008e06e457a8b9316d22e745b787e9063614fc4e342e7891a0dc20d8cb99152606c20a2c14504190a565c585c50de106e621a841115322c0a0d8c2630116176209fcb69173a2dbc5b38b9b171621243888acb02fa2e5450288d103622e3c14a813f116a14d435181cf1042257c31980eb099a0d9c36388ef0b5e06e42058b450b450a565c78b9513ea2e4c5b4882d173106c65ca89f51e5e2e4c4688a050ac63bc46ed8b69201a2e745b78b671fc22e6c5c588490e22252c6e28809159605f47b68b891aa604d412f89ab171e38a43fd85eb116a14d40e7874501d60d2c1778e5303c2248c48d8d3d099a289c3fb8295125e239c477864b092e3b742d7829d1dca06c446d86531e6e3d4c5a988c70c1217b417388a5148e3d822f6cb9d085229e40b08813152616a4132899e8a6b2e2c424871112962e5409f8975116a27d45c988d1140a2da45ce8b6f159606942d583e91246246c5cf88eb076e13344bc895f05de1a5429a80ca8bd720b45cc433b971e063419d45d9973219dc1b081fc8b7f1abc3bf878107f9021e4128087041504ee5c78bb300de017c33f406582760192139cb8f0aae09cc27945a797ba1d6c156c95b16c909ce1d98b8f049a0c6c344818704e60ab2062cb97018a2e722d0cbbb13ea2edc5b785b3172503165ca8a09083a) (q (ReplayFast.packedGroup 6 0x376c6f18a251356371c5308a19067a289c2ae829d1fc200bc1968b25112240347b68b1313aa01a45ca8b8f00e22e2443d8b9d00f62b644488af309e62e4a034cfbf01261bdc03440939aa22f2c39e8ddb1bc628944d58dc714c2286419e8a2709de06d41108ae9037e3eb42b8898906be3d0c7ad82f680db04145b24049972a00fc5c7801f164a06d42778a2f0dee00bc0388b8910f62e74729807b15e62b644af889112b640346a88ddb0e7a3db45dd840f1a7a3f840cf806d00f62e540388b8915b200bc5798b930b32007c277803f036a224443d8b9d171e058421487cf06f2017c1cd83a116521bec4b18ab503c62a9421985a906aa10ac3328049027501b67df815d1b8e01a6797800b1796378c51289ab0c7e3b7417c8a19067a289c2ae829d1a7a2e4c714835f05c23b940758f3714ae15340a3809d0a7e2412024c093120d00be01f8b8f00e2007c03d8b95171221ec5ce8b9908522d642ab886509de2c940da8af317262b644488bbb0b3200bc1ca83a104de0c8439481bf061a082c38c89630ad207ac0f380d70335007e5cd8071171201ec46884c3172a2b644af895b14122e3c0be8069116a1a3c00f832b09ce14a44ba86950cf623942f485d2803f2e5403d807117122bcc7978ef10ac635445e5803f0e7a376c6f18a2513562b644ad895f177634f45c7887b033e286419e800b0c7e394c51382fd0c960a740348fe1036a40347b6804904de0c343518dc7017a007c5ca807b00e22e245798ad9171e21ec5ce889109e62e4a00fcfbf00da007c1128147037e0bec0318497111238a44c48f430a9a3d6c7a886511dce295c1ff8f651e6e277c23240bd84a208840df80630d42052a024cb9500f601c45c48af31e5e3bc42b18d51179600fc39e8ddb1bc628944d58ad912b6257c5dd8d3d171e21ec0cf8a19067a002c31f8e53144e0bf4325829d00d23f8419681b5201a3db451780bf172a2e2456c81b511a2130c2078af31726224443d8b9d141205f40b0818d08520c4c1bc804906ce196c27186fb16a200cc13380bc817f3efc05f835f092e3b7477288db1e6e2d5c51e8fac817f376c036cfbf1fc2158c778800b1aa22f2c6f18a25135618fc7978e53033e286419e8a2705fa192c14e8d51179626ac50c833d144e1bdc797835f092e3b740758ee5034901a65ca8b8915e62e4c56c889110f62e742798b98805f2e2443d8b9d173210a42ab84e7031a06d45798b930b322eec1bc8b17013201b4034802f0ff101c65cd8b95038200fc0da8b8f063e01ec5ca80710a322e7404580bf164a1ff4277877104c610142bf8af708220c6c051820b066a02645dd88d1098e07ac0f380f50ce627520e0c9f5172506b60f581e701e902fe01f807b171e01c45ca8519173a022c05f8fbf13ea3cbc77885631ca62eec69e86370e7a376c6f18a250fee192c14e8be7144e292c4688bdd1fc222d4502900d036a0c7c7b6857b033e0d7c24b81ad074a15e41ad80eb052e06920d6c03f171e2e540388519173a394c03d8bbb1a7a18dc39e8ddb1bc628945f38a2713ea3cbc52588d117ba067c1af8497011602fc7df8ef10ac61fdc325829d1fc240340da831f1eda28bc2a286f701d63cdc14b88da834b236c79b419f8ace22bc6e3815d8d4610b455840eb8ca603aa096c83d16c503ae7a98b53118e182452487b8817f2e5428c8b9d063e2a4c2148272817b23444ea889d13e20a6421386fb0a7207f406080bf156a01dc2124071807e2e5403d8b8f173227d4549831f00d323445028b9909ce06340da82d50af627545ce889113e2155c214837500d22c5c05e809900e20f6206cc4ef036a15bc3ed86fb16520efa03dcddb007e1cf45ca8b6916de2e745cd81b500f6371c144880901b2292c5c78e53025a2e246a88a0914c228641af8be70fee2d7c32380eb09de1e6c0ae894513ce238449e8a7113060efa0aecb69173a2e6c01f8ddb00f6371c03280d9065a2e3c0968b9516de394c144873d1aa229841af880917ce28645af87f70c8e03ac5928edd1dca2ec4236819f08523efc0da879b1f5a3f848068f6d1e5e0b840ae900d021e213c50d8f431ea105765ca88b511a22e6c2778b89141200fc0da8fe10e7a057457086d7000a0d641498221124e0e6c0e0415d91a20cb47a1815c833f2da45ce8b9b036a2dbc3cd8fad09de2e245ca8e531fc2403439e88d117f613244b584d109b204fc2ab85510aaa3efc0a78f430196057676e8ee517622e245048e291aa23db4797860b05c215347a88d3d143627bc7ad884f0aa62624365858c81d72e540328b8914122e6c0da8fe116d22e745b78f6d1de2158c4fa88d1116a1cc479786bf1512297476e8ee511b63cdc0ae841d01d505765c9900d16de20b4380412d972a00fc5b78b69173a2e3c5cd812d04c6054421a85f11726251449b412d972a00fc5b78b69173a2e3c729807b1b8e20241448be7144e1fdc18f80d900ca2e6c0da8fe1201a3db450289f511a222d41b38f2f0d7e24bc2a2884f025a10a420e8f430b6d04b618f8b9b036a2e5450288d1116a1afc2a28367125e213c5c98fe116d22e745b78b7109923b7426a8fad025a00cc0ae83b3063619fc33c415d8a7e2c7a096cf2f1b8e202414485631de240347a1812c82a300fc5cd81b509de2ddc0458af5172504fe5b78b6915ea217a075c4d50991) (ReplayFast.packedGroup 6 0x2e7429c841d163e2e5446880c106a227544f881a48183007c5c98b9b00a62e3c5c4831f172e2e7429c841d163e2e544688bdd140a022c15688490182083c15781fd02e61672157c8d1140a22d4107874703fa27540c38427173e00fa156c8d117262e5c54c8351013a209c4eb41b9944e164a0d8c72d145103767d78b971e9a096c46382af13363ecc33188b303f23d6c17889bd03da24fc44040c1855a274a044c8c7057901de5ca805317122e7400f8b97173610745c98849171e01dc44883b30112093c33f8a930e7e06c441b40898d3e2dbc5ca8a050af501de5ce8b8f0aae2e245c9808b1736007c5cb841d00a614e45a889c7049e09940448b97153212fc257807681132c7c41e818d063e2e5450288b511a22f7401f80dd15262a4404481fd00c6091c00083cd06b21a8c1038a7f0dfd02260c6831f09ce2e5c4128a930f9e10940fe847d16ba03041a8835d011106c63c6858a81bb20dc3c6866c81af07b4080407786a2119c33e405397122e7400f8b97173610745c98539172a2e6427380530e8a1d1c283873f05de2e3c18f818d0aae0ba44128a93084a28141fb809900ee0ecc18d867f0b3a0ac422283d080ef2e4c5ce853916a2035c03b40879e6e0bda038c717053a231c329899b0c1209cc173405397322e245ce801f172e2e6c5c98849171e021c03881b103721e9c17f80531712029409280cd1459014e0dc806100e22e64273818d083a155c23c831f01ba105c029893b028a05cc2ce831a85ff2e745cc841d0a722d4458f89a0810f2e6c5ce8b8917262e3c045831107662a647a18891172a2814778801f172e2e64273841d05d20dd445b85571ca612c47e08d53179604d47b688491e5e3ebc2d088d10ac634f417f89db1356081476e82f90c960a747f080870fc60c0c3288dc5117a04ec32f833d03f2289c2c98717118e266c7ec842f03da0bc45b78100810f2e64273818d08f20c7c42c808700aa12ac10f88ed11de2c32188c01f172e2e3c2978b988607135427b89d285ef094c7a688bd04b60bda17fc25f017e371469e81b509aa13dc58940bf84be1cb405f42f78cbe231c4fd41418ca21c5c45e814085cf07e47ec82cd85e210bc0f642bd92ce0abe7d78b9704ce1d6421781ed05e2045e08b82998cc609cc2588fbe852f3ecc13342959de2158c325411b8a923d8c08d428d8cd63f5a141c2ff0cc109ce437866084cf21bc7e5425b9ea63d9a129cf510ca9088e7a88f66844318f432042058c2218fa005c00b0c7d07e6806862883df403431a41eda01a172a0f4cb691739036e06d8b9a83c32da45da40978046025a0e7c1b50f7907164aa8b96838310745be41a590162e4a0cfc1030b59054e1d4836482a31d045c8410b92ba24ca084c109021505362b4825a827f0c4409dc2eb0c1d04a616b83f081d7354c6e2825f1a7a0f2204bc01b060a05c404b824d0a7627f206ecb9909ea114a06cc2cd10b502f65c58b930a722dcc182880b013a05c405e828281af0d4433f40bf838a289205ec353072d024e14e865280e32e64218836080cb01643b6404b9dba148a024ca150799001e0038402807f0d9c2da8924805f06d418f804a803f2e6c00f8b95005e065c024807b172a007c017804900ca2e3c525819717120c7c030803f128a279c3ed831900e2081a01fcb95007e007c0178197149614645ce8b8f009201945c480930ee210d421b84110be208445c98207128a1f6a049c093172a007c017804900ca2e3c01f8519173a02f45ca8519173a10a45258b3d113e25144f3812901b102f65c48771067610a418f82731725024e5c9808b00d2024c4af8a050af5024e5ca8a4b032e05f4357820701da0c342c889d510c21dcc3c688690f0e1e3c4f186970d7a23d447788f30bf62ea40fd8b390682053425e820c80f72f945e7407194660482034c4ef084e15fc3264065949620dc4688bdd0a9501265c78b95005e292c00f81970a322e7401f81b502fa2d9c5b78065106e1e6c02480711412219c0348513057a18cc07686bd0126108c3c8807b14b5024e5ca803f005e14645ce8b8f00d2007c0cb806500e22824289863316de2bc45c980ed10ce0fbc0da883700922fec4b5890b116a2f4c54f835880f71c4c47a85a880d301c45ca801f005e019441b8b8f032e14645ce803f00d21dc421a8437082217c41088af1172501c65ca801f005e019441b8b8f032e14645ce803f17121dc40308069086a10dc20885f1107608445c98831128a181c5554069972a007c0178065106e13bc5b78b8f0a322e7401f81b502a20464132860280932dbc21484c10aae25ac09f402f803e00fc5ca802f171e01240348ad912b6257c5224069807e00bc5c78069171e2e2418f802f00c200fc0248b99031a139c5ca8b9d0f962cbc4ae8349082e02940b1812080d32e64273818d036a2e2457e8221063e01843b8842912222d641b08417014e19fc0528af70242180c1c8896280932e6427381b5172a2da45b78b9d0f7a13042de80dd085223745c982e9167a227c4a289e70d76054a017c8d1172a281400f802f17ba0b542df8b9d171e2e6421484e706ea0c3445b878d0f1e0f32017cb9513ea2e4c5cc8b69105a2e3a00fcb9b11a22e5403d807117122bcc797803f171e21ec5ce8ad912b6257c024826f061a1a8c5e4801f1dba394c6a88bcb0e7a))) (q (q (ReplayFast.packedGroup 6 0x11dc5a288e50f6e0daa019cd510c1a02fc31289ab067a081401985d10946165c17e82950b260a741298717117a231c13981f900d63f644cd8fbf16e61a7a019c82d173100162b188d1000210b47788b9514122e7400f8b97173610745c985391e5e3ebc5c785a11a7a18dc01f8891076a0ecc5fc8a991fc21384002824f1ca625d434f853107ba1e145cc8fbf061615543f384770e4a376c76e82310b3e28a417c8be70c96289c14e859300da159c6e284d5029a2e8c0a7804901ba1832002c001172a007c5cb8b93173a14e45cd841d085a23445c7803f11223f8450483b713c622745b083b507662a643c98bf90b4234f44248faf13d6376c034807f116a001427384691f7e24b401988b50e4a0304051403380660d5c0bc8043006e0e0a019c2311dba167c31b85631de23cbc6e282eb0ace2f9c322864b053a110c2c98e5300d900165cd8b9d003e2e5c20e800111a22e545048b930a7210b45c7803f11222fe41da83b315320e8c002803309ad00167978b9b173a007c5cb841d000223445ca8a09172614e42168b8f007e22445fc83b507662a647b685a11a7a227442489eb00d2354403f8edd1bb618dc26484d51b8a0bac5f3856705ae3f847d780b51de2158c76e8ddb0b3e18dc6e282eb17ce1914325829d1e8623445048bf9109209bc410837901060afc7df8005011102d605182310886164c05a882d1f7d03763598d508183218c0fd40b59e5e3bc42b1859f0c6e0bac5f386450c960a742b3806d1ca5028e3188371032a074a036c231127e0d7c036407f905a2e62034cb9d00022e4c5ca8a09003e2e5c29c8b9b083a10b44688b8f007e22445fc83b300a22e6445a80690d7e1acc23b830b09f501a65c98b9d083a2e5429c842d11a200fc1d98a0911222fe40288b99076a2a641db88490992135416b80a300b6267c33f859d00fe242c0348834814721245c981bf00d22dcc485406d9dca236c10a4069916a282446885d108ee1c94359837d06ce1c243dd88ef0b5d014e45a88d11412218c35a88e5168a11da028cb9d15262af201fcb1f0b4d00065c4803f00c22e6c2778b9d003e2e5c20e8b930a7221245ca8b8f01160c7c0608001013202940928121019a181c2bd889112be256c4e386a3156201b435288d70f1a27542be872b104d000607081170f921f1c12780dd003e2e5c5c98849173a2e6c5c4803f171e022c0608053083a14e44e3849d069e15a4185855100a21cfc034800100da1e342c34069803e2e5c20e80690e7e1f243e38b89063e01842778849172a028c0c38ae70b39028e5c4857f03fa20ec05a84c7041e197426782ef116217f2028cb89063e01842778b930afa020c202828b0afe0a8c05a812107f201cc0288001014608ba028c83b00a22e2418f846f09322d1a08bc0e1003e2e5c5c98849173a2e6c5c4803f171e022c0608581003e2e5c5c98b9d0a722e6c01f84ef171201845c7831f01ba10744e3856d1092022c0608b950afa020c202857f016a01a42638051000223445ee812c81c32e745c98891003e2e5c4248b9b171200fc5c7808b01822e54502857a80a315fc5c98b97107607f40a28051008e082c1a9885b01aa0f941ef84570ebe05cc119896081bb007c5cb8b9310922e745cd8b89007e2e3c04580c1083a14e45ca81cd038e2d2454c831b133e15fc0008351095e028c48a80dd17362d2442481b5003e2e4c5cb8b9d17122e3c0458a9906a2107429c81cd038e267c257845502e624ec48a803f063615fc05183350cfa0004060831f00c213bc11b8117049e1f241a7806d0eea1cbc151846f024203841c441179692179a06ec20b0132209c55888d713a9030618f806109de10740f08069002e071c0c382630b3a087c39f8ae280ef099c3ac842f03da045c080406b96de3f84166403f97362e745c48b93171e03041d98b95140a2244029801f172e1074468803f00aa274c5c98b6f12160e9c1f68732807f2e5450280c111a200fc449405597120c7c132867f1076016c035403f9aa62f2c5c48135172a2e3c5cd801f172e168469e80bf135603044488a0511a22e745c9808b07662a647a183f7063e01dc7df8053083a3db47978b6f1fc201541e08353007e04bc06e8dc506ae05e401b87f880ab2e6c5ce801f172e014c5ca88b5140a2e245c98b8f0182234444889db16de3b747f08d53179604d42d08d3d017e26ac10285631e8601dc7df8ef11eda2124797818100aa13546e2813b067a1914325829d0111015602a812f01160ecc54c831f172e107429c8455068e05cc35f8469126223bc476855f12c2120411b821d00f2061c00c831a83032e6c5ce801f172e014c5ca8a0517122e4c5c7808b01820ecc54c88d111222dbc76e8fe11aa62f2c09a85a11a7a02fc4d582050ac63d0c18f80771f7e3bc47b68f2f1f5e27a40c084d51b8a04ec19e82ad0c8a192c14e8651117a197c0fc82f103da10bc7ec899b118e1c5c2c98a271ca506065ca8a0517260fdc5ce801f172e2e6c20e8539122a117410580d50fc9037677885631aa62f2c1028edd1ca60be4325829d1a7a04ec19e8088807f22d45ce8b93041609440c0803f06b21c945b9890a81133b747d78e53144e164c12988bd055e3b9446d8f3701ba3d347ac825b01110abe09d83b0855b22d437b884f030224bc01f40c1803e2e4c5cd8b8f172e) (ReplayFast.packedGroup 6 0x8e0118b9313ea2e52011cb8f01323f845c88069170e14fc5ca812d1f5a008c4fa8f2e8047354c5c481d91ca604947098d3b0c6e2e1c011896d1c5203947188dc71c36214404f8bab017e129413d8a211bb60e5c39f812313fd008e7a18b951aa62e240ec8d3b0c6e384c06c8edd1ca60be40928b99065a3efc7b68287170e3b9471486e9144e15741708bb1053a05040118087132e1f7c30b8a831b8e1834428809f1bb609ec39f8123056a173a096cb9b0b422e52091c79f132102665c88b95170e27bc5b4843a80d301a44458b95170e2eea034cb870246049404c8b9300d214fc5858a6480d32e545cc8b8b172204945658a4b00d102665c38099171501a65c583cb170e27bc42888d1176e04b40ad86a280472e641968fbf1dba156c12181c904a6050445e857300463cbc0344123824a2e2c5658b91170e2e2c2e389ef16d206f442888d1025a048c351413d85e600aa038c2e100e104e6060852f16de2272096cb871716171c0d54125970e23440928b13172904965c3812511a22e5c4458b9b025a18ac5ca412d970e2e4c5858979171d04965c38b9101562e52090c5f30055045e7098dc5027e29ec4b640ef887e2e1a072ce131aa6097c70d8e3108b225b2070cb370f3500164458faf1fc200147b6896681bb2e3c71481d9014a187206cc287040903260638b8e818b02944cb40c3896a13c45d440c189762e7205ec56314b902966ec80a5171902d669d8acd170d008e5cc8fbf0045029e39f8150814b2e2c6e283cf17c5028e23a8f368133227c5658492812f2dbc40c4089970e214439f85c7159605ec07781d50eba2642043ca21094e213a039cb8f00e607743d7813e80ff09cc331832d1f8101de25888ba80e70cc45c7406d8c6e2fca035ca870ff501a679b88c71e9a088a02ac1b105d5014e514888480a325744488b508093228c2ba402393360cb4011403f8472140a017c3df07ca2e9a011c65f05cd007e7978b9311662ccc7ac8f5b0fc618e41f38beb07fd00167d78077172d000600089f51729000600f8b97172a00045cd81c1083a1782000c0011716007c5cb8b95000a2e3c0118b9b036a135427782a1007e025c5cd8001171606d400284ef1726007c5cb84d5054200cc5748b95004628245c7853911262b64017895f12b6082c59286af09d100fe2ca8b9c80472e3c0008b8b1726007c5cb8005172a2e245cd81b509aa13bc3b880330542008c5c4831f00c202940908163173a109c01f40238092008c5ce8b06809300140008b8b173606d400f8b9715d22e3c0538b8909de0c7c0308af9030e15fc537403f8a722e2404c8125019a20ec4ea831b06a2209a011cb97172614e45c58023005e059c18d403396de1b82017cb93172e0d4c06c4005972a00bc00288d10b290016797801f172e2e4c0008b8b11a200145ca802f14d62e6c5ce8b8f00662f247298dc710120a244d5873d1bb614e45028893138e031469e856714320cf45138295053a15b44ea875b12b63db40a6868f036a2ba47f088b51f5e130c4f68049172a007c5cb8b9300022e2c4688b9b13aa27b40028a050ba2130c7978a6b173a2f247298dc710120a244d5873d1bb6031469e856714320cf45138295053a27c44498f6d0a721a3c7f088b51f5e24b476e8593007e2e745ca8b9311a2281444984f2807f3efc01f8931173a2e2c2af80bc807f354401f8863108a1b7c5df82fb069e3b941858f43051e236c25c808680930d9c401846900c6177c56a81bf12ea089433d859311ca00fc12b8fbf00e62d4418980e507c206641428099019100fe24188b90ca622f432f81f9020207b42178fd91336231c7a18716806700045c58b9b173a2e3c5c9801f172e06d45b7879d06ad00be4688b95140a00bc5b4895d13a500be0008b89003e2e5c5c98b8b173606d45ce8b8f084e022c5bc4005803e2e5c5cc8005082a2e6a002cb95000a28245cc80011716007c5cb802f12ba2e6c27381b509aa0d1a017cb9d172a00145048b9900022e2c5c9801f172e00bc02282251736139c0da84d509ee08045c7818d068e22445a8824f13821a0c10d402f80022e2c00f8b9317322e740128b970a722e540028a091736139c0da84d5029a13dc1678099098e073c1a388dd0ada22444ea89f1015a0f840cd8171040500165cc801f172e001420a8b9a8043008413f4005800a2e645cd8b9512ba28142738001171606d400f8b9709aa0d1a002cb9d173200045c58b9b036a007c5cb84d51726139c5ca8a05004a2e2446884c7171e06342ab802f018621641818055027900060008b9516d228144ae88d113a500065ca8001141200145b7857b12be256c0ae4005971e2e6c0028b9500022e7400f8b97083a2e4c4bc889115b210840f04005972a00045048b9d003e2e5c5cd841d1eda2e4c29c88491e5e3ebc21688d1000a006c3f18139171e168401f8d3d1122227431b8bf91e863f840198a6b13d62e64127869e8067376c0198001172a007c5cb8b93173a14e45cd841d085a234400287e3171e00fc4488fe114120edc4f1889d16ce2d841da83b315322fe42d08d3d048e006c7b68faf1bb601445cc8fbf0ba222d402984a30092167c76e8f430c6e158c7788f2f09aa37141758be70c8a192c14e8651117a197c0fc806b1fb2266c46387170b2620aa024cba30092200c4d686b30d4e)) (q (ReplayFast.packedGroup 6 0x18cc338421b820e080a100c89b073904b67148b8f025a0cc20ffcb8b0b8a1e8c37e8200838329840e0416f972e13540b881ff0e6904a65cb8b8b0e7e160c2e785c50f4605bc28484850251085e55c8344840308045c54215940a23444f3894513b902666a989d11bb22e3445780990f5e16ea109c8e115e1083e1078b9a84232e2450786b8841f13945bb420385de050c33842018b8a2baa0fcc89104d107ce59e89e7113e187a0f7c1070ce1078603689d11a7a243c6a9412d93a237645c68b8b1b8a0f3c53085ba815335446e28a61024e35445c48575015204b200fc5631e5e284c00f40539b8a20245c5871703323d647ad87e30ea226f4118805283bb08b410541d582f6061c03b873883a73d3412d88c7062a22cc141893901ad073e4cd817a80ef01dc7d7400b838e002a0e4ca870015071e02a8a8683830dec1988bd905c506fe7a1812483331c5c025857303310496092804b1e9a2db20dec26b0c7211c43e1884f0cd10026503800883732814324419b9de2285c0cd41b197e21452051cef1014506ae2588fbf0e71067e4cd866302ba04040f6817b030e3f4c3a184730e7105960b283ae81af05ec0bf80d68337158c0db41999e5e28420cacfd5030105567a1815480e7384c03940558c6e0154036418d93a22f2c25241899fb607ba0c3cfdb158106067ed854282ff3f640f7417b9fb22b020bccfb51f89059e7738bb082bb3f840fc415b9512094a0aac62704a5054614e8252829f2a24328413b82760cf20a5ca19067905262448f38824b288c79c40c381862e2a039c12500e503960728b98815702ac2d04145878a26a20a0cb4b1639008600d8020826f13845cd412d95061f7a083c107033d049605a862482270bf414a410d911e0a52081c2ef01df28144cc89d281b313cc5cd40bf9bda37bc11f8244816b02fc03640b183e6102a01ccb6f1775008e5ca8b871722008c01c8b9d049a2e3a011cb871722008c5ce80391729026609d8e3081130d64187407191662cfc034402381de222c5c8802316d22e6c5ca8b8713ea2e4c5858398804701c45c38023172203bc4458b97172a149c5b48b9b01122e3c40980e5173102260778b9116d22e1c4f78b9700462e54293888b01120c9c29f8524811334ec31b8b8d1bb601544d5820500462e1c5cb8b91109603bc5cd813716ce2d845b489ef172a01c438787431f5a043c4458edd084610a45cc8fbf01622a8c09285f91e5e2ce47b680d91eda008c0388b970e1e108c5c880ef173610a45cc8aa30bf22e1c0878b95024a3cbc5c6884b026e3f845b48fad111613bc5c78f4302062e645518b8d0616043476e8b8d17320c2c5258aa31f7e2e1c4f7874308b2043c368809909b6213c0448061063e0a2c0c7847e811334ec31b8b8d1bb601544d5820517ce19147148d51016a02242cb8216821b2e24030831f0516063c23f41039616146a06ccef10ac623445028327116a0d9c28d86bf08160c2c366846b171e2f9c4128f430c8a213c325829d028102265c68d3b0c6e376c02a80b5170e2e243688d510c4a38c4729896c80e32e44077888b00462e1c5b48b9b00e22e540448b0b073102265c389ef10962e4c310854f128a05245c5871b055101c65cb8b9502a201c45c3802317222e640cb808902060d2a044cb99032e292c162407180462e445c389ef172e03bc5b38b6102a22e640a28b95171a02c40a58023170e2e5c5c8884b01de2e6c5c6813711162e540a88b8f173227bc27780891a7618dc5c68ddb00aa26ac102802301de222c5c88f6d172a05445cb8b99065a3efc5c38fad1fc22da44f7884b1dba043408984ad02f6160c29685411aa62e2c6e38f2f0c1a1cf409d833d0886394c322855d1e860bec038408981b223445c880ef173610dc5c68b87004605440588b97109604dc4458b95171e27bc5b38b61173205142938b69011208340a78381063604b418584dc825b2e5c2118b9911562e345cd84ef117e11ac266839b05562b3c1458989063e222206ccafb071a2374044820d11362ee410986d314621a545c580d9042204b45c4414b8296234450288b50bae06540c486e50dc61aa44724151970e2c2c0118b9101de2da44458b97170e2e54293853f14c9053e5cb813709de0a4a0a0cfe11ca606e40a04145865e2e1a09fc433065104b6277861a824b2e5c59e8b97128a227c19f817e82470fac2c140ef970e2eec5ca40e595be22d44e1871f0846242c59a408981122e1a06cca4b05de19c44ba85b881332e1c5c58ba10c2a03ba044c5c302aa1b0c47f40878fc22e2a011cb870046222c5dd8b9480ef01dc7d640698cce2caa025ca4704b5008e0118b9313ea2e52011c02317222e1c4f7804b0a7e2c2c532404b96d20b644ae8b9480472e544fa8d3b0c6e384c06c8edd1ca60be414386e9144e15747148023171e076404c8fe1024a2e641968fbf17222e1c797812d053a2e547d6808700962e6c0348b911fc202647298b8f03b2008c7148d3b0c6e384c14386e9144e3cbc5c98b951e862e1c0968fad010e06d406c8edd05f2157414e853f024a2e641968fbf13de3db42778b0b081e22d446884dd163e28d418580e502820b844b68e310112386a025c6eb0b26376c10a8055110a012a044c2eb00aa371c0448dda81cb160c4278aa30eca136a043cb99170e2e3429b83730695) (ReplayFast.packedGroup 6 0x21c7a180ed1c521d8409a8e5317323f0459884b11026173c1308b5b078609fc0758b9100022e346ec8a851ca62e2c6e28809079e28a40358a270c8e1cfc13f8849078603e40b3814f01323cbc4f3823881333db452e81d31dba06c2043cf4301da394c5c58dc510120f3c514806b144e2e44424873f150a1d845cb848b010e041c2e28d3d0ce20bbc2c1856717323f040e585570852204c323818516b609841e180f902ce053c04c8b9717161cfc56583ad0e2205f442489e703e62cf44ed811f042e080204ccf2f1eda3eb445e8a5d01ae3b740d84067972200045c68b8b0e7e21242c587c70f9203b404c8a051e862e440008b8d17161cfc424858b0f8e1f24076876100ce00240dc8adf116a0bbc4df84ab13b62d1449588ef11da27b425b4067972200045c68b8b0e7e21242c58f6d0f8e1f240338faf13ea3cbc6ec859f1ca6371440483cf145201ac5138113172e02ac69e85670396125c0a888bd083a1f2c3b08b9902521c5c463825a81332e4c4f3823880cf28140768b8b10921cfc083871105de081c4ed88ad173e12aa012cb95004a2e4c4fa405785a6268c52e4025972a3d0c4fa8161172e10740128b911e5e030c3b8805716b6038202bc0251e5e030c3b88161172e022c11b8b9100022e34433826f00ae3efc033819480af394c5c88001171a37644338d5313a201ac5138f2f18a2009413f8d3d018604d47148099129e058476e82e117961fdc3238b971f5e3db4045826f03f608dc0338057160222f438b88c713360a640ae810103da05ec4688b9100022e3411b8adf140a22d451f80c302c22e5c0a6802504de07ec24d84a3008a0c141268171013a220c2b083f3057103865b4828a80af2e5c1e28bad09aa05343b8841d172200045c688d115be281445a8a3f109e015c097804510e601e41c3838f0716131c0dd86ad06360d443324067972e13543b88539083a2e440008b8d166e2d2c4ae80e100ce058c356857f08720c6c1a8867d0e2a132c2cd816d0a7a21041b1839f092a1dac0ef40c382c22e5c29c841d1f5e009404582371ca62e440008b8d1bb2219c6a989d100d6289c5e587f7025a191c0618b5b16d22c7c1d982510485030e7b68faf172200045c688671aa62f2c72989d10fee37640358a27025a191c628886110d21d845c5884901862c0445e8b9704fe25bc07c821b1f7e12c476e82e1036207fa128cfbf050a204a121cb91000237645c687611eda086c05580f883ff1c5c7a6824281872e2c7ac8f5b0b0626cc4dd81ff0b8a2b44061421b82ce2e440008b8d0ac6234456f8a05116a0a940ad8a3f117a160c38b88c713360a640ae810103da061c39c88b31e9a3b740d841619e8605844fa8f2e82c32e440b08b5b046e00045c681970a3200947b6808b1ca637644338d5313a201ac5138bcb0fee21a4430813504361dc413584111f7e0a2c7d68093172200045c68e2910ce095404c82511a790956729894e84372e445c6819718a22e2c3b0821b15960eb43b7825684a30f1c1a540938c8e2e440be8519065a00045c688d115be281445a8a3f1dba024c56f8f591eb6120c2c189b313762a74561892d1681024e1708092847b2e440008b8d1eb23d6c3f18bad078a120c4d989b7137a26ec12a8ad7153a2b0c3d8820d102e2e9c42782510f5208f402b804505050a2e033899e84af2344502835917a505865c88001171a31440b0823683f715b42758aec832b06541d9831b0d5a106a0b0cb9100022e340cb88d1140a275c5ee85770ce100960128b94816323444f18a00804b00944fa8b92804b2e440008b8d046e218456f88b5106e1e0c4688a05095624ac496802502c22e5c43480b11eda158c7298dd910ce354c4e8806b144e3bc43b78def015634f4457835f0e62167c0898f4313ea3cbc24b815b0a7210747df81fb13b6224458f89d483f724b449585631de227b445c84831dba094a058c8b5140a2b7c5c88b6912de2574199843d109a02c20b0c17d03f6251a012cb9100022e344308869046e2b7c41b878311a2281445a84ab125624b40b08b9708520a2c12b802515de0a3c19a80cd008602ac18280fe851f2e440008b8d046e0594145425793ea2e4a0b0c16102fa143c12b428b91a2281445a84ab125a24ac41b876f03722b7c4308c5117161d84424893b0e060bbc1ed81fb16c227b416c4237846e2e52142c2650cfe00a4107428380f20eac2fd427f97222c4c1fa88d715a509ae2728429102625ac5b8419596a22fb420c867e82ff05fc39c8194846f27d45c88b99172608dc5b4882c846f22745cc84f3172501fe331823700fd099e19283fa846705fc0cac1950465094e17087510e2e28444638f4d04a5096e5cc8fc109620912129c8b304a5024e0498717048d08de0ae8077046d095e0fd877c8487231c4598242845b26bc4638315045a01dc0e94243852e090a004cb670011094e18a893904870a0c1214247917a231c122c65f1336090e0ae8236847328144a289da80e301c45ca423782f608ce0f6810185e22d6c080422f852e0a640ae82f103da05ec0c38fd108c61ce2116c717118e01fc7a68563142108967a68b5b03a60cb4002419f83721a543d540d79e862e547d68b9700963d34463807f833e266c7e8807f01ad088e76e81b082471c5c0918198843f2e2c56287a50b61074645381d0843b)))) (q (q (q (ReplayFast.packedGroup 6 0x2e540198b5b00f500ce5ca8b9100022e34433897907ba204c019889106162e647df80c2804b2e440038021004a2e543e38b89042500965ca8b9100421f1c0038b8900022e340128b5b00f500960038b8914122e4c5c88b9700421f1c3e487cb049e00045c68813173219c43a6840d0a1617740bb8b8d15be148412b402180422e544a28a5880432e440008007171a2e2443386c11716002c5c98021083a00940198b5b17ca25945e78b9480671b840e1828a804b10745c88867166e20cc209402197222e5c5c98001000e002c5ca8b8d17222e2443386c1171623441638633004200945ad826b17322b7c04388b50e9a294a012cbe512ca040a010cb9116d2013c593400b800e2e2400588d101962e52005cb93000e2e245c88001171a178c50788d110ce2e540c18b990aae10a4005824f0f96314c1ee86a517ee256c27e400b972200040038b89171a2e540c18b9917260b1c319800b16d220b2005cbe512ca040a003cb95000e2e4c4fa4007940a2e440008b8d000e1d2c3a6874f0016022c0338771082200845cb803305de15ea010ca0511a22e440008b8d000e1d2c3a682ef0116019c0058771082200842bd8b5b0a3209ac338814315be22d451f8687049a22d456f83dd01ca0d0c3bd82568043019c0058b9100022e34003874b0e9a0bbc3a78b99004209ac5ad8a050af500863b8808b173213942ab8411029a2e440008b8d166e2da437a82670e2a0ca409f84c911a225ac435818b02be07d40f181f102661eb423c8393070a01e441f88fd0415002e5c88001171a001c39f8dc70e961d34177874f1eda3d0c033814d026a37647298ef10ac6234450289f507ee07844ed8f2f150e07244f689ef1a7a00843758009106e22d46a980630ed2176c255813b1bde24b449888e706d2289c17d803d1dba164c089875102a228440cc8f4d118e0c5400580250ada00140a2884f04822a3a012cb9709aa14e420e8faf12f213241d9822f11663d6442783bd07760114596879680432e440008b8d000e1d2c3a682ef11a228145fc8b9111a22c1c5cc824d1025002e41b85db0ed21dec50288d10e961d34177819f0286026434d400780ce022c0128b9100022e3406b8771082203845ad8b69051609ac5cb8b99032e292c003884b0b161f241624007940a2e44000806701ae03845ad8b6904d62e643b8808b08220a2c5cb8a4b171a065c7df8fad16ce2d847b68f43029a002c12787c912ea0f7401085550aa23cbc05f8e531722000469e806d1bb201ac51386370fee0cb42688edd0aba001c58088bd0cbe057408081ed02f6266c463871705c2024c6e3856706be37b411f81e70f3202740f58560817f04640dd86d880172e4403380d701c22d6c5b487710116104406d80251722000403380d701c22d6c5b4826b1732002c09a808b029a3d0c7b6877108222d9c1458b971f5a3efc2c58845171a1b046e381bb02322bec13283dd0aaa15442688817017e011c46b830701d6224429f89c681d71e4c04e8560817f235c5c88001171a05d447c8d531e5e02fa06dc31b0a7e271a049cb91000201b46ec8b8d039616144574007975a001c11e4021928a2aaa005cb9101c2019c06b8b5b16d21dc4045841101d6002c5e88b9100ce035c0708b5b16d209ac5cc8001171a1dc4045841105162e5c0cb82ef0ce200943608dc70b1621147df8fad16ce3db47a1814d026a09940dd83dd023215542a88a591e5e03b405f400b80ce035c0708b5b17222da40008b8d0ee2022c20880250b160c1c360800b11ba166c5b884df09d6008404587710822053413281bb07ba04642a8881701fe07d40f585c9031e0a7c151829102ae04ac19c83f901b5008618d853f138d002e5c8806701ae03845ad8b6904d62e640008b8d0ee2022c208828b172e065c17782031a7a376401286c11b8e159c00581c700da394c4ed8793004214040a58a2705fa279c7978b91004a162c422806701ae03845ad8b6904d63efc5cc8771011610441458fad172e2d9c7b68f431ca60d7c04940eb863614fc4e340bf972200046ec8d3d0016394c76e82f9038e04ec51380eb01260fcc05f82fa81db354c3f586c481d72e440008dd91a7a002c7298edd05f2071c09d8a2701260bec6f6809d03590386012830c81af00945c88001171a234450280d715be22d40758b5b16d22d84070841d12f22244076824f1026242c1ed871f034e1802076c8d1140a22d4255892b15be2e44004858b108a23945a283db0e3e2ab406085f681d7009418640e191a22e3450288b5095624ac56f81b900122e5c0cb820305de1a6c26689530e1e23b447388e516721b7206bcb911732035c5b4882c81af009418640998d0e190a043c1970ce1019e012806717262e440008b8d17161cfc424858b0f8e1f2407689e70471019e0128067172200045c68b8b0e7e21242c587c90f8e1f2c1278dd9010e026444886a512f102665c88001171a37645c5873f004a21242c5824f0f961f1c3e48067010e1074076809901ae2d6c409890b1f7e030c79789e70471035e5c88001171a2e2c39f80250619030e5c88001171a2e2c39f88490b161f1c3e481ef1f5e1d847a187cb12822e440008b8d1ca62e2c6ec8dc510120f3c514806b144e2a146a9812d0c8e090a04ccb9100022e346ec8b8b0e7e0094424858b049e1f2c3e387c900ce) (ReplayFast.packedGroup 6 0x2c2c0998d3d144e0bac0dc8b5480172e5c0118b9b083a058c07f8b931e5e039c7df8b990a76050c18588911e862e5476e8bc51f5e3db400589a316160e9c134809114ba34f446988bd0cbe05740bd899b118e1c5c0258f590fc62eb41e2809303620eec11d8b99116a0c2c5cb80231736107408183051b8a394c180853b1c262e3c01586ef0aaa159c2e7875f00c6376a005c0ff1e5e039c7df8f431dba3ebc7b6800b01262c0445e865f02ba05ec4cd88c7017a1c5a049c0ff17262e5c0118b9b083a2e540b18e53178a14ec7ac8f5b0fc60ee4469823b012611644b6409382062e5c0118b9b083a058c07f8b93076a0ecc1828dc51ca6384c0618b9700462e6c20e816301fe2e4c1da83b3172a0c146e28809171604043f48a9509ae2374713809301f21592080ce530206384c5d581b88187354c12f80c30de61fa40cc40939a7a024a005cf6d0ea2158c00540ff93ea2e52073cb9701822e3a071c11d0e16034a00dc2e1003500f646381ad0079030e0618b8a804b3ebc5cb8297053200940ae40b5837228da048cb951e86053a03fc72705e901e607380e280ef2e4c0488b9a803722f438b88c702e9005e011815b16b6001e0038e1303b238a41108b93172a2e445dd8d3d00da394c51381130ac602747a1853f1e5e3efc5cc824d1eda3bc476e859312f606ec00b80071c260764714822117262e545dd8d3d00da394c51381131e5e164c0dd8ef11dba25ec2b18f431f7e2e641268f6d026a006c19680771726022c0038e1303b238a41108b95177634f40368a2702263cbc2c981bb1de23b744bd88d10ac602745028f430a7e3efc5cc8f6d0dd616642e8889d171a376c1e980d100aa06e43a8817703561f8c4278fad003a10841a880fd03f901de6a980b503721d44508813f03563d344638fad0c121cdc03f8dc51272263400f401b9726022c0038e1303b238a41108b95177634f40368e53144e044c797859303763bc476e897b11a2158c04e8a051e8614fc7df8b99049a3db45cb8faf152e1cdc45e8dc505d606e43a8813f118e266c33180771122275c3398827120a0d4403c86eb0ba22e346ed84d70ace03f400f801b033d01e67df80071c26263400f8739030e040203bcbbb1a7a3efc7298f6d000e384c56c81b6802f2e246a881830dd6166444e8ddb01a2005c3a8813f118e182403b8f6d0c12158c5088f4d177634f4003853f1f7e09340ec8e531c263bc40c2817500fe1f8c54b8737127208ec0a38dc5023501de5cb8faf00f22a5c4cd8b8b1b8a02a40a3866305e6265c00f83ff01fe01da0dbc98d003e1ce40c3810082eb3efc5cc8b971f5a0cb40ba415b93ea2e5209fc1b70311001e0038b9103d204fc5ca414f829e056c2b982a6837b3ebc5cb8b991f8212c40ba41bb9e5e3d0c0a8413f91a204fa0dccb8f1c520b420d6c2610b9e25220c0c259010e1caa06ecb8b1b8a20245d58b8d079e37642b3837b01b905fe18389ea82f3269c22f407782f205fc0808077051a06020d5cf2f001505d632f8174833f128c01e419989ae389a0bac1cf02b9013602683d281fb2e1c06680fc800f001c0114101820205d20aec10102b9014e0298b94832f182407c8224832b07445ca40a7814e2e42048c0910045063e19281fa831306645ca40b79c2602da061cdc5018504060c481008003376c5c680011785062e6ed8b8d0002384c16f418981f207b2033c0f900cd00f607c803c80ff03e403f403381f200ca0c2c0f9045905fe07c823282fb03e412d417781f2094a005c0f90015008607c802082eb03e40c4415d81f20572002c0f9000904e607c8138818303e4060416f81f2204a0b6c0f9053505ae07c852e82d303e41a7416781f220b2020c0f90081058e07c834c82c303e44cf415f81f225e20abc0f9138d055607c86d8829703e446f414581f213720a1c0f90a5504fe16a8b9c827703e428f406780ce2e72099c809050e1ba2096cb9506161692036c63717ce1ba403682870002384a095c02b036104a60468a8c81a303441eb40fd866a082c00c80fc820f2e5c29d841d02d22e2c0dd8106809b02340264079972e000429d824d083a008c18284d500f205c443f816a820f008c5c5830502dd038e07182788207001c01140f997222e5446880f881ff158c0de40f996d20b52077cb8b10a21de2076cb891aa604d405a40d181a20692075c95d173903860d085cc817f1d6c5c440178002384c6a8818d0de602fa00acb95002a27d45c9401596b6004400a80e1173a104400b86810db230145c740e196d22e42026c3d7009a22843fa40db85de2f7407740d78dce299a069c6870eba083438f8bda816f0dec05b40cb80562fc2000c0010045030e12f8b8d1bb20f3c0e040bf88b225b205bca7b05d902662b583fe81270bac37985bb1c26024c2b3409597161354391407394221d445c48135131a354c03982fb012700046ec4091972e2e2c23d8034810f14ec048407b812a02da03cc80f01a60712035c23503b900060008b9080cf10741a6406395be2e92027c435171a104454c8b1a807b266c0bf400b94ba28440054033972e3eb43a18244804b05ec0d58186800f001c5c7402182ce29745f881b1001705540258246800f2e6c5ca802100162e443e380071712084a005c025083a2e4401087c70f96093c0058007171200045c68b931e5e)) (q (ReplayFast.packedGroup 6 0x72c3a881891422231c7a68025037a01c45358098807f2e3409b806909a6112c1e88b8f0aaa15641f182b8807b20ec2b080fd01f600b41ef813116ea0e8a01bcb97173610740118103013a002c29d806304f21cdc4ac808d02e637144048edd007a018c5cb8b9b007e2e5c0118103013a002c03189590a7609e40b987371736107444883b3076a0c6c5ca8a9900f60b5c4688b0b113a0c9c502826916b62c543f4830b006e2e54260838d0656127c23489bf11de069c2d7403f80ce2d6c01f87470e8a2e541778a050af500fe081800b004602745cb8281173614ec0b480df00ce15a42b6827902e61cdc352893b04de1dcc5c782b302d60adc148801709de054c01f81030016008c04e8b9705022e6c29d816901be019c2b68279088a06941ea879901aa01644d3403f80ca008c5cb83f30f321d7c01f406580ca2c8201ecb8d1bb22eac39f837712761e7c3d287a1007a22441da831b172a00a42e7809316b62272049c143061622745b08b6700d623441938a0513c606545d4820d137204b201ec00b0046040c04e8b970a7609e40b9873712761e7c6e288091c260a1c1028edd0ff619141e7808d05022e6c7978faf1eda019c0b48e5316b615b406f8a2705ca15746a98b8f03722984159816b16aa0b84015889901263efc00b8b951e8602445f888bd0cbe00f2035cf431b8a20240818e13050e08145d587fb0c8a2e3439f83cf1bb205cc5cb8b9b083a3cbc7d78f6d0afe0464107827108823efc0778fd11a7a159c05b855d160222f432f815d02f6266c463871701ba0b8202cc06b00b21fb2049c023172e3f4424d84450f32069203dc31b172e1074034cb951122008c04e800b161622741348b5b083e00de01b802d01ed018e1268b8e80af3b740d88af51e5d002e005824d171d014676e8b5500a23cbc02b81ba80a327d45ca400b8046394c081830500c601ec5c48d53026a002c08b80931a79002e0058ef11dba008c72981031c260c146e28809050e1fec513897b00a20ffc10282f90ac6192c7b68751033605245ca89f5037e3cbc0dd860900d2009203dc07b00c7008c7298103060a371470988d1172e2e6c20e8163172a224450289db13de34f417581b91f5e3db4011810300163bc472983051b8a20247098287040a3b7417c85630c962e543fd8a2712f6024445e89f51e5e164c7a1805107fe1d44111812500d20092028cb970046040c29d8051152e2e3a028c051018602f4049802302060c145c5830701862d6c1728e530e9237147098a8b005501460058ef10046394c08183051b8a20247098287040a3b7417c85630c9623445cb8b9b083a3ebc7b680b500a2008c081830500163bc47298dc51012384c14382051dba0be42b1864b11a22e5c5cd841d0a763ebc7b6816302862e547a18891061628144fa85cf1e5e2c0445e87fb144e164c38b88c700c605f205ac0bd02c62e547a18891140a27d42e789db1e5e27bc5808d3d117a0bac3fd8a270b261c5c4638b9513ea3cbc7a185631ca6040c7098f6d004a22cc05a8f4c81872e5c0118103060a2e2c3a4800b1ca6371470988d1173610740b18b95112228144ed89ef1a7a030c06d86eb173203045c740db9bb6159c01540c39ca60c145c587491b8a384c545802a817b01ec5c6800b17362e5c5c48b8f002e108454983af17ae2e5203dc00b11a2008c5ad88cb173601ec0038b8e81272e4401c8b9480c72e5456f8bd480a32e540118103060a2e2c1838b5b05ca2e441e78dc51ca6384c01c8a8b0055002e06d80bd0046394c08183051b8a384c76e8b9500c62e445cd8b97171e38a40ec856313c2265c0708f6d01b6024c5c98f2f00c63b740118e5302060c145c58dc500162d6c5ca80c3144e25ec5c7856314ba012c4638faf172e2e6c4048e13050e081417c855d012222f47a18f4d0ada0c04184830715b20b940288ddb1f7e039c2388a2903721d440d58005175a1282073c10300462e5c29d86ef0dee0012070cb891aa604d430b80ab1a79036e0498f2f172a018c0118b9117363b7408183051b8a394c5cb8e13171e158c508875103720bac0558d3c817b024c7b68f2f00d2008c7298103060a37144048e13050e081476e82f90186289c2ae806312f63ebc05e81bb009622f446380248187040c7098809050e1fea049cb9513e9018e031807b97222e5c09c8b8e80c7002c5cc88d100462e445cd8b5b060a37145cb8b8b178a14ec7d7889d02d20c2c03188d1172a2d6c0118b9102060c145c58307140a2f745fc895b0d46179c0d1813b00f60c8c3ec407b81f21f52031c06315be246456d89171bb604145f0809713ae3cbc69e890513da0bac2b3807b1ca6371440481031c260a1c1028edd05f21fec513855d01623efc5cc89a317162e441838f6d0e8a161c2f381b90342067423f893b036622e40c98121004101ee06d8b9480c7008c5c88b9b02062e5c29d800b16b622740b4830b173223441828b8b060e2e545028bdd116a2fe42f785f512b606a435185e70342036c09d88790fae0c5c070403d9eda048c01e400b81fe008c0818b970a76394c1828dc51012384c14382051dba0be45cd841d172a058c4488b930ff6289c2ae80e71732018c0058fd100f63f4c559814306162f1450288b508ee0e9c13487250ed6121c3f28445111a21f2031cedd02060c146e28e531c26) (ReplayFast.packedGroup 6 0x6e2004c0230012001c5cd801500222e3a001c009000e008c5cd8b95003a1bac0018015006a00445c74035972a27d45c94011820609642f8400380062e544fa8b9280072e3c1268009000e2d6c0118b9b0a7e022c0018b8b0b0a0014565873f006a2e5400e8a4b10ce001c5b38b6113de2dac07781910b8e214438281590fde08744e2869d0f4a1b3c20040039a7a000c00883b30295000e5c58585003a2e3c5cd824d000e2d6c5ca8005006a000c1158437043a242c23b4003800600745c58585000a2b2c01a800700462e54023803b0046011c0028b8b159600f444d81d703b6319c47b403d97161cfc0028acb0046011c4c78103013a14fc5c7824d000e2d9c5b08b95007a2034471811e807b011c5c5873f10ce05fc2888279108e05cc0fb848d092100ee2008633043a1a54382803f0211000e00e8b8f0012008c0458b950dd62e6c2bf81fd107600740048b9500ba3b7472981031c2637144048287040a0be436a87fb144e15745c58b8f17363d0c126800716b605bc0028acb0e7e00d44338b6716c23db401d81cd1bb20cdc2b381cb007a2e5401a8a090e2627d4001403d931e160c01e89f5172900f6797800305c22c0444d8717041a231c18a863102ea100453189b9136200f201fc80d081100f610f85fe800700744338b8b0e7e0cdc76e8e530206384c6e28809050e081417c855d171e2e6c7a1824d000e2d6c0b78fbf0a7e2e540028acb079e008c7b68f2f05c206ec01e8b1f0256012c7a688c7062a00a40ba88b300062a6a01ec00515962e6c5ca8f6d0846107455f8fad0b0622f438b88c702e900d65ca801d0dd60014525832d0012394c0038b5b00463b745cd81031c263db44488945139e257c5c98f2f0d5e14fc01a8b95003a25145c986eb0012001c0118b9b0206005412c85f1171d00d65c58dc51596035c4048b8f04561c843828287040a0764126816f163e092c0af8e290dd215fc05980ef05f23efc21a814b1f5a158c513880d1a7a20ec02e855d08121b5402381b9007600840e680c4803b2e64003801d02ce2e3a00ecb9513ea2e4a004cb8f172a2e24504800716b62e6c12680090852155c020400997120934433800716b600744688008803b2e544fa8b9280132e645c48b95000a08440728088800f394c0118103006a2e4c04e8f2f003a0c1476e8b9b172a384c7b68b8f1c52076412680c71212101c110827d1f5a05cc7a182f9057600f4513855d007e054445e80091712001c0b284f300860334448826917760e0a003c03517262e3c0118103013a007418280c7049a101c484817304fa0aec01f8fad1eda2e6c7a18f2f1dba394c7148e1303b2088417c803d144e15740a888bd00122e24223814d172a05d446380070e2e063c5d686f702a60114439812f139500265cd8f43049a2e540028f6d14122b64448895f021613cc1858b9902ea002446387171eb23d6c2e789b3130a26ec551871f0142170451887a913da186201fce53007a289c0118103006a2e4c5c7824d1e5e3b745cd8b95000a384c17081b911a22eec69e82eb01da371c56c8585179e0b944b284c3113a042c18e81a3108e214c06c830b0f6900f60818e130dd201b41438d3d10122f2c6e38d5310ce029a01ac9f5172900765c7824d17162e6c5ca8005006a21e401e889105de042c06c831d061600745cc403d91a22e5450289d2803b22d459a4003803a000c5c58b95000a040c7ac8f5b0b9e26dc4de870b0f82034c01bc30704f900d65c989f5172900a649c866303aa0572012cb0102a21bdc170878b12d9002e7788edd0ac61d4409f4005820600145c58b971736008c043800b020e00d400a8077042a2e52002c005172627d45ca4005800a27d45ca4005972200141268b8e800b2e540818b970a762e6c012803710a234f40118737013a019c5ad803d000a0d4441388d113a900160818b9717360094729803710a234f431b8e13050e081476e82f90ff6289c2ae80671e5e3ebc7b682e1037622f4014804b118e06f47a18f4d000a3d647ad87e3137a24fc139815d02f6266c7df816b171d00f66e282eb1ca6040c70981b880532e6c0818b97004a019c5ad80230e6e3714005809d0a7602344ac82811dba394c01b88511a7a3cbc70981b1007a051c01480230016040c5cb853b011a3cbc76e8b9b00ce2d6c01e81470362394c69e8e1308e223444ea8673009a20ec6a8813c80530e5c10582c9007e389c4cb80290c2e023c6a8403f9736040c5cb80670ad22d6c0058023013a14ec046873704f20a0420e8e531c260e5c10581290592389c03a80ad10ae265c22583f313aa02941618854807b241446889d4804b00945ad889c804b00941268b8e804b22745cd8b97083a008c081809d001625640aa80291dba14ec046873704f22e541da8037189e201c0128bc116ee083c035832b17320b042e7402597362e5c20e802302060274005895902aa00a4140853b028609e45ca8891140a09a401f8faf1eda00dc4288d3d0c6e040c7098287040a3b745cb80230e6e37143fd86451ca6289c2ae8f2f0b2606ec45e8891172a09a404e800b12b2158c4688b9b083a055401482810a76050c06f808d04f20ecc0128dd900d2134c22583d1114200f45c48b8f14d603045cc4025879e040c7098d3d0c6e0a1c17587fb1ca6289c2c98ef11dba3d0c5ca8f6d0ace))) (q (q (ReplayFast.packedGroup 6 0x29cc009c00f1736000c0818b2500460c142cc8a1e802335440088d51000a0cb4081800303161ba45c781d91c52384c6ed818d0de60bb400082fd0c8e005444b8b9b021e3efc0078b951e863cbc0068fad1eda004c081800303161ba45c781d91c52384c6ed818d0de60bb400082fd1dba0022009c8bd02ea231c00981030006062c3748b8f03b238a47098ddb031a1bcc176800f1e5e3b7417040138e2e213c59281271dba004c010401580060004081818b0dd22e3c0ec8e291c26376c0c686f305da0bf47df800f1e5e00347d68f6d052a004424b80150206000c0c586e9171e07647148e131bb6063437982ed00223bc43988f43001500560dd88c7117a00ca009c9971ca5004671481031c26000c6ed818d0de62e3c0ec896d1ca5003e5ca89f4801b008c0068af5173610745c9800f16b60044009825d02a9004657a8b931736000c5c68011001a0ecc26b8b8e80232e6c0078b91083a14ec58f8b8e801f003c5c88003001a2bd45cd841d17262e345c7842102c200e45ca400f8006394c57a8b93020602740068b9b0a76376c5c68e131a7a01545c78e290372108418d8b95001e022c0fe8351104e23444ea400f8206000c5c68af5173610840068b93075e3efc5cc8f43172a394c709818b1bb61fec5138edd1e5e0b84008800105f21574028841d02c207645c48d510152265c02b8f6d0096231c18a80111b8a2e2c57a8f2f0006376c0818e13032e00a47ac8f5b0fc60b744de89b704da08c403f400d971e2e4457a8b9317362e540018b8d003a017c0e684ef00320034007857f00222e2c20e8005002a027c00f8b9b083a00340078003171a073400e84ef002a040c5ca824d003215fc462853b000a27c44ea8855089e01e4011401f803e319c4f78b8716062e2450488930892131a00fcb9b083a00340078003171a073400e84ef002a23444ea401d8022371457a8b9b1726000c6ed8b911ca623445c781d9005e2e540558d3d00aa159c00e8167152602fa00ecaf50ac63bc400180011dba0be43258f2f0206384c0c587fb144e164c0dd8f430022376c7b68fbf1c5206e40298751118e0c5400f802880332e5457a8b930046007400c8269005e2e3a00cc01d173610740118027003200b40018b8d039a00ac01a84e7083e005c5c740359736000c5c681cd005a00640138023083a00ac263402f91222e6c20e853b02ae05ac00b402b95ea2e4c04e853b000a113422483d1112200ac1268b8e80572bd45cd84cf09a600142278b930206027429d8003171a0b6c05c851d01d200ac27384a916ea2e641f18141074d00ae57a8b9b1726000c015820b005e15b41d1401d95ea2e6c20e81031726008c04e8019005a000c5c681cd001e003429d800509de005400e85690ada00d444885170a1a2b645c480370076113c22684cf01720f44017851d010100ee5cd8003171a0734016841d09de131a01bc51700062e3457a8b9b09de008c5c98103013a107429d800501e209e422784c6806b2e6c0018b8d039a009c00c802d006a09345c7403580062e3457a8b9b09de2e4c0818023013a14ec002803500062e3457a8b9b09de008c5c98103013a001420e853b01e209e422784c6806b0f4c1eb80d108a2147416d820b005702bc0428218803b000c5c68b9b09de10740e6800f001a2dda00acb5b16ed0046008801d15ea040c5c9853b002a0ecc18d8a1d035e008a00ec0430045005657a8b9b09aa040c0b8841d172614ec0018b8d00460274182887f030221040bc82768023040c0b8853b002227c400a809b003a27bc008401d970e0c1440a80f4802b005400889f115ea2e6c26a841d17260d4c22f80d513de1f945c34015973613540b88003171a06d433a8209060a008a008caf517361354081817100062e340da841d172614ec011809d060a09dc43f82090022008c0818af51736000c5c681b5012a05c426a83050412089c5c9809d0a7609dc05d8259083a205403e82cb002a234457a8b930a760014193807506aa1b4c43a40159712103c1938b5b07ae13242768798802319d41a9845f134e2e5442d81f907a100262ae8b550121000e0018b90800f2e6c0858b1515b1000e5ca800313ea2e4a001c00716b62e540028003176e2c2c1e3895f05de00240038167171d00265cc8adf116a1a543908b8f0bde0c2c0a240038046040c0088305172a00244fa8f2f1dba394c70980031aa62f2c143820505f2158c778864b013a001c7b687fb144e164c0dd80150ea2284402588c7062a00740b38b8e803b040c0648174802b008c0018d3d01da040c7298e13037100465ca800913ea3cbc2b18ef10006394c0118edd171637141e7873f10f2005469e80731dba394c0818e130006354c5e58287040a0be400485631de2192c5ca89f51e5e37143fd8a270b2606ec7b6804b118e0c545c583cf151600440038167171d00467df80290056004200ac00517162b2c0778705069500461ff82dc8013001c0048167171d00265c78b99000a00245c58acb0046040c1268011021e04443e080e3006d004676e8e530206384c0018d5317960a1c10282f9001237143fd8a270aba008c003853f0ac62e2c5ca8b9900222d540488f431f7e0f3c5ad8f6d13ea23445028adf116a3cbc51f8a5d0b061c5c463831502da05d40148b0b0dde06b454580ca8023354c12f8e531c26) (ReplayFast.packedGroup 5 0xcb45c98b91171e3d0c5ca824d03b238a46ed8b8d1c261c5c463827302ba05ec14b88b31e9a028c4cb80070a65004e5cc842909ce13cc2ab83b507662a64067831f000e2e22008cb8f171a354c6a88031022a208a005cb911736003c5c98b8f09e60ed40018b8d07662a642ab824d09ce10a45ca8f591eb60f9c037831f000e2e22004c00d1f5a3db400780030002040c0c586e9171e07647148e131bb600246a9818d0de60bb417e8011052a3cbc72981b9092e06ec45e8ef10e623d0c0ba800b118d004600180010206062c3748b8f03b238a47098ddb0012354c0c686f305da0bf45c68b89063e003c5c98b9b049a13bc13180610046022c729857f1dba06e42ae801100060004081818b0dd22e3c0ec8e291c26376c0048d53031a1bcc17682fd00463b742ae800f17222e540028e530372225c7df832d1e5e00347d68b8d1eda00e469e85470041004600b801a80132e3c0018ddb001200440098b91172a281469e8d3b012e2e6c0018263001e2e4c045857f171a0184277831f02062e54502824d0a7e20645858019028a052c02781cd16060a44079827c8027015472980230206000c0c586e9144e000417e8e130372191c71486f3171a00240088061112e2e445cd8b8f04c613bc18f800f17262e543478fbf000a0cb4502824d03b214fc797800d1f5a376c7b6808b0afe005c18d814b16b616640098edd034a2e2c6e28097081e0054058802106aa2b2c69e89ed14621c144cb81e50ace012200dc00f172614fc5cd831b0295005e7a18b95001e3cbc5cd800d1f5a000c5c68f6d039a033449080831dba009437b801a8023003c0818f430006062c3748f2f001a3eb47098f6d1de2394c0088b8f1736005c0048b95140a000c6ed80551a7a20640078b930006376c02a8d3b0116040c04e8d3d04ea0a245c88b9b172a093429f8b8d000a292c565842d1616171c5db834b028a2c7c0a5895f0e0a1d140e680cd00b62c8c3b3879504f608a42598291106900460868a270372125c39881bb117a05d400588c680132e3c08181d90006062c3748e290002376c7098d51031a1bcc17682fd002200740088d51000a0cb444b8008803b0a5400e896d1ca500765ca8a051e86003c797800d1f5a3db424b81bb117a05d446387170b0623442e8400980060004081818b0dd22e3c0ec8e291c26376c0c686f305da0bf47df800f17263d0c5ca824d1e5e00347d68f6d1dba008c2ae809d1ca606e401082e10012265c45e8175118e1c5c2e7845b08c2162200cc003171a2e445ad800f17262e54126853f000a2c7c48587e9112211dc18d822b04922e2c216821c802b2e445ca889d179e)) (q (ReplayFast.packedGroup 2 0x2e445cd8103171e2e5412680031bb62e3470980090852139c2798557076a0ecc7298a99002206340dc800112ae001c5c4400197362e3c00480230016394c2ab84290002003c5c88b9b17262e3c126816f00722e52000cd3d001a3eb47b6800f00060004081818b0dd2289c17e82951e5e125c0dd88bd000a) (ReplayFast.packedGroup 1 0x2e440018b95000228142bd4001800203aa001c1e90003003c5c98b9117362e3c5ca824d00062e34009800f1726))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800a000004000000400000000000000044010000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800a000004000000400000000000000044010000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800a000004000000400000000000000044010000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 76, 86, 90, 154, 182, 205, 207, 219, 234] 0x4000800a000004000000400000000000000044010000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
