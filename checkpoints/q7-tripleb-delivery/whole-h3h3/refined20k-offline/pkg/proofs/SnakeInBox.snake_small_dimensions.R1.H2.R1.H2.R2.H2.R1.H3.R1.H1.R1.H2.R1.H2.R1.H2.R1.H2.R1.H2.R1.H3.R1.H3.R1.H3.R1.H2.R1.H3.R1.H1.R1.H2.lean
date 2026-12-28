import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19631c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da39471865)) (.fork (leaf 0x1ba2844e81d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae35469893)) (.fork (leaf 0x15224444809) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023fc78881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19a3144684d)) (.fork (leaf 0xee1d439833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1aa2644a893) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xea1942a845)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f80e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee39c71867)) (.fork (leaf 0x1822844f899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3544a855)) (.fork (leaf 0x19e27c4788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12222408809)) (.fork (leaf 0x1762d4598a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21dc39837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422644a889) (leaf 0x13583a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1f636c5d89b)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a432849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1aa34c62855)) (.fork (leaf 0x15a2744888d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x6704e)) (.fork (leaf 0x1822c457891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be3446784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622a453889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16e2644b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc4c839) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b633c658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x121892))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1d239c728a9)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1be35c63857)) (.fork (leaf 0x16224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0x1f61ec3986b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x112a23)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023846f8d1)) (.fork (leaf 0x17627c4d893) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1a233c668cb)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21a433849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239462865)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b635c69853)) (.fork (leaf 0x15623c45883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x7)) (.fork (leaf 0x1622bc568a9) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe618c29833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1da3345686d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b23544c859)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d234464889)) (.fork (leaf 0x1da1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1822844e899) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c69897)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2e45a895) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x17627c4e89b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17e2ec578ab)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf61bc3584b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3646a855)) (.fork (leaf 0x10f18d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c456891) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc2a835) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x110619268))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1da344668c5)) (.fork (leaf 0xde19c2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d239c54869)) (.fork (leaf 0x1c62cc51883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x12e25449883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2cc4b837) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233464851)) (.fork (leaf 0x2022043c861) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2fc588af) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ce394718c3)) (.fork (leaf 0x1422744d895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xb0d5a2b2)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21a433865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635469853)) (.fork (leaf 0x1922a444809) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x2023e478881)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc31833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da394668ad)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa25449815) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b435865) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1c22844f891) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15e27c4780f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee1cc33857) (leaf 0x12789e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1181f5)) (.fork (leaf 0x17a2c4568ab) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b22844c889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1de39c578a7)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xde1b435863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c718c7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x15a2744680d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7506a)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722a452889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16629451883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1a224446889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea1941a825)) (.fork (leaf 0x1ee2e45b897) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a433829) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1be2844f88f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235469895)) (.fork (leaf 0x19a2444688b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x5602c)) (.fork (leaf 0x1622bc56831) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c6388f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x10e195) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xda1ac32863)) (.fork (leaf 0x1822e45b839) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc35867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1c22844e891) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee35c698c7)) (.fork (leaf 0x11218f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2944a835) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43b859) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2c45688d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1762744d88b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1ba354668c5)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14227c4e891) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3746a895)) (.fork (leaf 0x15e27c4888f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x11620c05803)) (.fork (leaf 0x1161b1) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ea1d432855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0x13225c4a889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3446688d)) (.fork (leaf 0x1021c434851) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23a472869)) (.fork (leaf 0x16a2b4528a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16625c49883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2dc4b837) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e234466851)) (.fork (leaf 0x18622c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x110a1f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ba2844e895) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xb2d5e2ba)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 0 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c632c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea394718a5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15226444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023f478881)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3344684d)) (.fork (leaf 0xea1cc31833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23646a899)) (.fork (leaf 0x1aa2744a893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xde19c27847)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b232463889)) (.fork (leaf 0xe21b435865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ce38c63867)) (.fork (leaf 0x14227c4c821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x15222414809)) (.fork (leaf 0x1762dc598a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1dc39857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1762bc5582b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b22644a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1ea3945a8a5)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca33462845)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17e27c4b81f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea35469855)) (.fork (leaf 0x19a2b44888d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x72064)) (.fork (leaf 0x1622bc48831) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1de3446784f)) (.fork (leaf 0xf21d439855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d22a453889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b633c6584b)) (.fork (leaf 0x1de1bc35867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14e29451883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be35c4b857)) (.fork (leaf 0x14224446889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c234467851)) (.fork (leaf 0x104a07) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023846e8d9)) (.fork (leaf 0x17627c4d88b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea39462865)) (.fork (leaf 0x14227c4b88f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b2354698c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x4e01c)) (.fork (leaf 0x1622bc56891) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1b23542c855)) (.fork (leaf 0x1822e45b8a9) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10316d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x105145) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744c821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be3646b857)) (.fork (leaf 0x10d18f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1762744d893) (leaf 0x13683c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x17e2ec5b8b3)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61ac2582b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c638a7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba35462895)) (.fork (leaf 0x15e2444788b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c456831) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1d42a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x10d197) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da374688cd)) (.fork (leaf 0x1021c436869) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e23a472869)) (.fork (leaf 0x15a2a4528a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b899)) (.fork (leaf 0x1a625449883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2dc53897) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c234466851)) (.fork (leaf 0x12622c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1622bc4782f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ce39471863)) (.fork (leaf 0x1ba2744d895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xb1d5c2b6)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21a433829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x13623445883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61cc31833) (leaf 0x124818))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23646a899)) (.fork (leaf 0x1aa2744c895) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232462889)) (.fork (leaf 0x1da1b435865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844f821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1cc2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2b4558a5) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e2744d893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1622bc568ab)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e324638c3)) (.fork (leaf 0xde1ac3184b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235462895)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c456891) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc32835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f63d479873)) (.fork (leaf 0x1722c454889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a899) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3346584d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x122814))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23a473869)) (.fork (leaf 0x15629c51883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1a228448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xde19c17827)) (.fork (leaf 0x16e2cc53897) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344668c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1d239c728e3)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19a32462845)) (.fork (leaf 0xf21a432829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17e2844f81f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19a2744688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x5d03a)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de37c688cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12589a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2dc53827) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f636c698cb)) (.fork (leaf 0x117195) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc54839) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1822844e821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae34c63857)) (.fork (leaf 0x12223c46889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc59897) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x128820))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2b45288d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x116a2b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ea3946a8c5)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c71867)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba3544a855)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21dc39867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762b45588b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1722644b889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822f45d89d) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a23344684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x123816))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d239454869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23646b899)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x18628c41803) (leaf 0xeadce252))) (.fork (.fork (leaf 0x104151) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1422744681d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11a804)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea394718c5)) (.fork (leaf 0x17a2744a81d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b6354698c3)) (.fork (leaf 0x19224444809) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc60881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3746684d)) (.fork (leaf 0xea1cc31853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f88e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c22844f899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13e23c4580f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1322240c809)) (.fork (leaf 0x1762d459893) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x1762bc5588b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1722644a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1da394568a5)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21a432829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e25c4781f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea35469895)) (.fork (leaf 0x19a2744888d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x6a054)) (.fork (leaf 0x1e22c457891) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de3446788f)) (.fork (leaf 0xf21d439865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722a453889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b839) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b633c6588b)) (.fork (leaf 0xde1ac3382f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1d239c72869)) (.fork (leaf 0x10e1a1) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1a224447889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c234467891)) (.fork (leaf 0x102a03) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b627c4d893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be36c678cb)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21a433829) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da39452865)) (.fork (leaf 0x14227c4d897) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e636c69893)) (.fork (leaf 0x19623c45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x87)) (.fork (leaf 0x1822c4578ad) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61cc31833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1aa2744a815) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722dc5a839) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d236464889)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x120890))) (.fork (.fork (leaf 0x103145) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1c22844e899) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c69857)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xba1540e815)) (.fork (leaf 0x1722d452895) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0xee19c2b837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2b45588d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x115623444))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1722dc5a8b3)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd618c2582b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3a473867)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b23544a855)) (.fork (leaf 0x13e2444788b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b448831) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ea1d439835) (leaf 0x12689c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x110619430))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16625449883) (leaf 0x131832))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2dc59837) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c234466891)) (.fork (leaf 0x2022043c841) (leaf 0x129822))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1de2c45788f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ce394718a3)) (.fork (leaf 0x17a2744d895) (leaf 0x138840))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xb155b2b4)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a324628c3)) (.fork (leaf 0xe21a433849) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ca38c62865)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c698c3)) (.fork (leaf 0x11e23445883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023c460881)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1cc29833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3946686d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1b235464859)) (.fork (leaf 0x16a2744c895) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de39c53867)) (.fork (leaf 0x14227c48821) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19e27c4780f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762dc59833) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622b45588d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22e44c889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1ee39c5b8a7)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x10e1c5)) (.fork (leaf 0xda1ac3182b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c718a7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3646a895)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x79072)) (.fork (leaf 0x1622b454831) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e32c6384f)) (.fork (leaf 0xea1cc32855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d22a452889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134838))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d454839) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3346588d)) (.fork (leaf 0xde1ac2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c629451883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16228448889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722dc4b837) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c48851)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x202384688a1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1f63cc6d8d3)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21c434865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14227c4781f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba354698c5)) (.fork (leaf 0x15a2744688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5702e)) (.fork (leaf 0x1822c4578a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12581a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16e2bc53827) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x115195) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xde1ac33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x19e3346588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227448821) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae34c63897)) (.fork (leaf 0x11718f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xbe15c0f817)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1a233c66851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1b62744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1da394668c5)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de39c718a7)) (.fork (leaf 0x1822844f89d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3746a855)) (.fork (leaf 0x19e27c4888f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ea1d432835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1422644b889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3446684d)) (.fork (leaf 0x1021c428831) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d239464869)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c64859)) (.fork (leaf 0x1a625c49883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x20230440841)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a233448851)) (.fork (leaf 0x18624c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x2023f47d8dd)) (.fork (leaf 0x15e2ac4782f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422744a81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb355f2bc)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c32829) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea39471865)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635469893)) (.fork (leaf 0x19226444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f460881)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61dc39833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ca2b452825) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c23646a859)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee19c2b847)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d232463889)) (.fork (leaf 0xe21b43584d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ce38c53867)) (.fork (leaf 0x1822844f891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x19222424809)) (.fork (leaf 0x1762dc59893) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10e1f5)) (.fork (leaf 0x1622b4558a5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1722844c889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17e2dc578a7)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca35462845)) (.fork (leaf 0x104169) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x73066)) (.fork (leaf 0x1822c4568a9) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21d439835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1622a452889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615266))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a23346584d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xce595242))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1e23a473869)) (.fork (leaf 0x15629451883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16224446889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc53897) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e234467891)) (.fork (leaf 0x1021f43a86d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023846e8d1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1378be))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca31461845)) (.fork (leaf 0x1d21a433849) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ca31452865)) (.fork (leaf 0x17e2844f88f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x15a2444688b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x4f01e)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be344678c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63746d8cb)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x133836))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b899) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e334658c3)) (.fork (leaf 0x10616d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x10c145) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1822844e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c4b857)) (.fork (leaf 0x11018f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xea1541a815)) (.fork (leaf 0x1722d44a835) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e2344678cd)) (.fork (leaf 0x106a0b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b45288d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b62744d893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1f63cc5d8b3)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1d239c53867)) (.fork (leaf 0x14227c4e899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba35462855)) (.fork (leaf 0x19e2444788b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6388f)) (.fork (leaf 0xea1942a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x111197) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62ec598ab) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021c436851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b859)) (.fork (leaf 0x13625c49883) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e234466891)) (.fork (leaf 0x14622c41803) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x10ea1b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e639471863)) (.fork (leaf 0x17a2844e895) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xb255d2b8)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 0 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d21c434867) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x19623445883) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61cc29833) (leaf 0x124898))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23646a859)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb215c2a853)) (.fork (leaf 0x1722dc5a899) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43584d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844f821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ee1dc39857) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c6789f)) (.fork (leaf 0x13e2744d88b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x17a2ec568ab)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3a473867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3646a895)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c456831) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ea1d439865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10218428821) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d44c839) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1de1bc3582f) (leaf 0x122894))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d239c64869)) (.fork (leaf 0x1c62ac51883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a22c448889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2cc53837) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x2022043c871) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1ee3cc738e3)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21e434865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1aa34c62895)) (.fork (leaf 0x19a2b44688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x6604c)) (.fork (leaf 0x1622bc54831) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be3446788f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1de39c6786f)) (.fork (leaf 0x15229c52889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f636c6589b)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf61cc35863)) (.fork (leaf 0x1f22e45b899) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1bc35867) (leaf 0x121812))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1d239c728c9)) (.fork (leaf 0x1c22844e821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ae34c4b857)) (.fork (leaf 0x14224447889) (leaf 0x130830))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722dc59837) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1da2f45688d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1181df)) (.fork (leaf 0x1762744d81b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1de39c678c7)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce33c63847)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee39c718c7)) (.fork (leaf 0x14227c4e821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa3144a855)) (.fork (leaf 0x15e27c4788b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x18620c21803)) (.fork (leaf 0x16e2d459893) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21dc39857) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762b45582b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b22644b889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x14227c4e89b)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3346288d)) (.fork (leaf 0xee1d439863) (leaf 0x123896))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1f23646b859)) (.fork (leaf 0x16a2644a893) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xda19426845)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x13224444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e29c4782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da394718c5)) (.fork (leaf 0x17a2844e81d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xb4561234)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x44c08a82a288b3207c52f8a1c88ab125421ac30d06160a72218c3bf13ee2c92217c307060a0a72216c2d305b20a8a214cfad1f790de61bc8e0c884f0de4705442586f2382220fc3791c0d10561bc8e0485f30be4694441385f2349a208c2f91a49103e17c8d22881b0be469043098612346a205c3091a31101e1848d16880b0c2468a44018612344a18cc31919fd0ffe18c8cfc87fb0c6467d43f5863233e21f9c31919ed0fbe0058cee87db0d5464b43eb86aa32521f0c35519250f761aa8c9087b70cb463a4333866631921ecc33318c50cde19b8c5686e70cdc62a430f988e0dcc1878c3887af0dcc61a43c9961e16521d7cb130aa10eb6589854e87572c3c2974251961a09420a5cb0d02950936126882716490ea658b809f074f0e7408243a3850611021cbc68f0e150e26590846104ca0b121c1c6470c922cda1bfcb251036297c50f437d9036297c42a410982122c5a1bdce1f1c42099e1338b2086f338040008e0286ef1e2c3c6878f0f220aac47988f7166d0d9e0c88b1a8673020c03c433196321ba45d486e6865f31b46378090863333cc15f8cf48613343c688815f8d362c6c0af869d164d0be668e82c31a3d0bde2ef8b1c81ef337c66e8cb116ca32ca078ccc701e23322005c00b19b2331c66482f500160d4c1aa8cd901ee321c64b8ca900160d541968cd901ee336c65f8cc1196232cc6528c9506ee321217acc9b16c6327207bccc9198e31f45ae8c7e80170de407b835519320d4c645833918f60ccc63582f905ee0c2418c832f05ea002c7dd8fb917f5002e0058c0885eb0bd460b432f865e308218cc319185d0c261848c3e85ef0bdc62742f98662317207bc35506a60cb41998337195a32bc64d8c9d192e321c6448c7d18fe31dc6328c5701ee0c3c17c8c37187230cc6138171184903de6238c41188603dc1b3437986aa0d4c1968cc3198a32c465983751952325c644837798ea31b45aa8c6e86eb32cc6588c9b16c232721b9c37318460aec612437385f2309a1b3c61f162d0d5664682c1191d0d4e196833918f10cb61a98355065a0c3c17c8c491896310c61b8c391866309c0b78c2486ab0cdc62c43538666319a19cc339066e0cc462d4339866631a219bcc510006314a199cc5f057a3182198c2f7065a313217bc30905ee30f2184c319061230b218cc32f0632307a197c32f06623ee47db8bf88663002c603432f85ea3052196c2f7061e30ea17bc30905ee30aa184c3190612307218cc319065a3edc7da8bf6865b002c602431985ea304a187c2f705f230a217bc30905ee306a184c309061e3ed47d98bf4861f002c601430985ea304217cc2f718320be41848fb11f5e2fc2184c00b17fd0be617a8c0c85ef0bdc17c8fb31f622fca17cc00b18010bde60782f59622302a005cb0d17f900260048ba700150bce0048ba500150bc60048ba300150bbe0048ba100150bb60048b970015001e0048b7b001500160028b47000d0b0e0028b45000d0b060028b43000d000e0028b41000d00060008b3f00050afe0008b3d00050af60008b3b00050aee0008b3900050aae5898b0f16650a8e5888b0d16610a865878b13165d0a765868b1116590a56573800a852727ac005429193ca002a13fc9e3001509f64f0800a84f7214c003427990a2001a13bc84f000d09d6426800684e7212c00342719092001a137c847000d09b6422800684d7210c00342699082001a11dc805000508de40180028467200400142318ffa000a117c7fb000508b63fa800a84571ac400342298d5e001a113c6ad000d0896355800684431aa4003421f8d4e001a10cc6a5000d0846351800683eb1a8400341ef8d3e001a0f3c66b00050796334800283bf171c00341cd8b8a001a0e5c5c3000d07262e08006838f16f400341c58b76001a0e1c5b9000d07062ba8002837f15cc00141bd8ada001a0ddc56b000d06e62b48006836f159c003418d8aca001a0c4c563000d06162b080068307157c003417f8aba001a0bbc513000505d6288800282e7143c00141718a1a000a0b7c50b000505b60038509000905ae0038507000905a600385050009059e00385030009059600385010009058e00384ff0009058600184fb0001056e00184f90001054e00184f70001053600184f5000104fe2758008827b1364004413b88f6002209cc477001104de1d48008826b09e4002412184ee001208fc27500090406138800481f309bc00240f384da0012077c233000103ae118800081b308bc00040c78456002205ac227001102ce1128008816305dc00240af82ea0012056c173000902ae0b88004815305bc00240a782da0012052c16b0009028e0b48004812b059c002408f82ca001203ec13f000101de09e800080eb04d40004073816a0012038c0af000901be056800480d701dc000406980ea0002033c07300010196038800080c701bc000406180d6001202fc069000901660328004808f018c002403780c2001201ac05f000900ce01b8000806300d4000402f80660002016c02f000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x15c601b8027004a00ec58a803f020600ac001803d0462043411b8b2100b2134c1648b19067a2c7c4d98b27059a099c55084ef055615b434c84e68ac335946bc44fd9b5607dc6d644ef89de13f458a434f8c7618f41a74237804a00ac02c823116361424594410d821a2c5a118c03d007600fc014802b057614f411b8b1f16322cac27a8b150ae60fa44d98561068a15043f385d3046206fc05a4561962e0e745904237805601640128236816b2c7435b87b8816702cc05a81ce846308c458f41e796520f14230847e83cb2c9c34a867b03ce158428241bf837e07941504231846221744d0434d876a0d322b7cb29078a118c23f423796362c845c18545165108c658f8231046e22222b0caa109d62c922aec83b0541154e31d87270fed14462a98b188a0f2c640f785530f0913de33d867289d72ca421b8b99087511fe21b8b2886933da41778f6a867b1f0c58e42938772127a0eecec506e23b1a0c7cf391e7629bc53882aa82072c740158029163200f458f810309ea2bc459541038056040c02c8025059a134c133855d16420b2427b80a10a0e2c6401d8b15007a00dc01f8003004e0aec0c78b1d0aba13dc01d8b15007a141c58c803f00060aec3e183e909d605245788b2b035a12c40e981dd0602126a0c7c349067a15cc5938aa10ade2c5458f89b30aea063c58e847f16562c9c34c8b19163e2c5435b85dd0a22156437286090e2e0724155856d0ac2293c4438ad9159e0a4c2b84575964e1a6458a8b1f13662c640848b1d0d6e159c2ac86e5039218ec31e82ab0e2e15b45278ad9159e15c22b9c7c3163915c65758b368adf1f9c3f4810889330c0424c45038602126a275cb1f1366162c27544f7807600f458f8b19007e13da27ac4f5165111fe593869915aa140c23f8a4c814302842d88b168acb3a64757455f9dfe0bb4780439f9f160e7a2aecb29004a00ac02c8103163614222a8c3c50929153e5c8849c8a970ee424b44fd839213f229ecaf116391426590846b05911416134856d0ad1136e2848f94873f14247c94103868a040c1cf8b2b09c22ca21eaca5d14b62cda1cfc34502062bcc58e4345873e2c82081c55d0a7a040c3ef8b1c82072c6401e8b1f068a00ac5948029152210ec2ae84db164e2a8427a8b2b15122c9421c83bf151e2a0c01d8b150a7a16c4081854b0aa200fc2af85050d1e174c304863b0c7a0d3c52a8aed07a9141601d8b150a7a16c4081855d0a96157c58c803d163e0d140158b2900522a4421d84db164e2a8427a8b2b15122c9421c83bf151e2a0c2a8803f0006174c30481c90c7618f4155834f15da2cdc534869914a913f62e9860887ab29ac59b434f95a62b2c59b4345965215742a5853d020616c458c803b162a00fc3f3855f068a156435b8b1c868b0d1458e434d8956127a1a2c03f00762c5429e85b10206152c2ae84fd0abe000c01e8025005601642b28b2b0aa22c6435b85670dca072428282ab04d215b41a7834d068a153c2b483d50ad7127c5ba84948ad3294c5934565962a15942b487df163915a62d881031632157c2ac86b71639159658a85b1020615445908569069a0b2c2a7846d164e174c34c84e70ada0aac0e485650c5d13f627e855f0ad515b658f827504f2221a2b5cb190dde1bdc37244eb8b0613aa2b4cb150b62154458c82690556072458e8567962a1f0c2e8860884d32c7c134826b110d15462fa85f90aa215965d786308abb1594594424f849e15722b2c025005601641a68b1b0a89158e3c687868ac3206c40e8819164a12ac191455f8be617dc317455d904a2c922accb190dca087c3714225844a2c62273cb27149e2fbc52941cd839a139a2a9c22704421b822a8c5f50bf218ba273c4e7055507be0f78b188a9f2c8423082ca8a83150458a454d8b9a15f2112c229044a1b822a5cb19007a2c7c01d803f09c62c722a3c68105551516590846b059515064d984fb163914f65ad8b168a7712c429bc1ad0935139e58f84e704ee221a297c7410ce514b6258849a8a032b6c2804513864a2e0419344e7839a139a288c6b70fa61c4c385450f963611ac240450d8e261c5c59b450b9e72102479d44b99efe12e47c045099f1e0bc47c8450781222c6401e8b1f007600fc2718b1c89ef13dc58a44fd89fa2c5a0f7c1ef03ea1b82282cb170de61bc427e450395aa140634c877c89ff2f5c3dc44fd8c522efc31544ef89de2c5227dcb150f86174430344f98bae181a27bcb1d0f86133a0cdc19b163513d65448a91164a0ee421c44f383be088415544f18e062f34382447f8e9e11fa277c607177e1812275cb19163e0fa433c867f05420aac42e880b11110fa658c86e3179a1b821f3c3e717020fa226dca9109b62e6c21c44e784e60aaa271cb150f86133a26dca891522131c59244d9846e0a82269cb21059a2e1416442cd859a2c820a4c1490d0e2c92268c49916550e06178838109b5133e58a89b30bba181a263c3b308790a1614282810539130658d815d08c60d9a233c28908cd12460ae83fa891f1a5c15044878e4e1cb423a448386de0dac1514481832a2c6a23fc9f913f60a8223ec60b162911ee4e089c9166d11d64b5847488f326ac4d18b3688ef2c9c566883514d2293a23ac96f055511be3078b1488cf0a1c14e446596361c345e4870688b30f1459383b907aa2c94560845888bf) (ReplayFast.packedGroup 6 0x3a60748b1481c3038458a40e381c62c52073c0e716290abe1578b1e8c930aec01c4197832e2c6a156c2ad163d0f961f28b248327064c58d406d800601b221fc43f165110e621c8b28887b10f4594443b88762ca2323c2bf0ce50b1e1638b20856f0adc58f42b5856a2c7a158c2b1163d11062208b288c67287c592463194422c92317c6e7163118b63708b188c571ba458c4629910e2c7a313c6e3163118965118b248c47222458f461f911a2c7a167c2cf164118761628b208c2728645924107820e2c5a082c105162d125e24b8b2a8c1f18bc58b4603857a15f2295c633162d13b63148b1687fb18c458b43e18f722c7219bc62d162d002600484ec808b011458f852b16310bd61fe82f519ce33a466f8cdd01ee0f8417a8ce701ee337466f8ce90c7e33246668cb7066e326c17b8c9c87c32c5408d8b17198e333465b8337193617ac64e42f58c060f846648cc705ea0f8466386130c06183c19b8cb9193e0f742df832f07b20dcc2e783d718622d2c619461387c2331c3018b15196632dc307833685eb32c465b82f5066d183e64d80bd193900f6762803d1d8d1836145828d0539182e58a87c10b2211f20abcb1b02f2055c1b343bd9abe1c646b04397877a0a72085c10b162d0b2658d8711072d07d658d846503ea1c54155405f96420b14164825b00be0a8a2e7c5cf18890f861f08cd0896712cc7c2460589663e0a301c3e119a50cbe1978c708b7f16fc640460191162c7a2ffce7505b639da2fecdab0f2636b22fccec512e23b1a2fbcdab0f3236b22fac9cb162d17ce6f3821d1bc917c66dc8dab16f236b2159c2b3163d177e58a80e116be037a2edc9af13522c7c14182ae88db11b4590440384ca100a2b5cb1f056e2d24159451588c610da0ccc199163510de21f8b89086d0fbe5928249096e0f8a1f5c96d12d22cda1edc51f1111087658e83db043a1f8458d43db8fca2c5a1bac5af0c510d562b58b2a86a72c6c34c8224865b05240eb42cb85962c8218ccb250772112c1f14309857614520a4c14916310be6348878d0f01043e4838903054103c658b810916b6043a076c36d06d22cd205fce7505d639da005c5db0bbe0be418483331a1a0c641f583db00160cb41a9835519de33746788c9b06ea03b464e8c9b19be33746368c6f017e17c458a40ed98ea32240788c9d1936337c66e8c7d18fe03b43098b1681e3325c6428c95195632fc0788cd487b70f6c65283ef01ee32ea1f5c3ef01ee0fac65f8cd7001633c22efc5c31a6d176e69c8d4887ff170c69a433387fe176c1f08cd706660fac66045db99da0f846688cc7199233ac66f8b6719b90f861998cbd19760dd419bc30f19410cce18783db194d0c3e1f085db0bbe0ccc19b85cf061d177e1978c728bb716fc64145cf9642176c2e78b171886152462045db9636310c02e8c408b9f310402d8c428b9b37cc0038df48b9738b40028e2e8b9338ec1478e3c8b8f3bcc1a28ef489732c6425c8b251eaa2a347ab44b99eaa08c47ab44b389723e042598f7e89732c9425c45c59f3a0bcc7cf43ed9f4a00247d343eb87b632ac1f685bf06a6321a1edc3eb0b8a0cbc1ed45c58b7e32122e1cb191a562c7435f8d2c8b831a643ec8784840f36ac1038dac8b7f31f40508c7e832b337466f865b0caa0aaa0c8c51b0c0d025658d8191012a06522dec2c1054516ee58f89b3163e149c42e88888b73097c14582348b6f1484375441b9e72106c79d45b58b9e146c28a45b3964a287c5ee8a2083eb2c6c11281f50e0d0e8e5948461074512be25785b189662c9224dc49b16551676590842d0546013426945998dca2c622cbcb21073a165602982c48b271afc58e44b3956612cc595457b962e18b428285798c720aaa2bbc447089e2cd22bac60d162915ce1e983d1053915c659082cf0689150647888fb05550a3e594828f1641141658b862d038a18a227fc42d056113be50d8b2489cf07cc151444d8f861f1c58a838b011a0382218c6570cb22cda1a7ca6114ba296c52f82ab0ca2194c59b433d9e72298c79d423b978226820ebc1d316a2075a118c44d165108963818b1a83cb2ca421f8b8b0871016e02d8b20837f161430340f98e5e1cd459b403f96362c84284846b0a1e0b140c880f9012a0a8a012c03f165600942708b2882071d1c3a2805990ba0a8201dcb1d0f8600ea01fc02515e62c7201ec98112f60aaa01dcb1d0d6e17443ef84fe80572dac0cb4025963200f458f803b162a00dc02c803f000600a40158025004e0aec0818231021a089459584f50ae60d3c59084d305922c9c55081bf0ab21adc58e41bf962a2c7c4d98b19165615cc2a0833d164e13d41f487e70556079434c81bf163e1414405823b111106fe15081bf0b9a02d21a7cb1b0056009411880590a122ca219ecb150c6e174c304423785922c82112c237004e009401b810304620434015803b162a00f458f89b3005200fc58c8059067a2c8416684d305922c9c550826709de1a3c273822514ca2a3c5488b29087210c4526834f0ba61822277c02b046201640128237059a134c5938b2105922a8401d803f004e00dc081810d162a00f458f89b300522c6419e80030ae22a0c5478a91165210e421884ef05562c9c1338b15136615d458a89b3067a0d3c2e986088aeb295c53485750c7618f45768b368aeb2c5419e85d30c11))) (q (ReplayFast.packedGroup 6 0x1da622d8445088116c634c85af15b61df225dc4bb0b611d9e0de81b90cad1c2e592859f0e15078e5928b190d0a2a3431841e183c2078c1b347658f7e02d23b0c9a7136e0f523afc2a10d820c223aec6910f091d66123836b065104ce59584cd06a904c6099813116691d5e59584cd0a751d3e2d186370c691b0636186c105411d3636284388e932c541a7859f0a42182239ecb25166e0f5454086328e631f543f183d48e5f141419b81bd0b3d1b7e36f86dd0b651c962b78b1a8e471af435d82a08e43168c3cb877e8e3f147c184471d838e077c307471b8d7610c2387cb150b1a18dc23e470d8bd22c544d6858d0c6e1f0c23e45638d22158a385cb250c4a18c440d8683055509d6318827509dd1c264f889f305411c1e409866a8e0b2c643df87038b260f8237cc5a30f1e1bde3c38bcb0f05068e1058b34833b06740d184828b3f297c53082aa8903167c2be402b963600ac24046f188722dc4220439787760e5a377c23d04690d361a68b2a8dd72cac258874b09351ba659584b10362126a29dc53b16551b9e59584ad035e125a372c24104690f3e1e783cd05391a5604683208d1301040bd86488d0f1784301467d871a26d458f424d849a208c58f43b39d9e07721d1c44b16520ecc1d1467791e20b6c58f4675962a03a45a980e28ce7101475d45f39d463aea2e7cea31d69173673d8e908b97393c73245c99c9e39aa2e2c5cd0b91170e6d88dc48aa7154c6cd45bf9b0e366a2dccd871b4110362068d788b3734fc6ab4285850a354220acd3f1aa1101620286891d4910161ec86871d250f661bd85f31cf90dee1bd85cb1ccd0dee1bd83d9080a105470b437b86f639421ecc59b07b219dc6ee459b8ab619d46e3455b8aae19cc6d945578aa6173c6ce45538aa617146c44553881a170c6bd440d87e616fc6b343f3850a10346a94339857a004c2178338850b10041f98d408073003c00682bb00a60a1401c452f8f96001c2a944e5868a276a26bc6c113e60afc34a867d0a5d12e63f6855a896727742cd43ff95f2155a111caf7158d053e111814e84ab135c12a42fd89ca0bf2187c30f07fd0dce1878ccd06e616e46724401861e100425c8cce86930d24259469d86921a72345c68b0d391b8e79b8f468dc33cd47a346db9e6e3d1236acf351e891b4e78a8f268da33c5479246cd9dc61092364cec31da91afe7608ed48d6b3b0c76946b39d823b4a358ce991d611abe7388e868d5b39cc74346ab9ce23a22354ce731d111a9e2088e5a86f337441bc46a59ba60de2351cda91b791a866d38dbc882736a46df440b9b02364a005c00b1ae10ffe6668400861f0ffc1878ca287ff327c65c43ed9f2e0fb21ebcf971f350bd617a8d5a80170bd40058d5c86670f5c6a142f58d420ffc209840b05ea0ccc68546a187ae351a34fc3d71a890fb67cc83ec89b73e3426d44b39efa12ca34ecf7b096518167bc86048d373ddc30243499ea60d22345cf51069114a67a785288b8f3d3429444279e96109a212cef10849107e777841e8abf3bb42af85c71df1157e2af8f048d133a3c343ce790be7398c2e5c37b1c99104670e8410881f386c20744079c32101a2e4ce1508090dee20a85c90b96384c1bd8e228b97172c71845c98b9238fa1bccde306f10fd66f083f487bb377c1ee45cd9bb60f6220ac677082a17346ec85f31bd117362e68df68cef370c33acdaf0ce736642e7cd850b8b35dc2e1cd630b7f353c206c3f31a791006671837287e716e42df840d0802341467083f28b7f170c69745b9999612e664f8cb4865f30cc197442998620cba1f6c42907da17147d143ed87da3eaa214c429097217147d044b987da3ea21a4c3491ece12e47ae434986923dc2294c5291eca12e47ad452986923dba213c4271ec612e47ac442786923db2212c4250b8e3bf2212c55f1e11107e20f85c71df5107e2af8f068823104420f837b1c55107e2e58e3888231724723440f881e10441bd8e288823172c71b440f8b923912203c407081e0dec713440f8b9638d2203c5c91c851016202840706f63892203c5cb1c6510162e48e4086f30de420285f31be110162e68dfe87eb109c1fa85f31bdd0fd62e68dfc87bb10941ee85f31bd90f762e68dfa87b3107c1ec85f31bd50f662e68df887af0f5c20882f51a12101a1ebc5c31a650dce1b9840f080a0fd468343738b8634c2197c3dd0b7e0cbc1ec837307ae173a1e5c529008a2c521dfc3cb164e0efc4fa8b248b033d7c2368f6088ab2cac26484548afb0af42c0857c8b130af42c4857c80f30af4040807888072c9c26484028b6f00042dc45b596321c542db4099857a02e404c807885272cac255829289ef0aec2da4431857e13da1a7ca5b14ba10c41a742ed85da26144f641bf962a17540df454d857a15321bec00506f910de21b8b288c132c543048bb708dd0f9e1f38b24816f0b0405b46718e1a2c6a24ec49d1655125624a8b2a893f127c59543fb87f62c9a337c70b163519b63758b188cd7000440442ef85de2aaa334ca1d1649199e5278b268ccb295c593466394a22c9a178c2f115d1198600288548cb3293459344e994aa2c9a179c2f309d103960728b148c0f181c58a46578c122c5211ac0010469194e17689ec8ca3224458f43e387c62c920a0c2bf02810ec617683b08c9f0b0c359464d857a01e206fc0df1629) (q (ReplayFast.packedGroup 6 0x365c6cf48a396420a0c1c444e98b3e13a2450cb2105962e0c11b46e584be0bfc372489f962a1f3444d489d8fd21f14155489b962a26cc293865685671ae427b42b1963e0acc5be82b08c9b026c3264871817202ec14e44098812108459382a314de21c244cc84f1e41225e050824e912b02341b043b184860a8a1c3c4470aee04641c38399076122465be8324882f105c5318b26911f17bc2f682a0848f091c4464363820a2d7c08343618cfa26a4192424f86c62e0c1b0424b8496093c58f488d86522d4c191410980ae0422445c7db0ef9222602b850890eb21d459241f3868a272c0f98b16910f099c1328665964e19945e4866290fb027c1b1487b96422c6c027846b046e018428748798f8216443034877846e0b3423682670cb121d63348bc30c4913fe58f828309fd0fee0ac83fa90e705140e8487180060aaa436c83b0cd504b617c82aa81bf2c54096820901bd219e02b8b1690cb2c6c0cb8b4d03311c1e42e870681cf2c54021838b01cd0abe1c582ae90c7164c21e486185ce2cd242dc20d03a1216633e89a9064117ae10a83668bc71adc31544e3962a149c27140bd817a17ac58b42778ca206e413b82aa8af3178c2d543fd8c6e15e2157cb1f0492112c1574337962e0cdc5dc83fc8153074405481d490af2c7c12182b68233045c08c8b3484c70bfc13186ee90ab2c642258b250d0a2a343134853951a2a2421d8283163d152e59584ab0a95017602e8b2087df2c9422583ee907f2cac42983d3107e15ca429cb2b0962127424f81af085d20fe21786e8856b03dc200880d198d0ab658f82ad17120ad23f7c7ef063d20de046883f096e1fbe5c783208f6f0c043d3c4b106411e2e5788b1c88531e2c21487ee8f172c942148f330dc620dc3d346cd8ba20f821c8c42907221edc7428e971cfe1e2a353c4290f4d1a7e1c886cc884f10a4213455f8722157a2c0c5810d3d17163d785c4880f1ebc203440f8f5e103a202c7af0d4d0cce2c0833285eb160417a432f865e1ebc2c084051d690dee2c087af065e0dea2a9c581065e154a2abc581065e155a1ecc32f0b021ebc1ec8e90850b0cbc2c082848ab70cbc2c0855b1b890fce2c0832f07e510062c0832f080103de2c0832f01ed102e005840a8ce716043d7832f0ce51a2e214868a869310a41a4469d88521a72294c4290a51171e21485c68da71edc36946d18f6e1b4220fc391083d10961c88ee5084921463db8f10909f1edc78948498baa1764150457b962e059c29c857a8b6b2c642da85210e2a2122426c46302b20d9a425cb190cda21265e185988337064c5b8819a908f2ca4235817b08fd211602080e0908736ac1028dac90832c7c16c8043056920fe04684b7063d14de59584cd0a6d20f666f863f19b91f8e74f81dd0fc520e60a4868503b120de7a08f43067a3cac79748339632146c40bc7cd0c4d167679c88171e751036197858107e6158420683bd1a990b5e16a82d7166907ce59081f303e21674216825d059d038e58a80e316a2039a28bc5330a2e0c22418ce6116423a0c742882d8bfe39a47248e52905739fc74085ff1c92172a414c77f17a61df2187c7db0e8e0c3a20cca6308322c9a413c3450c3920963e1808d1629208e2b882668017160469c882300151ede5948f0b077e3c322c0cd010292340a214c58116510cbe58c832f079610a23d7c7af0f6e2c7a1c8cee91dce0e441c68b1490470ccc17a481d8bc616a430145e78bce14fc38f4819964e099423083fa809301240128648869b2cac264834c902f29f453d82aa8faf0e141c78b348eb31f5c3ac82a29017202c417866a901b337c08d8cdc84df09bc274424d8bc6179c15040d5963e26a412640cd81aa033419048098cfa26820b8c17102de13b2403c60f030613b2402c0910b220c9a401cbb50cad18ee31d863d166d20062d4854c8fff2a2c11847fd96322a2434283e8846308c459247fb8482190a138c60104e2188a321c26104690e364df838d163d13c62788b1a84df09bc32c46418c86190459b47f996361c4434686708f173a547568ebd0f151fde56a812e8feb0b8415147f3888a2cd23f8c71105551fbe79986e30f4e3d047a1850b1e523cba3f6c80d0cd51fae6af81a91ac11fa66d5879d1b591f961de8d4d08291f8e75383739d723b2a187c5a90ef903de18780f706e51f8673f87dd9ca639a2072cd5f0e56358201bc0e5006e03823ebc08906de144a3eacb1b0d1e13a4114866e8cff2c6433f872b0c551f4e78e8f2e8f971e8415547ab96360d4c34c87aa8f93360c6c547c796361a343c282270cdd1f166d587a11b591ef609682a284231e0c108877c849b09340dc47b79c1e093c70843919dce0e4477447ab830a19ba3c5c6c907661b3476f86d1083e1eaa3aec78b0f6d04be3c6875c8257337c66e812b025e0a8a3dcc59316311ede3c88b368f633af4767407b80f619323d7ce0f049638423d6c461088106de31381b70c551eae36a8f130f4e3c843d4cf311e811e9e34585c709b61a6c1eb839f07d91e96342862c8f331e3c15547979b16367a3c9c7330c591bc63788b288ef7147c15047778f1e169c3c14775962a2c7c29186010ece06f45da85748a33146418447738d1a1e343c2476f904206e631181b90ca1169658b86370b4a183a3b6c4b1092d1dae58f85271512188a2d5c5ab0c05) (ReplayFast.packedGroup 6 0xc0c4a8896d0f5e0cba1bdc95112da0dea2a9c95112da154a2abc95112da155a142c9510509156e4a8896d0ab50fce4a883f281ef254407b456192da1582205c96d0815002e4b6800b1b023652339c30312da25443d7867289b725c426d439f92e20e7a4c5c3031d2926264b68d7e930f25b46be498586063a5a251cb2b094612fc24f49819656127c5bb849692ff17441fe86108f331e343cc43d992da0c0c4a88e6107b125f627e8d9692f32cac1aa81af086925de6db8d830b7d25d60fe8b3492e70e6c004497192e22c9c7c38add1f1125c67c384d51f1122266d285f0833f2224590419d833a067c076446f88fa2eac2374205840a0804151496d9ae635d43a5c74b1639250e4a186a292d722647984969964a297c312495d8716257218ccb2504920c624a7c9ad129d170e2e185c492c30f2c58c495f85060b5c59a845b059d257602182b884f32c9452f887484d709ac13c866484f7120c180832a84db09b413d8664926f0e2c49b495b92a22c5c664880d07e52566228843a92a72c841ce805708032c8423582830c390ad64a884010569254664d80bd1939246e6c68d9f1235140e2668502929b1fec736494b89560ee42a58b77093d2446488854a9293133418084b109a22e7c29d4947813a0d724a2c3b90d45250e3a58b1c927f10b40fd82d68803100407b883d1991179e42f85e6927b16bc4b343fb964e0f3c13283fa9277167c34085b28b631f9c2d84937849220da499c3dd1b6a3722498c7950c9d0d7e1ae8b8f06bd1f8e3f1855e80e30c84038832887bb1ebc1ee45c58f5e17121fac7af07e91a963d786a486f31ebc1bc437b8f5e0dea1ecc7af07b124b6151848304860c9a214cf29164e104479884290dc63c743538f19067a3d02081c85f020507b60f681e906cd24ae58f845104e2149c58c4929962a26e42938606924f11ac27549219cde20c248ecaf11655245e0d8830d013601e23e4c5f91d6510666dc85f10bfa1f2220bc41708320a8a1dfc3bf1651184e3098bed122d1cce6af87331ac1246e27e8db492331adc58c4229836e08a431542f389520bca309c92f125a184a48bc92f125a13ba228c4510ffe2c7a32ccb270cb22fb433347658e762c743ec8bc10ec924563f386990f11102679c8f3b14e21022489ce751cee02fc3fa424d849a0a8442f89a08cdb19b45d6862a921b1c4c38b847a920b00141554545964210b42a2490196420b3c5a782ca91ff39d42a08e768e1f2c8423880570c39124659384710921069e58a81a717521c3a3d7cdd7041a375217ac7af05ea23dc6aa42f585ea35b247bcd5f1ac235345b98d4a86073a34745830288133ce42048f3a8e9b184c5f684ee8c971d3458e46458c8a192c15547cf8f9e11fa063c1d1018e074a475c5af100d23a64d4867d06c204841904491964e132c248451990be14623b6cb2b085e1db23d6c3c50f59239e43883388bcb2c943348bdb0c6117862f085e5054123062c2860290f71f6c2e8860e8b9f3b2c76685f91d66173a02ecb190e221a04315405b80ba016c58b45438a86187243bc6910cc5213e58f88130ed5069e0d38b1486a72c6c3f38352834f163431b8574833f067c0d384828e6336ac1008dac8e5f0c9c5ab83288d472cac25688b288271a8c2098dab1b5a368c5bc8d968393195c0e486068da72c5c398872e8da328c41ea859f146a1c8234fc69f0da5109621286d2880f109436843dd87ba101a3d7c2f51add1b4e42786d28823213c791440f881e1ebc2088e5c909b103c72c47fb881e395a20fcee1083d1f3e2368b28841b2c6410687cf16291f562698876858b2c845938a5514a22a8413382c4807f21ec01f46e5905e23021cbc60d053a0e5c37246958faa2c9a25bc4b70d291b3658e87df0d99179e35c85e68af705942bd474382f221321dbc3b70ff51c9635b85930e49078e22581e28e831d9458e46898e86161c343464385121a2219cc00d06710f3625d8ac2878f0f343214263850e0f1c13142b38a7e0aca2bcc90f0af11026211840887770eec17f82410b6d066e0cd8b1a8aff1cfc2bf85a10c05191e3a086790d76191a1d1c3a3165112be45884af155a126a1e4c0910791166e2c0859a91cb2cac2b9849691c71fcc21c48e18ae608d246fc3c5164d23764108b1e91b72ca423388d9889610e246bcedf083d235602a864891a72c9c52f88350cc509be13782aa8ce3014c08642f78376060c33840bd817a0bdc58a48d190421daa085cb1702162d3408648cf8d3e1b4245dc33d164d152645d88c31669017602e854916350946125825090a33b2c2afc8511db6157a466cd5f01f2358231fcd5f0356358208ec11d0c7e2c5a465cb1508fa2ea42ba47f18e2a1fc2464c7470e8a0a82114c2290555231e010801f19be3374095811d162a20f458b48c5849619aa461ce75117239da460c709101e19aa45fc8150cd522f60c482aa917739dc73a82e516410ba617282e9166922e61748b20916f2c5c1ce8057021922d6725886f1c91016642f805891672cac24b8b93093922c657a8b1c915f175c2c1873f114d22b66cb85fd1157367c6da48179632149c40b42b5962a32cc15a44e793522c7a0f8c1f109cd0e1e16b83869153242c48782a0914f243c2d68602914b36ac6d685f70f462cda321c305047a0a0432147f388921fca2f8cdbb0be2)))) (q (q (ReplayFast.packedGroup 6 0xe4c14e409f962e0e7404f4a6b8b2611fa534c46b108e296423f4a67809e299616c88a094c72c542ee87c30e1a1fb42cf4a5982f20a7252bcdb507e928663ce89050409264675c899094272b6c509455b8ff62862110cb2514c208842d94535856a166c4f0833305ea36446d1841913d61fec0058413080a39bc35486b11e322c942ad85351cc129563d182f08bb32c5429186390cad147658a85d90a3928be15a8a548223046459a8213022126ee291865692b7392c1ee446d88da2ca2371cb151966256a2e6cf171d663af43648a2e8b8b3a0c35845359e5214d4593437b87b20dec34489ba8a6b24fc2e589891d7a1b241d988cf11ae0e4444c855f1e6214d437185cd0b8a1a9a1dacb2b076a132426845538aae154c2fe85c294ab166c4f048dd91ba188a529c821112529461dc88da8583244c16088fe949f2274001898c949b025c0864a2b963a1f042ee8a2a8d1b1f6439d868c94971b942e14a498b5213b21fec16507f9288e53f8a5b0c49089658d87df04491e364268e6c85870b0c47f4099836a0262346c68d0f1a288a19cc3d107a615cc438809b067119361e98573086a193251fc91705391e1e5de878693bf1c2438382a0897312e44ef481193e2204251cc8cf13fd28d67308b211caa24fc7348e490bfe27a2519c987140121f6266887c9377262429a89ba9463205443643ed8e761e643ad43d787ae0fb2517c8cf076627fa516cb211cc217fc1ee4a2b963a1cec514c7d907c1289e07b82b5198e32c44bcc917072615ca39fc4cd0e7d14b6180852c88ab13244bc845494471e1c5de877294431d745688782943f22b44e1464599be191466e451d962a26e428e8878943b2e7424b4a1b81ee105250cce6d142f3a0c4c349f5801a10d437444bd896202340ea413199be04c466e449d897a12724c8cecb1e62157c2084985809a01b24becd831b1616e44fa49759d7e3b3a49fc5c90d1239842e545579b06155c2e1897d0ab5239e49f81f905ad17562ea89908dcb36ac6d6820712e90fee009800f07f51a96009801511cd05860ad81610dc9103e352840e86f30de420744058d4a101226dc37908090f5e26d83d68d6326143584989930a3ab24c3c9851d550bd617a898887eb373c1fa49779ad6261a26ac4d515ba2c9a4afc95f16410e1e2278386894f129c595449989322caa3f6c7ed1629190e3218b189297252c595494992922caa281c5031655219e59083451396219c11b46138c262c923d6c7ad165124ae225892a90f721ec58b4587920e161a01cc0bb007111be2378b14922f02e448b47658eca2c723a1c74316351c6e3a289f30d2e1c6a0a5c14902950ebe02d83ae875b016c1d6491b923625da4ebcea71d7e3b3c2f989d6942b1d1c2d687d90a01284e34b888a942306c404081d093f7337c66e89fb0255222e2d7888a91f712b424b425984b208d22e2ce751cee02fc47d8f408ab7156c2e24a0f9b82270a20fc4750b3e107c15543fd962e059c1fe487990f22c52506c47512cd282e2d38966940f12ac4594a018d663af44678ecf13ff235c4c5cf29164e2c9478b833d12a11ea636a87a891f723ec21049478ac216e2112c53f0449107e41a881f0cc10dce1b9841e8d133a044c5412399be048c66e45bd873a251a093c5a90d110496092812688471be409782aa85870b0c48943a987522c5a210cf391e76063c21184210b7927ee0028644813f027c58b49f988223cc24fbce4b163e2c8473085ff135d06360c6860693eb25dc27e8db493db0de420283dc93d737341fa44179e72105c79d49e19ad2261a42bc2d310ad251e18689e0893312c424c473f861a251a2c3c5870e7d27a673f898a875308541d445a18b4215f24f3c3830b3d279620a856093c706bc0d8829c8e7f1cfc40e49e181360d724eec7471001275e46b8ecb13ad276e3488a610d061e3432749d98ac236324ebc55f072127562b085be8c0b362c1ee439f8c0a0e7a4e9ce551cd1273e73f898b1d4d0b8673a82e11ced20ae415898a84df1eac13745698b3e15a2166cb2104b60b4c16646ad931a001444e43dd9d66368c20c8dcd07ea1fec6cf8db50d5a39b46e48e8307ba261472986b11cd20c0a4bbcd8d12ed2736002819492ef365c4568d9f12ed271e75c8850938737241ee49bf8ac236346cf49bd99622c5458b8cc7107a154a4ddcebd0abe1b241d988d7084a0e42093c12716691f8612f8234894f12fc253849a8d2b1f844c5426f8d2a09ba4a8c6d511321ea63d486a68f7b148c30046438e221a0431745359d523ae40ee8eca8217025c085439380a202ec321412982521ef21b1c951053900e60208038813f027c1b142f384160e4c17945198a6a14624dbc16f054126d62ff8e48893b129c24e49af8b961732408c81110d926ae1b18b168fdb148431c8608859320bc3f641f585922c6c155853903e926463a38990933f07140ef877e843f2c94155859f043e16ca0c6c18d08f91f867308b21163e392c2ff87e0932316b4460482b9cc22c8472a8e69105520062c28800931f2c9440f8968931b36ac1028dac87fb0ff42bd8539177614aa4b8c2c1055525b64b2850092a310d42db469b8d360e7a3d7c9ad11fa10a62e989cb13410e464b8842886070c0c4b88390881b25b44a8840c8d4f25c435345cd86061732358c3030d6115961818564865f) (q (ReplayFast.packedGroup 6 0x1684343830f07c2084424085410c52149436e86df0556184c521837c83032bc40c0818b15ea1a8a0c0caf115ea14d2093c24b024e06041e283b9164e114c141812711fa06041258af112120efc1dc8b9f078a2c9c2298a270b020bd40058dc1164a0cf478b8f29120e240c3918ed70bd23dd423587db0e3609540878d831b1e104c4ce84ef9e92299c69c87e51b1636942f889eb081e13bc14c84a889df392c3ab82431b2e263451644a98e3e016c4504453964a2c7c544871b057f2c7c5f38907021e01641ed4181824e2f9c578824b03020a3c141828d163e0afc0c58af50d450afe5928a890c46147c08782bf0e362c9c57a84548303049c48389030e4623f44848ed715e23dd4125846b03022c9478b84a915ea26744b9835502660bcc2208f49099212fc69c82a5052e111c6e08b271e52392c098871b067a043c19982f50016365c53388a100b6015c27b8cc7196603dc20687e51b1a36446d285f1082610142298a2c89532c945f38909163e2a2457a899d06aa188c264851f164e1c6c087418195e2049c4848af50dce1a8c42381b1072d049e76b85e915e23dd4125846b03020efc1e283b9173e0f4c5938f29164a3c5c19e8dc1024e0a3c1418433051a062c3068b1f1c92214c7a48aeb15de0af404089a90c460354328823b0ed6147c13e89cb1966398415a8973086a160425382f5001625246cb87db0e3609544ef82a11b0620bc3688d8f113a21d42d984130976052426d8a11018e34e410585490fca1812240cb1f1512167c09c85250c6a06243144457963e2bac1dc8b25151226a41e28b27077e016c02b80550ae60af453e867b0b66167c292862911e61b4a093c181173e37041dc8b25078a2c9c1df8ed70bd22bc4125846b12e6049c5138d390fca1f6c38d82551b06362c22b8a270b020bd42358b9f1a721f946c88da50be2002c20989eb081e17fc7a483b9164a0f14593833d1e2e3ca47ba89cb14f6266c7308a67131a12042358a7b14ce26347308a270b020bd45cf8d390fca36446d285f10016104c4f5840f0bfe3d241dc8b25078a2c9c19e8f171e523dd402d80550ae60af40d88949029e095a240c8a1052e0a6421d8e4b02f60f742b98d970362252222bc337063b11ac5cf82f307a62bc44508297087605ec2b984350362020425382d711ce08240ea831c866f289c2c082f50fca364412585e9077e0ee45cf87db04aa360c6c58da50be2002c2098dc113d6103c1e28b27164a1c6c7a48aef15d60cf478b8f2907a63b5c5788f7500b6013c02b8055124229dc19b8505086a16a453e8e4b027221d425d85371b2e28b4229c98d0485095e6cb895a84ab2c94235873b15821a14382885309dd053e15282990876208c2c9871f13bd052e2408b250d0e201c49c859f10e904e652d8a5d13cd049e2358181173e25cc07783d307722c941e28b27077e17a41258b1f13522a243ed871b117208ec53e8103057a049c2d485a10b1215cc490817b114210ec08f813904a2095c12a814f08ae12a40a581ad0dee08842a086290a4a167c36f86330d9e0f820a5cb25163e2a24229820b0152052c0e844a9964a2c7c54484a908a522e61e28b2707722c9438d87db163e2a244d48aef15d60efc578824b08d6266c31180d50ca2147c17280550ae606c40d142e5964a1c6c54485e9104e228413388f10e0e277c46485a10b3e0aac3408632834727144e5834507722c9454483c5164e0f4c5cf83bf08d615cc21a82bd0102129c4ef826710460b9445c873f0da221d431984bb1582052450880c7034525ce26289729243016c02b84ec8337365c6d68a2c83032bc40c08af503160dea0c0c46b0302164c57a847e831706bc0d8860c830306040c58af50b9a2bc4423846b08fe05e421a81331b2e1154593835515ba3ca469c833305ea002c6e08f490fb63b5c2f48f75163e39244d489a11cc22284081811f0e0a0f846c187c31b1e32cc20982b509b61f946c58535164a3c5c38d833d00b20af42d485a1061e29a4108815f0d32036447f819b0c3a01841a8898d07b9038610687c301c1246e0d88a688b9b11ac57a8441052e228229ac46b108e11fc0bc86a303620e5a1fdc29711410dee18e8315092d062e0c08af1049611ac1a28827046e099c06c8389164e2bd44cd899314d2110415e81b108a20a5c3518b1f0c462c9428f871b13bd060623581810b262bd423f418180aa2bc423583fb14f21f6c6cb8057198e03dc2c082f500160154027805b1dae17a45788f7508d629fc3a58b75035e06c41f08dc1053a1f0c3df8af501b203ac6598d831e9211fc220849f1b1e062c0c084131b4634e46a68d5f0fca105420c856113d6246c20789c3109a14d407b84150ac216fc7ba89cb0ae23acc7308a7b052e04e422a84c5097e39b44c68e490d5220c42e18e530d6224fc2e4898906f6173422481308a6b29dc2768eb30b52115426284bf047a365c07b858105ea363c6d187e5083227ac20a85611236270c4268ed7163e392453e8e530e3624845928535089211140984a7f95e22bd4459831c87f72c9c26483fb15ea115253ec9a900b2268253dc0f3023e15c2455c8ab138529e65788af514f10bce22782f294f304cc075830d14d11f962cd89e10fca25da53bc7db06e929d659384c907f529ce079811f05a129c6546844094df03cc08f890094db) (ReplayFast.packedGroup 6 0x2be2358a6901b21872052c0a5015e2192101c15f0dfa0d9a0ffc20303fe0a8a075c0eb062912761e2849c81d72bd4075452f9a721f9204fcb1700ae085404f44819e92171a09cc8f9166d03be72489e9127e230c52540eb964a02cc58b824b01d60f4c07782830c1a2c7c4d48481122e2c52077c0b3162e03ac077813908d6015c1ce8a730bfe332407b8af11cc2254c53388a1131a0a6414b8e4b0a5e0d5c21d817b107d14be4bc8ed70bba1f0c59283c5164e0cf47948f170b020bd40058f751e9210ec69c817b0b261f942b98dc103d636440d8841309ca360c6c589ed09ef25246cb44e58f862b0434284590b220fb225cc4b909c90fee4d68b25021e146c0e486070b3e248c43a431d8e36175415041eb8a4218240dd884a830f1d241a7858d119504e607780b3162e03ac58a8393122e15ca077c0eb078a2c9c1df8b2504962c7c54484ef030e092c07583bf078a2c9c5928b1f151213bc1e980ef01662c5c02b846b10e226a4229839d122e04e414e8707057605ec324871b11920f2c44782a10b4207ac3144187962a1f0c4dc85270c5206fc2ee825703921d9c33d837f055503ae592824b01d6061c14184e70901061e0758af106aa2c940598b1709922c9c38d831d030e036453481b106f50c761ce846b00ae092c58f89b90c3a036412b82bd14d103ae57880eb03160dea075cb1501662c5c02b839d122e03aa168c77f17aa1e020c3c39d00ae11ac1688297088103ae2358a6901b2187203cc1b100f1021e04380e881672bd42358af101662c5418e818701d60ee4351830d031629a20c3c4ad077217443e18af5092e062c3ed8186863b2bd4059831d04962c5459289ad09022424075846b13ba0c3453483c50ae62c9c0bd80550e3610ec12b83fa89df2c943408a610c650c7659280b3162a092c4d6848115ea0c72240c28f05061daa18ecb25016611ac578831d164e298c7948ed7162a17443e187ed0e1a16744d68f1719623dd412587db0e3613dc1df887504aa12ec55b8abd0432360c29b89dd1b2e095c2ff8481139627144e88a7b14ce263427782b50b020bd46c78e610016104c02c8e4b1e9234e43f28d8b1b8227b2277c2cb05561a04277873c8903092c58a8b25135a1c6c53188750432277412b85ff19620ad42c082f50ba21f6c12a8d831b1e368c0058413157a2adc76b87c30fda1c342ce8f1714fa3d245778e4b1a7239843f284191b16101429787e90d0218cc540863b1b82182446583dd0a3624bc2d78adb090114be15a858105ea002c6c784131b4611ac69c87e5083210146c58a671e920aac002898d066e370451644f788d62bc405987db162a17443e1818706f513be3ca852e85972c542e887c3059512062ae8966866f16bc23a883515b6259a18ec3c509920d52165c1610e460a8428d84f70c32182210ccb15135a043c491821884af2c7c02c876a8457016c20042198a3613ea0f5c5411141061e0a7859308fd053e3a583e0823f03cc08f82ca8273099c30e4127843208ac3bf40b3849617a409c8b9f0772049c10e80b3077e09546c1840b11fa2bc448483c5164e114c513858105ea363c2098b250e36043c141833d1e2e3ca448189070e463b5c7ba846b1b822674277413995e22bd409c86a3031614d209cc12701662bd4578890906aa1324593824b164a1c6c09c846b050610dc2208187052e228209ccb1f15120afa059c4810166049c76b85e90272272c6e0846b0506299c53d898d13360f1459383b9164a1c6c1258b9f043a0efc12a8a271e2e3ca41e985ff15e2095c02a8573057a160417a8d831b1e34e43f28d8b1b4a17c4005841313d6103c7308f49067a3dd402d814f1c960f746cb81eb13e9095e513858105ea360c6c7846b173e0a0c69c87e51b1636942f8800b082627ac2078e611e920ee459283c5164e0cf478b8f290bfe2bc47ba831d1142085c14c8256827312040598a270b020bd412585e9173e0ee4093821d077e09546c18d8f08d60a0c69c87e51b1636942f88f4915de2bac0058413164a0f14593833d1e2e3ca42ff8ed715e23dd46e0833713d6103c7308a67063a2284262821704360e6c08f82970532365c200898d0876392c13383dd02f62b6c2d783470ae6259c30781b112de04e42e6c4af10e916262628b348903049c0598af5050611ac21b81870b99060659384c9103103560a4885a8167049c10e8ed70bd22bc47ba824b163e39244d48f4903020efc1e283b9173e0f4c5938f29164a3c5c19e8a8909020a3c146818b0c1a08ec3b5862301aa2bac57782bd0102272c4e28cb30a3e398415a84350b02252425382f51b2e002c12a871b1b060a844ef8d8f10161b442098da3113a18cc43a8db9029212ec25784050166284469c84c504161f942a48dc10c09120658f818107722c9454483c5164e0efc4d48127043a17a4125846b15d62bbc38d8481163e0ee45928a89078a2c9c5cf83bf13522bc4125846b133622e431180d50ca2131428f82e500aa20fa240c9a114fa040c2d485a11242120445086330d02150431486df0d9e0f821a3c34b068e18720c0caf10302062c57a837a83030604093821d08d62bd423f81870bd22c7c235847f0b262bbc5758179108e2c9454489a915e2092c22a8435164e04cc1aa871b15ba1624235882706f6036448d4589934229f408188a10b52))) (q (q (ReplayFast.packedGroup 6 0xee459283c5164e0efc5e08aef15d62bd43df868515821cec22c858704aa16cc40a8a5b0e461d740f88228800f0ab45788b2b06c6030c4bc8af505e6289c2c082f5001611ac69c87e51b2201e453389c513961f6c4c9899907722c941e28b270e360cf478b8f29077e3d245e08aef15d63b5c6c18d8b02960af418681b1094e05c40d8830d068a2c9423588150cd6099c41184010e7e0b5402d82cb14ba296c1ea86d10706001c295895f014213141ae42cb8b6621d425d84af065a131447341718e460a840b88e4b034615c412d898d1b820352156cb1514c61c343e189dd0b661fb4165854684332c5c664805701ee160417a800b043217fc4bc8d39162a1f943e18d91030e16cc4a9819f059a299c34282671b06362c156800d057a0ae445f8b150f862c9439182a103d60b8428d8bdd03921a1a170c7c30bba07ac4d6823b0cd62bbc150851b0612182442586f504fe12e41d642ad9b4a17c44c68e6108262cac1e28b2707722c9419e8f171e520f441df8f491eea15cc06c843b053e392c2028dc1055a0f746cb81ad01a90ae657a8357107d0ab6518831c84330ee459283d307a21bf446e8b150796245c438857301b219220f8c58f0eb5068e725846b14ce3d24169898d1b8203520b8c4a90a3e0b6c529414b9656289c2c082f500163644209846b14ce17fc73089cb068a0f1459383b9164a0cf478b8f2907a23d247ba857301b2015421d88a1059a370414f898d1c9627b46cb81ad01a9030e03c89c50fb6264c4cc8af116560d8c1dc8b25078a2c9c38d83d307a20efc5778aeb08d62c7c37e88dd0e92208458a851f0ca20b9402a8573086a278c15e81a31292184c26286d10b9901e65788b2b06c60ee459283c5164e0efc5e08aef15d62bd403c823b1352268c4d68b1f162a25e458b87db01861efc3428ac10e7609542d9893514b6052a061c0c30d7a2bc4595836307a2030c15d89e315ea0f4c21a84a700f208ec4d68b150ae602044d480af0cfa34e458f8a270fca360c6c5858105ea002c6c88979162e0bcc4208e4b13460ee459283c5164e0cf478b8f29077e3d245e08aef15d63b5c235851702e22c5c28b87db164a2b6c53b85af00b605bc45082d304322c9410687bb0f660f542d9883903e2081437b42198c4e156423a896704ce150c1cd876e82e305c42d1859f0d0e16cc25d8dc1065a035450c8dac82e32cac15d89e3162e1f6c7a4846b12422284169898d1b8203520a5c75d0eb503562098da50be210147ba84f6818701e411d89a91c962bc45958363163e289c2c082f5001626b458a8d390fca36442098d831b1636942f8840512f2331c58b8af50bfe32cc1e28b2707722c9419e8f171e520efc7a48f7517823b5c06a8b170fb62c9438d8a310b5e0a84464857d100e030c45340d59d66035440a81611cc213bc32286af081a25f41fa87fb1cda3a0c35883031cd2394c6e089c281ab2c5c3ed8b250e360a8446485a9103a24d40a540c392721a1a03ccaf116560d8c1dc8b25078a2c9c38d83bf17822bd44818907021e1c8c15d857307f6245c58b87db0a2e01e412a87bf0d0a2b0422c891f07d901e61b18af116560ee459283c5164e1c6c08782bb0ae6241c4818723077e2f0428b8219122e2bd45788363077e2cac1dc83c5164e114c23580d5120e240c3918bc115e22cac1b183b9164a0f14593871b021e145c6c18af5077e114c513858105ea34e43f28d9112120f4415d89e3094e15cc5f388fd067a3c5c7948f491dae02bc2158dc102e202842d1859f0d0e16cc25d84af02921b7419684c514220bcc03c88e7018a030c15c40d58876113c48389030e462f04592871b021e145c513858105ea34e43f28d9112120f4415d89e3094e15cc5f388fd067a3c5c7948f491dae02bc156836315e22cac1dc8b25078a2c9c38d810f057615cc040890712061c8c5e085171b062bd41df8453144e160417a8d390fca36441e889e317ce23f419e8f171e523d2476b8dc102e2168c2cf86870b6612ec06a42ad8fd202842d180790b3e1a1c2d984bb095e052419684c51422239c06280c305c20ab23f4cd8316560aec4f18dc102e10fee48389030e46043c5f38b25162a1f0c0f5851b07f6247c30342198e1a086434341719b1636942f8840b082627ac20787db1eea11ac490817114ce228416d82d3131a294c72584f789ee28b2229cb25163e2084229479583fe239a18ec2bb07260c7458a45f580ae17d21b1caf116562bd41b1818b116612c21b1caf116562bd4057846b108e11fc0bc836303621db23c0c25b059d0b8638d80590fb60f8425488c90e12043c3838a7d04ce15c205fc9e9146a0b8405f898d0b85055e10a81568edf239c16b82091071139e147828309ce08ea3b3c7150c5d1d263b78b1e8e7b278c47d46fd963e26e44688b1e8dbb2c9c58a87c30fda1a1c492423785b608da369c8c911151a5e2e88cb28c8f1a5c3234687964a167c318898f0a8d186641982a0856f0b5c2bb82b68c272c7c4d48a8907b6277a057c0af15e22caa302c1a105450f6e58f885f07b502ae05581ce8b3b026c4d5455d97821c12260c215098114d62c984ea81d717a4075431588a21102075c73b0fb61c12059c7db07c102be57880eb077202bc0c58af50d4502be0598b1701d62bc457a839d095a0ee402b88b3036202ba06cc17b14b1) (ReplayFast.packedGroup 6 0xefc7a48f7517822bbc5758ed715ea11ac38d8007051e0a0c14684330c1a2c7c72486fd086a214c15e89a910422c54659874907b60afc328891701020ad40c582a113be139c4a4827d162e1604253881102c2365c73087db05ea227412a86d10016360c2d988750a5e1a846c78149097612bc6c581d1018e131410585491b8227b2003caf116560d8c1dc8b2515ea11ac00388531a720ccc17a800b07a237045448b1f0b2605ec72583c5164e0cf478b8f29077e3d245e08aef15d63b5c51389e30fca364403c899d1336265c53380af00ae0e744bc8953033e0b3458a826705b626343e181eb030e13946c18d8b01aa2b6c43b80c2815f2bc4595836307722c940038a891c962bd423588531b8234e419982f500162c7c51387e51b22104c26d85ff078a2c9c38d83d101b20af403c8e610d5e266c4ce817b13c6114419e8f171e520efc7a48f7517823b5c0578b17198e03ac6c18d8b1b4a17c44f587fb1cda3a0c358814b08d62c7c5338e4b164e0cf4794856b05b60b4c4c680b301a9052e58a8cb1107a10344be89c31ca639a41818eb30a5a29dc1ab8351045502ce58b87db164e2b6c53b85af02ee201c15082330186298443b407995e22cac1b183b9164a2bd4235800710a634e419982f515122c7c51387e51b220f440bd89e3001637042c98e4b15020f14593871b067a3c5c79483bf1e922f045778aeb1dae01e45788b2b06c60ee459280071512392c57a846b10a6370469c833305ea002c58f8a270fca36440bd83d113c611441e28b27067a3c5c7948f491dae02bc4bc856b162e0b6416980eb131a360c6c580b313960352059caf116560d8c1dc8b2515ea11ac00388531a722a2458f8a270fca25e458b80eb1b06362c05784510ad60b4c16c898d05b6392c6e0833305ea002c6c8817b07a2278c2c98a81078a2c9c19e8f171e523d245e08aef15d63b5c0598af116560d8c1dc8b2515ea11ac00388531a722a2458f8a270fca25e458b80eb1b06362c05784510ad60ccc17a800b1b2205ec1e889e3078a2c9c19e8f171e523b5c47e81a2816708ec2ed83cb01aa268c58b87db15b616bc403860f01661eec116884a81670f5423c83eb156e0bc438e879b083d01e658a83fb0f8626b40f5823b09ca0d146c18a671b1601e476b87af138a229406a4079962e015c4a982cd131a035415c400786c60efc5788b2b07720f14593814b164a0cf478b8f291e923dd45e08aef15d63b5c57a8007133a265c03c8a271a7216043f282f51b22002c20980b3162e25e458a87c3030e16cc3428d831b1636942f8817102e61d1c46081bf116a1b3c2028dc107c21de43b1819a82e70d8c1df8af116560ee41e28b270296001c03c80b3162e33245928aeb12f22bbc58a899717821f0c0c385b30d0a05c47598a270b020bd457a8d390fca36446c18d8b1b4a17c41ce800b082617fc38d8f491dae01647258e6112a6067c202826705b61abc0b98b15164a061c2d98cb1081a337c66e81950cba197c40f89690cc22adc4978b37119a181c2b086d703e105c65788b2b06c62bac4bc8aef162a265c5e083c5164e0ee459287c3030e0e744cd899d077e17544a9819f04ce0b6c06181eb0a421c8c303822f10ea2502061cadb08ea282c20f40b395e22cac1b1800700f2289c2c082f500162bd469c87e51b22104c2ff8997133626741df83b9078a2c9c0a58b250e363d245e08aef15d63b5c10c87db15e22cac1b1800700f2289c2358af5133626741df83b9078a2c9c0a58b250e363ca45e08ed712f202cc06182bd00b2087c3df868504aa2054150872302e1087e73085ff1c96160417a800b1a721f946c884131b06362c6d285f1080a1abc7598cc7164a0cf478b8f491eea087c0b387330c8a37044f587fb1cda3a0c35883031cd2394c4e1897d0ac2103420a8cb30af6353210fce4b082636942f8840508d6299c59581b1061a2c9419e8f171e923dd40d188a100b6141434382ab0976001429b898d1b82365c51640b395e22cac1b1800700f225e43ed846b133626741e28b2707720efc5e08573057601546e080b3043e1d1c2d085a9103a201c3438940843f2bc4595836315ea289c2c082f5001611ac69c87e51b22104c2ff83b9164a0f14593871b067a3c5c79483bf1e923dd45e08ed700b20a847258e6114ce228411782d304aa26346c18d8b13da365c0d680d484332c546588a630e1a1f0c4ee883d0b661fb402c86850d0e0aac7258e611b062f7455b83371b163acc6d285f1080a1abc0b9840d198e0e744a9819f04ce0b6c330892f130613ec46588cd0dae18ec2b081f185de105454a8d4c82e72c9c592833d1e2e3ca47ba897d07ea1fec7368e830d620c0c7348e531b82270a0b8c1730c4d052e592816502d205b43408a610d22088410f864e818729dc02d817701671f6c592871b15b616bc40388a105b602cc117823309de2832059c2a11192168449d841e80f3265c4cd899d15e22cac1b183b9164a0f14593871b07a60f441df8bc108d62c7c410810300b213bc15e85a10ae6036422b88a10a8218a41e585250a4e19242cf8b150b661b7c43886cf01662c5a003caf116560d8c1dc8b25078a2c9c38d83bf17822bbc5758ed715ea11ac03c83451332264c10c807913322bc4595836307722c941e28b270e360efc5e089c5000e1f6c5788b2b06c6)) (q (ReplayFast.packedGroup 6 0x3c00b89e282bb2c6c0ae85ea8feb008c00e82b888fb2c9440d8a5f0e1d0d3e1a7847c8fd735544f047e9962e178452482a08fcb37044f5470f8e1e2c923f0c8ad141d1eee7ba84931ee51ee6076888c8f5f0a1c11a474d8e9a2c923cdcb2708e229d23cacda31b711e2609186ac869b2cac180834c86eb2c5c3f383748c0b1ccc3024787860212c416e478588ce1bba3c0c4d5025d1dbe14d872e8ec7241c4ee475f89aa108a1f8c3bf02be0fc4331439b87362cd22a8c55116551d6e59584c9016d076e05181da8eb3097c3774749920e2002135cb27106a09b4135837c88df1f0423746a58d4a2c620efcb170b5e1f6c0ef44e585561e642d3878883bf183c4e581df09c91cfe40782aa84231f6c2d7821086cf2c6c02b8b1b02b211c41b3473d9632149c31642599656132c05b423984720962166c2cd16311c7e3958b1888d30a8402c8468857f1a0415f400988e600221ffc3ff075d12e604684b109711c565908e6112261aba387c625178a18ca386c46b10a51bb62b98af116550ff63ef83fc8dbf11440f1870b163d1b7624182dc88df162c23746d78b160aaa368cb190e462a2434288168d9f281c59546c59366244421446a7918e03944e680a6818f06740634443889611ac22146a58a4e189a343c8d9165119ee25688728cf30a0c48c8b1b08d629ac58c445d83fe19e40ff81f908b919e622e81fb054519ae3dc847e8cbf12ac3ac4193843a064a32ec6850b1d195e14189268ca7104c26d44c78896131a328cbcf0c59130666383931961014658d817b00a21302201cb2708c20f14201423f847e1f8212ec02100462c84141842d04ba11844804551899215420e3c785038e1df2324cb190a4e1ff22e6c14d00b21732322cb1b0a721c54232463b80a62c8231bc5a712de259a309cb290c1a11fa307cb170b5e272c3ed85e90c1d18160728971014d11a645483ac88bb11742348b34806f00dc19245f196420e74132870e8bbf2c7c4d488dc8bb73c5c75f86c907c628e21f2cea71d7e1b2446786d507ca1a9a2eac1dd1d95173635e871e8b6b2cac50e849a8b6732cc0648cb08b43119c219458f96321c8c31345898fb202d22c3cb29051a211a25fcb29000e2c620dac4bf0b1106ce0d981b50c190ec615a83b0881b103458c458591f62caa2bec5d10b1a26e431b857b8a4e1f0c3084571854214fc3af456185ea34e419943ab962a01141d542b785060ada100c2011649031e0638b1a817f02fc590454f8e7a2caa2a3ca691651115622a8b2a8a5f14bc58c45438f862c72260c4c116350eb64f883ac865b1efc196419b83362c82115c22b1641035606a8b28893b1274595453794ee2c5a296ca67164114ae2968b2a892b288c59240b79656153c24a4099860e026203dc0b900f5022604480b68a471e1c3c2451781160b72282c01d0032029a1b2c023003e029a167c9a50ca503ce1b5872f01e60d9201ac2cf006a187227dc59f055620d433242cd8f860b3227bc0d90add0cc6340833089cf2adc55e8b3689cb201c15544dd84960c8225bc249096d12e611e832089532c6433c88168333069419840c78056066402780c688fb1f0432b847d0a46162c2cf447581160dbc192411b89da046c31a44578a5e2c62229cb190f861adc2da42cd96321adc02e407f9632357c6b087eb059a114c03f8457163a2bc4595445788760a6c14b84830602115a03fcb2908a605ec0bc847500fe2bc458e407f96522cac2b9807f163210bc58e8d5f1ac20b343f584b109060b740038b2088eb2ca422986f105360a5c1b7817902f611d4217845688eb2c745788b2a88b32bc459544578962022c19544539abe2c646b082cd085a2c8221acb2902f20f4c21b44339652112c1dc86f0883f238414e40998106026220ec44108332bd458e43fb8eba1cec37b43e59e823cc444c88d707c707747674231951a08c21eec4bb156226021e5c6c516390ec66a58b1b163234e41de89e4875b204c43643899086029a1bbc20903fa07521b1c091011a138a1aececd0abd0cb6106882503a10c76216819e861b07243f84037806e120a020cb15071601042ef430984961fba181c20d03a90816121820485e70a8c216825d1201024e33e848305ba0ca404583b080f7024c03d42f1962e044c52642e581361a9213dc24304f50b8648b8a6c82af2c6c235805702ad08b611688ed06ed0b76448832285b7362c6d28418859b1c640d08b1a816f0dbc04b8113016d0b2e124832a857f149c54486ec838b071437b410b962e044c08540a79abe358458c83bd16361fac302408f811e029c43242b989062232157c2af163d0ab65288b2884fb32cc58a8b17199220342ab42558a4a212a119c73113f508b63ae88ef06ed08ae1ce838884431614494413991ea04e210fc6e505ba030a069c0d3037d086617587f4840715641554201828e0f8c1f2841d0fe507c60a38201039d07ae10e8202837f02ec32441a3964a207c13c419b85a61e020c3c1ad1b2d05de2b286b282e7137417940d58026005c06a417185a60b643ca416193c61db20aac21b0011052e258808d071610bc19540d587a629a2063c1550545030e6d58dad040e26340fe82e310c102ce33d8058815f039439982aa81031efc342862a80f32c943408a610b65001e5788b2b06c60f1459383b9164a0cf478b8f2907a6) (ReplayFast.packedGroup 6 0x16fa0a1cb210c1a17c205ecb2104ca254a05acb2908c610d204fcb2100ef01dc4f788b1077e1d6a03bc4cb13de2cac05086c3109216b438482bb0b4e22c4594846113e60efc03b883f13c612c40c58b1d07ee122c1e383b7046a110458f824b1632114402c83630e9a147c1d486810a82240203bcb1913de2cac594818b140a27f450184bb0e96132c04f89ef1656028436188490b5a1c2415d85a711622ca42308a4713e627c41df847f0cd601dc217849f07f20fdc58e888f13c60f1c58f85cd00b2147c02d862f0c3e24042a082270e221cac0c98522813f2c6447a84cb12ae0d7c36185ad0ef21dc42d3870909e2027c0a18b15017a150c33b80bd016919de381815c89e30994361839d165211845228a47147a2c6c27886b900b619bc45182c70fe22c7c33b837c91eb27bc59586c30996028442448f38f8602d22dec4c904ca16f21afc6c3099627bc1ce82651656132405085af06bd2126264839d04ca0d7a361cb170d861c242d484ca8d8722c4424422596361b0c11248f1860213244f184a090932c5c4788a3d16420efc4f78b2b148e2c74594884911e6062c3ad48f3802e004c59484f70cd60892478c9ef077e0aec22a48ef84960f6a424c4611641064642487c30321132e2658a4714822c7447788f10e961df444087db163617c458b48f193de0efc47645f58bea2482477cb21165227bc595818b077e23b659584c90931132e45884ca91cf09941ce8594899727bc59584cb077e06b405b408181022c62470c9eb00e51656590860d0b2a0a721d9cebd11320ecc46b48df882a27521d3c057074d237603481048c9f1e7432748d99b2e2752440c7d90ef91c9e53087271261180658f852713661802363cd9f14ad0f764f1887e815f02bc58d8765163102be5908b29050600e472586c716562bd4219846b163234e459283330d0a2a2446c80f7199202bc59486c716562c8457a8b191a72236407b8cc7072620e4141846b0072392c2198b2515121a143df80d501320a742b983dd04c229ac3a688810c4d02be3b280eb1a9a15bc21b8d55164e0efc4f086f906fe02ba07bc0f713c225dc47b8a1a91b32ca43638b2b1a720ccc6e08379035a2522468c52f1aaa25dc40e8d3b1435233658c8d39077a28ba2ccc40b0b310de62dc85e1082615ac1bc48c19d0a261a426ce8513111ac674286b08d53213435448bf909a39ba3fdc7fb0d5122e63fd8e6e87eb36dc1fa48b59b6e270a456cda31b7515862b08d8e910715846c8400b8ac2002a17ac2f51b1d178617a8d908b730bd4005440d881a16e22dfc40d0b7d166e2068d8c856b0ad42cd4581856a160207bc0f70b3509be1378b26856f0adc58f44438506110a2d0c5a1165115c62f08570828305e40a0480390062c6a237c46f1629215e42b8b1e847f0a0411f46578cae2ca243fc945165517360a985cc8aeb15d458a44d189a22caa434c8851106189a3f9c0ed049d0eb642e890b07591a5e34b8cc88d8f2bc458e465d96321efc32e46538d8e34e46b083330fd51666209859886f327ac1bc45998b320de2297c0f70b01115e1c582430fdd00e659080391b82136c2b0800b0ca61fcc2098d8f1b06115c5788b1c88af115c5958b1916522c743ed873b0f7e22c429780f7056a331c65985d107c2211c33c4457999203dc22b4859999203dc22b456b9b2e17f43ca4245848a15aa3acc2f50ca7002c6c8841285ff0bfc3ac40398072370426d858105ea002c20984571b2100e607b8cc700722ca469c833305ea002c58c8011001a036440e8dc11b22194a403c5611b06002c6c784128fe7365c00586a1082617f46c18d8e8ca3194458c466d8cda2c62232c84b02fe11922f9c86910fe08ea25cc8071641072e25c829c8013086c1d280088387070c0e58782848f0dac12345cf8426086c3f943a9963e187c300824b10b105462f985ce82872c5c02b83a88283050c0a883d3028122964e5823a85730c0415c4327864e2caa2eacbc107c1136674f85f30ba907060e084d891230efc21b4877962a149c0e446f98e761f6c37c45938b2610ea274c4e9164d1a2643b8b1c894312c445883c50941172e3448e610b9502a604680a890ef001c3b28b1a90eb2bc458e48738b8612de28287330d5912461c584b688e320c44f1415d9636015c238815c84c32c9c130849090db001c58d43b5965612b41da47e395b624f21c8c7e307211946328862e8cc3206c330837090c3204c150485b962a162c271480380ae143a0c0c15f0d32237c0c04575900615d203ccb25151201e2423c0990ae520e62358435085d053658c815b029a2a2428f858e8f4b11442258b2516321f343d2425996562bd40d68259078a2ca2193c3c504b101ce7308b210d521abc4da87fa80df01cc037832690630e2c25c48278496188a411c8231631207e590825f103d208e3e18b1c8e9f1f9c3a7481f8516187213dc01d04f5207658d8d4b077a1faa2ccc2db13d50c3618685988fc308543f044d189362e7c26845178906145c15143b1876216fa40cce9f1cc221343548e6d0aca20c478b88188347139c0d1447388e625ca40cce9f03ba28ca40bc2830a5920464ac8b2890172c6428d884a8d531aa47308e6c830f36e40c38da2900f015c235861c900317ac2c387fd002a278a3fecb2908d6184a20ac2b50829035e06b80f08bd7))))) (q (q (q (ReplayFast.packedGroup 6 0x2caa037c06f097e2c8216bc5a90ded0abe07b84c105690a6e1c9884680df2ca42ee8ed71c962c7c7948b2700ca1f0402d8b211cc211ac14185ff1b8201bc1578b2880df365c2fe873b0baa14f42ae8af51e921bec7ba8433102210ec4488b191a7235345928f1706320ccc0058d55067a030435080c906022284169829b052e01bc44189ed032210541c68cb0855f14f4067406f93c2089c15a80a7198e32c4037808881932c64323873b164a2b6c457812f0eee0324155859f101e1c3a12acb190dea178a101c5a705a108064f4884c83331c3c25d84dc81df0e2c04180ee83071e343bc40bd9ca602f20adc9d90d4e166a08ec60513b104164ec894681932c643918618818306140bf862c812f2c5c04b811d020d02f645f846280cb1f6c5788065051e016c05e8b1f16422cac5948301043a1f0457a87b501aa035c59283b90a96161c12a40bd8e0235340058d39199203dc441841314362c5c5788f7516563d245948065051e2c643e0805b1b822bd43da84331dae2c9478b80d71c96136c5908e61017a001c23585ff164e3ca474f88a10d5e0cf4180856500fe1d5c4ec856b143e27ac72986950f1a118c038ce9f07c901960328af1165501963ed8b2903060c0410e87c100b62bd43da8af100ca035c592854b00e205ec0bc8255164101c61808af116522bd43e087b501ae2c9414983b91632149c06089b3162e177410e805b16420e740f280c908a224ac0ad885b040501965788f751b822bd43808d4d001634e466480f71106104c50d8b171e922ca40c183011d3e087402d8b1f1c96136c038817916e201940828b2902f6098c47841058eae15ac4f587fb0aca3b5c5908e61073a0a0c2ff894d0a12285c03f81050bb501c658c818316522c7c18c8af10f6a2bd458b83010e02087402d8201164a2c84287846b073a0a0c239870d033210ec01f8509089e0a6c14b82d7094a01c212acb17073a0e5c04d88dc81af035c58c410593b23a9c50f869480cb2ca418084ab0526152c2d0806900ca041416e420196520c041dc86870a960a2414389e283230c044ec8d610a0a0d9425886cb09060ca41218516831f2ca41e28514819303244d583410a25041619a83410209060e58c8b29000e2c8206bc68507ed032606480d682b7060c4dd41539512180208bcb2b09920f1424f4113873e3d2421340f187fe14c2067c1ad129103064d985dd043a016c04884cf0c220304067861701e103be12484ab0641021e1ee8b2a80bf054c0ad819080670ee41e28569164900b65928113095a00b458f83b9163a05ec58d8b19005e00a401983cb055e113458a85dd0fb21e2c458814f116500b658e8bc115e22bd4592811302f62c6c58c83cb04aa044c59284ab163a2bc47ba8f4917822bd439583b91e322c640bd8b1b1a720ccc40e85e10f4e352c00584131b8227ac20783bd005e00b4014803307963b5c07787d90eca1a646c1805f163a2bc457a83b680bf365c1c8838b070a0c4c18d8317071e39242a582931d8a1fec730874b029e13544a68677041a071c6598675082a157c4ea8e531cd20fe405f884d0d6a233c1a684a3098a3ca40c78b21010e045c1ce81190402116c02f418f962e19142d8818f1d660ecc3d44391963a2c640bd8b1b079600a4017811306c61f6459283b915ea2bc45e080e112860f8212acb150f860c042a5874b145103be58c8b1b164a0ee458e8af515e23c646e08d39066620742f087a713d6352c00584131d3e1dc41c58e4909b61fec7308565129a03bc2af8415143632cc66487c30d9a1d2c36740ef871639247298e9f1dae12ac58e8af11eea3d245e08af507722c645908e610ef203bc759834d11660c043ec8f290e96252c14986770a0216c41a885a704aa0bc420485c881df3af47308e9f1dae2c745788af5077234e458c86ab0aca1b2446780ef082a286c6598cc90f861b343a586ce81df0e2c7248e531cc239a41c783851dae12ac58e8af11eea3d245e08af507722c641de8dc1069a22cc18081dd0fb21d2c4a582931d9e1d046cb84c511ae360c4ea80ef07211dc658d8b1d0fb21dc459247a785b61d946c14779942e20b4460455f877a27642af4771963a2bc45e08af507722c641b180e1029e1b3a395cb250e562c9c58e8af50699157e1de8dc10eca157a27ec4fd1265157e6c1836a82a305442af472b95e22c7212acb19077a370469c876504f9044e58e8af11655017658c8a8900ba1fc412a82aa810f2c540898086871b02343d34329865222341918b1501220e343e086068b9339242e4893f11820f92383cb2108c2239a381c56b1b060b6a361ce5311711ae615088a910761c1a221c3b9088519a659289f10cd1136672a85c882a3054426c45939652218c5cf85928d4b2c5c4e585e901631f6c47540ab816202aa1e5c17d07962c6a33bc8f3163918be47f8b1f0bfe2c8230fc91316410fe61fc86b08a870ad440e8d3a89e30ef4265ca1b13a9126e6a588d0891718144ea446391820fe67308e68848b2c7c16982448593016416482a083eb2c6c3ef86b703e907ae3c181eb05a10c660a48685164a12ac18c43f796322a2435243b7965606b443f42b5856a27844bb88f708290ea625d8ab10935031e0638b1a86d7251c49988b506bf13f446c4235962e331c41e8284844f34e407b40c786de0dac06341939a72) (q (ReplayFast.packedGroup 6 0xa94154880486df02f42b280d083532c542ee8b1f09c626cc2e6858310c2095a04bc231162a17743e084e3113e1cf41548091012e06a4496433995e22ca41dd83b9060222c42a5858713c5085e1d38b16841f0394399839083d3083c10b81e90fe50ca60b2816b0c5e0b0c211856306de0b3e26a889684ab337c32d8cdc830f1f6c3f4417f9b5a1e746d5416f8046008430f416582c60594317416b82d605b4317412d8032006c30f407d807e2bc4595403f807e06b403e40d19e2e3acc0ee8a00818334e415a407d825a1f6c01f874b01d62c841cf8b2701a216bc50986f702de05fc58f8533165211ac3a58801077e01f435c82bd0af218343a88753102203020b7c03f073e2c9c3a5812d01a22ca40758b2108d62b6c3ed8423030e03ac32b816e830f2c7c0c2818b1651061623f881109d60efc23e4139860212ac1ef8449052613143dc40d181a23a7c096839f164e1be45948b2108d603ac65985810b72365c2fe86a11e9200fc75981dd027205940c2853902fe18bc6b08e611a9a39246aa89e10bc209540c3840f0ff625342b28a170d663af476782cf16520a3419c42cf88fe13ac3dd8f17080e3b5c4ff413981a20c04096839f164e1be45948b2108d603ac3ed803f0e962c5402d859f065204e40c58b28827311fc40884eb11420efc242847d0e161c3c58c84230f320aac5e28abf1572092c5e58ad90dee276c39387290272223430a8621166e0dc41674329807e04b459480eb16420e7c0688e6108d62c7c72585ff086e34e4249832881a32ca40688b20873f04b459480eb007e2c840c581e68723241405343299d66077474f85fd1966160415a85e1030e16e46cb86a104aa103c35785650d662c544a68a171d7a3b3c76b83011eea3d2446b8425131617ac13a41899dae2bc40c4412d807e06b401f805b16420ca458f8b190f7e1a1454480c1025a2bc459483c50b0e062c06a83c508a904b65938b1f1a722ca458c8007196616046648b15044e17842b585b908261f942078e490ff63a7c2b28b17062602f43df8685029a1c6c578839115121d2c096817902f61574217821d073a26ac258806706b61bb424f412d95b62c7c594846b0e960d041cf83bf07721ae41bf85ad02590e7e594846b031611fa1c8cf751e922ca475981dd1d7a1ad47678ed711ae10944c583b90776161c4f14339965220041e889e286532ca45908b15007e2c5c1c984bf05e306bc217847084eb03bc2d042558bc2061c3f241e391ae3dd44a840f196422c9c2de879b028500fe01f84bf164102c60588b16807f03c401f8b1f164205fe594817f030a11ac1418b190f7e1a14060884b079620420bac36513f503c601f817516522c7c58a805b01e20efc18081db162e078c578825483c72ca4590846b0506228437c80eb0b3e10ec0f1829709760ea4446833b066a100212ac0cf1651076e1c9833881e32c845948b1f0cf22ca458f8b21050611ac58c86850f7e1bc4538885504aa03c20b7cb2908d62c6434287bf0df21cec3ed8adb0b5e1c6c075859f08461bdc21b8853077e09d43878755101e15e44db858e81e305bc07883aa834309cc3f14175965200fc58f8b27031e05ec05a8b1501d62c5c1728263053900fe01f8b2881a3001c58c403f807e0c042668af10a75032e58c87bf0cfe1c7c27786bb0c5a22a42f940a19b1622ac3c6403f807e11ac590403f8e760ca45938b1500b62c841808b190f7e2a2434280c104aa0e441df83b907a20f4c23e84b102ea1e6458b839d05ca21c42ca80d90c1a0a74178825b007e235402482a3043a011404786f70ca202840d088b7032e032c06881da87232bc418084b1092d0de61df83b908f90d0639d85a70f1e07aa083c8a9020d05d637c873b0fb605d2194cb290602132425043178c8e1ae2189ccb3056a2c54406859b1b82287a16bcb191a72039426542c9860201942648b29078a14f41aa41e5821e0b22032c06516422ca40038b1880cb019429e8b2a838b016c0af86ff032d06267ba807081931cec06441078afe0a82079c1c7055503263c781c508dd019639d806480df0f2c06b40658bba2bd459480650e0a2c84235830100de2c9c4d9834101921be4079810682eb2c94385847d0ebe0ea2083cb250df21f0458c80d70a4e2a2434281750182167c092863308fa204c3cc82d70da103ce0378b2700ca110c1dc83130fee0c5a064cb2116520d0458b8107164a11ac1ce8cc90a5e3d2403789b300ca1c141808b270f822c6469c80d70c92149c544868501ee05d46a680c10bc2286c2b5812508fa03240c487991d66370437b853d06f227ac0508f751dae206450f89d902b618142d980f2831333242978d3901ee17842b587c1164a19246a68a1b16322a24342873d16422c5c4d98b2708fa03243cc86f7014222dc1d38dc10a7a0de44f58f7503121c7c155858b0caa15ea0c4ceb31abe27643f08ed71031049634287c1077e1c24448847f0b060a3c3b5827114060fb2083cb17073a01bc4d980650e0a11ac1808b270f82016c2558443077213ac0f2828f16321ffc22284491256149c0c486230f32092c37b832901420da41b685cf08e626ac083812511350d06594853d019d0c863e086d712fd0c6e2e58ea6862f1e04149418983121ef2189cb29136611ac0f284eb0ffe2c641478601125622f2037c06f0a7a) (ReplayFast.packedGroup 6 0x189c022803d02ae18340578af116562bd42c3842f0962260201ecb210106398469c8333199203dc2f08b17101a2c643df800901ae32cc2cd888915121a140db86270cda021c0a6871b075a0a842d68bc1020e22a456d833d0e7616e42098b29000e3a7c6a68af116562bd46cb8313013600f458c87bf00122a2434281b7029a021c38d88a915b61cec57a8af11782027c18b85ad0afe0be4155834d06fd00f617c8183081e01cc79482ab0aca00f458b8b191652001c2358af11eea2cac57a8f491a723b5c4378393086a20e44348275050608ec78b886700e201fc04c403d9c92394c73483791d3e0ccc66480f70bc22c5c406859b111216e4209809b081e01cc2b28d971cc22b6c02b8b2908d63dd45958f491dae041c15082bd0b5a0be4317803d13d21ad47538ebf07c6176c46b869f13ae26bc03d8d5f035606941ce881f0272036421f40cb81960aaa060c08715b61cec02b8b2908d62c6454486850f7e0be40f58829045a1e443aa815f10ca031c2cf82ab106a206c0c2837d144a0a3c1418277052228ec07c80c0818f2c642928792815f0f442b980d9037d026603d882a81072c645948b2115e22cac57a8b2701321c94145808281332c8458c873b17821efc1f08b27162e015c594821d0e860e742ce814281072cac5948b27078a161c5958b2911e22c9a03bc157013201da03dcb17101a33246e08552801300245944077964e0f3c130829c80131164458807700122c9c0c78b1e80ef2bd40048b1f00ee0e4c0bc8b27078a2bc422a407788b200fe0438b17139602bc45882c9007d0026590800900f62c7c03b8b1915e22cac14188b10e4901de58f828315e22cac07280771632031c0438af116562c7c00383c707160e4c1e2828308d605e406c842f010603bc06882310839034656d8b190d0a1efc0db80d114be28dc11487990405039645881e6818f2bc45958b1f16320f1c04c80d90eca057203dc087162e272c5788b2b015e22c4164803e8013031c03d88b116322c840438adb00ae2c7c1c9800707161a143df828308d62bc459584371022195c41c83bf053615cc1a0808301a2297c004822881a30664318407b91622c7c59080eb15e22cac58c8007018e05e41c9842f1eea039474f8e4b163e00e46e08d39066621642f08b1902f203442b589eb0ff615941c9842f04ea3c5c7a487651a9a332450d838b1e5217fc141833d1dae0f44215857310ae39844a68a1700e21a5450f89e313b201ec05340e582c22c7c11e85b681a30e4c04c80d0818f021c5788b2b162e272c45880c7015d03461c5842f039502be58b85e90a6d026e6cb85fd0d8d021e5788086812f15dc2c9408796560c044588b291656021c1e284c906a9021e59480871656033a043cdc10136331c2978b190eca353411385e10ad627ac39d811d0fb617a43df85d51e922cac4588087024a025c06880af1eea3acc76b8d391436064450f881881372ca4458809701a20e4c0728b2a80130e4c180846b0506015c1ce80d50cf210ec1e881db0ae6113c223887109121214041809b00120b741b683690221049658c8b29000e2c8208ecb2901a22cac04b8b17072622c4072c917165615cc18084b1107e23944f181af050e1bbc11e833b0295021e45880e501a22ca42258b2b07721cec3ed855d08720a1c144808681cb22c459480d11656025c58b839308660a1c04340d19656034459480ce81a32c847308d3906662c645958b290e7604743ed88b10eca35346aa87bf0baa1af47a480eb164e1be40ad8301163e0ca42358e9f1b8239242fe8d970b721a8426d8f750d5e15940688b29165611ac1dc86cf031613aa068cb250d0a2a2476b80d1142e25344f5856b0bc20ad44f08cb301ca1ccc4d98527024a0dfc190415b96322ca40038b20823b056c4588ed703d2332469c8b190eca353450d8dc11c9217f46cb83330b721a8426d80f70bc215ac4f587fb1d3e15947ba8e61129a3d2474f8eb301a2206408e8a1683d32c8459588b116520eec1dc8587010d06a624585c282b72ca458c8007164104760b5816f023a287a0aac3a102a9031e164807c81830bbc3ae409d8f6a156204bcaf1012e2ca457a8b2716560f14264830106a9025e59080970eca2c6204bc09715e22caa04bc339164a3d245948b19000e3a7c65885810b72353406085e108262c543e08dc115e21c6c7ba88b1059206a41418d39082a025c075806f162e3324725815b09b622244f587fb0aca3b5c1d58a1f017a034413185bd09ed025e6588d4d16320ce4592871b162a177445882c9035234e420a8b2908d60a0c5788f750e763d24003830101821f046e08437031e10ec2278447012e1f6c2ea8191073e02741d384cd03d10276594844f11620c042358473074e1334063824f013a0ea40f640979652111c2278cb11a9a34e420a800706023a7c2c085b9018217842098b15162e33240ad888913d6103c76b80970436084c3f080ed0d52159406880bd0722392a04bccb10b02353406085e1162a34e420a8cc902b622242dc841313d6103c58b839d00ae2ca42278b250d0a001c1808e9f08d611cc4018095033a025c43e8e4b143e1fec1b743ab8602133429d43a980aa15ca1d3ce9f1962160406085e1111216e420989eb081e392c3fd8565143e02f476b80d0873f138c15282a9012212c43f7439189c6))) (q (ReplayFast.packedGroup 6 0x1a643ec84e484ab1d5c2b5424f9d6607741b941e3962a160c27c416182c23c5a0d2c1dd12e906260ee86b4830f061c58b4179821e27720acc79d0f95040e3ec8b150bba2c7c4d986770d6e040c42787d9162a177458f89b30a4e2a2433b87c310ee056408188c904e2146415541598e220afa05fcb171396169201ec8b1163a2ca413b8183016600f41e288ec807b2ca413b81a5162a2c6458e87c31652060c58f8b21050e2c540c18b1f163a2c9c590803d04ee02fc03e8b28817f2c7459482771632060c1358b1b1b82001c0c18b1f16322c9c58a85dd075a2b6c7308e491a7232c41358d4d082a360c15a8d8b1b2e367c0ed8e531cd2160411082f505b610144f587fb16360cf479489b30f8621dc44d8ed71e923a7c05e8565017e186c12a80451e2e23240c4821102b102fe74f8e49196216046c1822105ea34e415a82db080a05e43fd85651b2e060c05f8ea703ba078a01ecb17107a34e46588cc7067a3ca47a48b2904ee00f40c1807d04d500f658d82551e2e01f474f8d83007a3984724858104420bd415a82db080a365c0c983f50ff625342b28dc1049d069643f8f171d662c747a48e9f096214ac28181dd11660efc5908d83196234e415a8d8b1b2e367c5938b190306135419e8f29162a2c7c4d987c30bba21dc76b8e490b02088417a82db080a06945938b1f16322a2429382cd08a60604155859f04d2198a0d2cd4d082a06943fd8565022202f46e081da81672c5458c87c3163e1bf4059886d164106966c18cb1056a362c6cb8d9f0b020bd416d817914ae06942ec85050d59093e74f8b211cc239240e5824f03110a1e37e800701662c6a0f1cf4916521ad44ba88d703c509ae5938adb16321c6c58a85dd163e26cc3e18a890a4e0fa41358a151412095a0f1c425020e21fc78b40b396322a2458a852703c602cc1f4426b962a2c643e18a890a4e1adc13542819b0634e46cb85bf163221cc2ab427795e22c72135c26b061909d658a85d10f861fb2131c48707d5078625983c882470eec2a340bf9cc239240918e531cd233246c18cb1017e078446385be83c3360c65882b51b16367c7248b1f16422c5412789e90b7e05ac0f0426185e62c82118cd831a720ad46c58b19007a0fcc0edc9331086360c1b589330f8a083a0c1cb2503b62c841188183165622c458a8b1d0ba22c643e1826110fe2ca2130cb1d0fb62ca40a7846b03160ee4335425596562ca41dc854b0d8a0c1c182828f0a8d093e73088b50fba02fa0c1caf1163905e66c18cc901ee362c6cb8d9f1962160417a82db162e2c5452b83f5030616fa091cd83199203dc6c58d9f162e32c40bc8933116a00144c681230b7d08c611881db164a2c5c590839d1656015c4588b2908d60ee443f881f0b0e278a0d2cd83034908d61808516834b251c0d2417981ee362c6588b151b3e24cc45a817f02f108c65788b1c845b2ca414184328453138459441db9162076a110c2f5019d085641d866483d3360c658815d1b16365c6cf81e884071d2c0d6888a83db09a42b6866683b72c6c58c8b29164a076c59583b9162a2c743e185dd1286020a0f4c1911169078e58a85d7044107860ca82c283b72bc458e419582d206520e5ca170ef205bc096898d126506466a58191163506ae65882351629041e5938f29020d03ce3e380f2834b295c1af83f4833307744284191963234e41de88de830b202c150418384aa1e220bec0ef0dc20cf47954179832a16fa0b0c50b117505762c0854282b70b644ae41598c5e27a20abc9cb11fa0cda0a6c3830555052e69c82b4828339842ad410792d60cf40834139915e1862083c6d5020d049625582ca80132c645788b291642049459580090f7e1cec3ed8301027201ea092cb2b06021cec5908b2900121efc092821d00f604e65958b25077211ac57a854b031619aa092c087162e2c8402b8b2900122c9457a8293162e0e741ad89aa823b02bc1eb411b9a7203da088c6b30f62233c0f1410781963d041eb85c7015d03f637080ef0a163ca2072cf1d01c903e620886da81df226436d40e591323cca071cebf1da1035e75e86be81a3102c35040cf8b72104a005c00b0825032e7ba868a81833dd434e40af9eea1a6a04fc0910c05026e5788b2a80670efc019409982c22caa041c589163901fe5788b1c80bf017c58a407d819e2caa03dc5d5163901de0d78140807b00f4206407187962242028c28105fd01162f785cc807f060c590403d856a166a015c5650d69002658c876500562c645948b2108d62bc45958af515de2f0400487bf0d0a053457580870e7600fc07587db0b5e015c01e871b075a041c15088a701820c0426681e10962134201ec087005616bc3ed8b2901d62c645788b2b007e1cec4e58b2115ea2bbc5e080090f7e1a140a68a8915d62c9c01e83c50ade161c147828b07c21aec45488a5101226944d9807d0236011439d846b010e01440ac88650e6a288407c405185162cac1e28160808b1944022816101c603f41b3403d964e014403b402b96422c5c02b8b2908d62bd45778bc100122c643df8685029a2a2457580870e76020c38d83ad020e0a8415e88a70b5a00f40be87b50182055c10a802b03da18343fe80c7135614d40c283bf068a032a01ec00916321efc342814d01061c6c04383ad05420af45908b1700ae2ca45788b2b1512) (q (ReplayFast.packedGroup 6 0x182203fcb21009a2992019c067164a0cf478b8eb319621604594803d162a2c5c663883d0236178401980ef1d3e12c418081dd163a37040438d8300fe0b6c2cc88b3022e01f44f583d31e52365c5908e6100e6038c2ff81770e6234e411880c9007e170c3d889d3013901565948b2108d600f414183010f0e02142b9805511420a5c3b740ef80662c8425f8b1c81c70c04258803d16522c84141846b0a5a08d436e82d304b6090c04288a100aa107a019ccb10b02331c08d87590bc2019c592833d1e2e2ca401e8b1b1a9606ac0198e9f16320ef4730815301c60f1479480ef16322c5c58d803b162903be6e0855f13d61e3401f840f0d560a2c05984070daa032c1eb80af03b625ac76b88d681c72c5c58c8b1516360c04258803b092d02764e780ee80670c0401e8067162e2c6459085ff0226365c6a581ab19622c5441e8cc702362c6c1de89bf1cc226b42e981a70b0217843818759164a0cf478b8eb316522c74578871b15de1f0c35b85511e5234e44de83f5081e01cc3b18dc10abe154c3c689d3040206f425880b31166101c1df80330daa2a5476b809d01c6079402e409d8d6e2c543e18b2500ce146c40585670e261fc431e81a2806709d4033871b162a26b42e981a716361a641128179077e2c6c35b80670d322ca411281f5006620bc04e4113965201f45788b1c81c73acc4fb810f1d72038c46b896b03b6078c1eb81131e7a1f4c0cc40ef849e03ba14ec96b03b505860b08f1880170474005419d8ac2002a08ec14b110503be212896b01de0472036c19d00d9041608284fd11b222d214dc16f025a2632148c4d515aa14aa145ceb303ba2c842ff81b284ef1ec40d285f904ed08de236823684d325ac100826880d301a458b4287856622a213fc4d9063508fe1e0830b047d06260c487c9037904760ed80c1023909de74f89ce844307740c440678442019a138cb190fe20cc4155426d8fa6085a033cb2700ce2ca41e288b109920d5418041ef9e7a07ba04ec8c9013909ae180811684d302cc46b425595ea2c720abc16702da055a110caf11639085e7a1848083df3d0c29440c19e8203020f1cf410691076e7a084808383395445f40cb9e92032a06bc5c501ad06f635880d683671714359418d8d621aca0c4c6b10d69054e4ec88888247172c42641118b963aa2087c9e91d51041e39d826a813b043c15040698a7e0dd2033cb2b15e22c7201ecb21165222c458c809d0eca041c088809d162a2c742ee8b1f13660ee401e874b163611ac0438123051e0a2c0d98153087e1c1406c80eb043a01a4033821682a72c7c58a8b190a4e02743e0803d0e961144495818d0eea1e640f785590f6a148a091cb1f162a2c6429389b3013a1f040f18535062a156425480590319044658e8b25163e2c5458c8527013a1f044d9806f03c61b42083cb2b15e22c72059ceb303ba1ec204ecb29013a2c7405981828207062c235843b091a10f204ecb29163a060c04e8b1b02062c6204ec09d020e2cac01e81b11642062c58e8af502463c5c7a4818302a62c9c19e8f291cc2077474f8cb10b02360c1108e491b82136c0d68d971d660bd40a58d8b05b61f946cf87fb129a15940e58ed70221054e01e810716560c045ba88b1022d048e1dc8122820f2bc458e40c999622c5458b8cc7107a16fa04ec03d0e962c5458e85dd013a1f6433b8b18813b3b5c7248cb10b02360c17a8b1b1a9a052c16d803d03061d2c58e8153164e24743f28e61129a2ca4590818b1b1606b46cb8d9f15b6088420287fb1b8206c40d78b150bba2c7c4d98b191a7202cc29387c309c62a2444d871b082a3a7c43b81db0aca072c72981891cd2027443a885f038201642d680c9163e2c64544852713660f2c2ac884b133606ec15581cd04d2259a064c8b1165211ac7a487fd09d615cc78b8055119e07ac083851111ae18bc4e781a4813b2c7c58c8a890f86149c4d980c904e206f4155809d0a0d054e01e8b1d16362c840a981af11622ca41e2858715e211520a9c4591639043e3498430807b00f45958af1163903260a98b1e80df2c7c54488130b7500f64588b1d007a2bc459483b90d4500f6064803d163a22c412a8af100de1a3408784cd016d043e58f803d163a2c9412a806f16522bc445880c90d1a0c9c5938a610d060efc08785e480df2c7403788b115e20c04258849680df2c8401e80c9164a1a0c58f83bf163a2ca41e28b2714c2179425d8b1504aa1f040378af11162140c39d8adb13b604bc108871f043a200c58b4255807a03245928683163a22c458f808716362bc45948277164e298408785e5077e12c4459410f860222c425d84af0a06135439d87d90ee5032658e80c916522bc4458887e819300f458e80c9021e2c7c58a8b25164e0eb445786d0831b09c4143410f91622c745788b29078a1d6a064cb21163a2bc4594807d007a2c7457888b1165209dc5e08f4915de2bac06483bf096222ca064cb1f164e021c58d87d9019218bc7248cb10b0205742f080cf164a0c0412a840503ba0cf47948eb31e2e3b5c0878dc113d5043e08787fb1d3e15940888a17129a3982087cb27010e2c6c3ec80c9164a2c544d9829109ae1f042c8851d1582208443c860b021e063424a862510d608ec4a782ab04fe0dc413682cf07f50a461a78b14850f07243ba82aa84ef0f143ad426b95b6) (ReplayFast.packedGroup 6 0x4e4060426b827209aa04cc139013101f609c807c861704e4476430582720eda17fc13907690be609c84d084b304e412c42f782720d32179c1390b690bbe09c887e816f04e405b42df8272153a16cc13909390b5e09c837a85a704e429542cf8272129a166c13909310b2e09c84a2859304e44a142c382721db215fc1390d450ace09c88e4855304e445942a5827220fa099c13902650a5e09c86ea852704e41aa428982720a4a01dc03b16550a1609c849e817f02fc595427f8cfa26cc01b41a1962e168c38e8782824320d40d0410b82420c92024c60d021601241518a73057107b636c81ec8203040418f41ab885a2282000c1ab000109d619d832a830f016c0c341b78fba06da134c74b1101096e36e824f964211ac40b4233963e0a0c420422f885e20c2116c6990fce168c3bf412182420e32112c4b106020c92110c3950735087e590839d0971085e0048d83198e089c3cb80e3116906de6c181b6842b1d2c04141f5939614e42d7863483df2b6c03341eb916a24cc09e85be83d3259c1b88786834f28540d341bb8ef615c20dbc9cf010e05e20d3cadb091e1b4a0cdc59f0fe20aac347864e830b15f4659400980120002061c21f05be030a01acd831642046c4998cc7131a0e7401a411b81ee2c6c6a583bd023505d617a82db0f2a0e243f5413f998e2c5c6c1810512660a1409ec17f046504e65788b1c826f0ad43cb89bf1b0610540048d4a825f023410584b503a900260048b1c81d704f409f813680e3002c03381830b3e199441d86c1162a2c643e1818480cb019c0058adb142a2c5c2d88b150ba201940c189cb00e201a42cf8709042a232205fc3b90b0900060008b20813b25ac0cd4081942e273c0d3407180162c5458b87df017d01960058b15162e17441fe4001963a2bc458c841903d200f459482830016019c58a831903de2c6c11680d508d62c940fa845100ca015c0388001163a2ca4578807c80032b6c2d3871b0e761e3c3bb81eb0f6a10ac0bd813900020262038c065165207d42288419007a07a40f78b1b045a2c94235828316320c6458e8aef17822c543e6800b00ce01c458e8af100fa2ca2038cadb115e01c429081b702ea027432e83cb14d606ec3968865107603ac2ba4071963a1cec58a800b115e019c56d8b2908a22c945778aeb17822c6420c803d0b3e02043da80710e4604bc39f870e8103019c592859f163a1cec58c871b162a002c4578b2908a207a401e83190f9a0204419813900f61c2445487d10dbe1c3c55c880f045e0aac394847b166e269c4d040eb8ec20fc2032c1ef16362c745e0841903d2002c58b89cb007a0194075818e83eb2c740f4803d165210640f78b1b08d60a0c578843b02f620fc25884bf01aa10bc37883d101b2021416e8343001507be3b28b18830b2c640058067162a07bc3328711107606120f7c00b09f6019a0f4cb1d15e22caa0d3c221034a069a0f1c8fd14f906f64e98201136a048a0c6c1b3105a063206bc7b111ae25ac0ed80af0332030436a88cf044220b406b416b9a9605ac58d419b81821f4c0f7819a83572c740048b190eca2c6a0d1c0bd0fba1ec44e788d71d72068a0d4cb29086e10ec14485728347214421289f901f2068a0d3c8cf11ae1b544b581a38196076c0cdc0af033310641eb41938d5e39820bcc9d304fe26d44e74137826e2cd20a6c641029905d629087a482d72c6469c84f082a72c6c15587f108c9045608a804305b2261208ec7190cdd046e50d8104822f2c64292876682271184132890082073acc0ee89c681df131c59440e3998e34e450d82d7198e2c5c4ea8175032501960058b1500ca14da04ecb190a421e4a005c00b16562bc458e408782de05ac14d81a880ff0a6c2e1405183b6085c0b087d2801722c400540339d720d72005cb29001600cc028887f15e22c72028c03d036206bc2d04033963200f4594800b08960ee458a8b1b00661d2c0d881af08ce2c7432585dd0f8628a2019cb29001621fc5788b1c801701fc0ee8e9f196216040058b1d0066021c6c182f5162a17740d68d971b822ca401e81b10e96019c592833d1e2e3acc58c87c3010635340a587030b321e5c4f5805107a20f1424980d91e523b5c69c841501921aa40bb88cf0daa032c1eb80af03b625ac46b87b1164202f40818e4b06c60aa404e40c9926612dc082409d854a1eda028c00b00662ca401e81af0362119c59080510a8d01fe58e8033097e2c82019cb1500162c742ee874b16361f6433b8b1880172ca401e803300fe12c40058b2112a60a0c235825f163a0274578852b06761e1c02a808501b210ea04ecaf11165002e033807f03ba0c042588e9f164a0cf478b8eb3165232c458a8b1b02ba04740058b19163a2bc435b807d022e1c0c7948e611dae370451589eb081e01cc0bb88cf0daa032c1eb80af03b625ac46b87b103d200fa03fcb2916422c6403f8007163901fe58c8b15135a2c94594806716361a64258830105222c742ee8af10f861f6435b807d022e22cc04e83bf00fe11b4274858d133e232a03fc03d164200cc1808b290962019c5928b19163a2bc476b81171e5232c40ae811d00fa1c0c6cb800b073a0a0c2ff8e61067a3c5c0cd807f131a370434489eb1b06103c039879712661e3414588cf0daa032c1eb83b1015e170c0ed89d304d1027658a852105ee)))) (q (q (ReplayFast.packedGroup 6 0x124730878d031a00a41c5831911b500a66598d4b1a7210540008d831b82365c18b8301051213141dc82cb04ee002c0468b1d004e0cf47598ed7163e39244d487dd017e021c059802f0052235c07480e1084a0e3c1c287d70daa04c408c86e50252032c66380e307b205bc0ed832f022200cc4fc40498002360c6a585611b8232cc0ae8599062e1aa469c841503ba009c19e800b1d663b5c74f893702ee392405e87b111ae109436a80cb03b627e408181b71cc100c65908b29083201240d881af009a0ee4018404d9b8203ac7248b29163a2f04590800700fa1f64024874b0cee32cc6cb81dd1d3e0ef478b80011b06160417a80cf09b603340058eb31dae34e4466813705b61f943fd8177119e068c46b87b1017a24cc14d81408093370401380cd164e002c20c8b2901d62c7459080070e360774180808d09623a7c5e08e49163e0bbc16982cf098a01241058209010615243a3804d196626cc12b80dd061101360008d831a720ccc17a80cf09b63c5c0668eb31dae233416d89eb0ff605dc46781a311ae1ec450b894d1cc101260668b2716520004590800b083203ac58e84b105520f4c1e883bf00fa0a4417780270e360604180808d163e2a2425e81d1015205241bf804910e22c5c187804d00b2000c076848306c1012601380eb163e2a240668b2700022c84594800b08322c7400384b105520efc177808d03a205241bf80a9097a01f4148871b03020c0411a8049061e0164076404987a60f4404684b108d62c5c48b8057073a193406c804881db1c6c58f8a89061e01340dd8813037103ae07580cd16523acc00580d1800201f46cb84b1011a115c49b8f1703ba0c040088e9f1b063b5c730824f04b6263403b80d11b8234e419982f50f2a27ac207807302ee233c0d188d70f6200fc499879701ee0abc51f8cc681d72ca459080071639037e264841916520f141498300819b132420c8b29078a0a4c18040c5810e035a026c1590335006e00d804c80ff360c08287dd037a01fc114404d9642013400c800b03560454236811c815702ec338403782262c82013cb19004d00b63e18b290ba6085427082ee804f060c046802d004e2c82016c0c5164a00040d7867a804f2c7459480ab051a00b4013800716361adc01b8b1f13522c943ec8419017f2c6c03e818106022c7c1dc84ad051213d4164826b09aa01ec59387cf0f5603cc0f6866e81572ca459283b9085e0e5c00a841905bd00de20c8b2516520ee41f781450492060c1c5808d006e2c94594800d005a0ab201bc42f05be0a94092833b0f5d009e58e8bc1004e02fc1808419164a060c2568247035e06b43a58b2907720a2417b82cb098a0d6c1a88343164e02ac446824113c600dc58b863b08be21c408640378b622c6c2c38b20804f000405f81ad1b2e2c9459483011b8203ac3e18cb30b02360c17a80cf0306124472484db1d3e3c6476b8eb303ba106414482f7098a3ca4013838f070a398401b88c308361abc0bb88cf0daa032c0ed896b11ae02cc50b894d13d60b6c69c829c806f2c9417b8f29164e07747598cb30b0200046c182f5019e136c74f86e50f2a27ac3fd8177006e24cc3cb8d39053900de78c8ed7119e07747598b25017a02cc07e40318b0e0e5a013cb2516520ee41658289098a02ac0c1808d018a12b441b82250cbe00dc120836913c600b4013803101be238a055cb2516520ee40c18001011a031425681470156073c1f381f90892111406640bf964a2ca41808419017d03ae0758301164a2ca420c80be81d7085458d81af03622c9459483b9164210642c38396818b031459040cd8fae03b2062c183163204b41068b1d1782085458d8419035e06c43a58b2516520ee45a88209041612b40c587fd000e161c2a38277079610bc1528241029e01ec1c68323019a2c5c10e80c501d60422096c419164a2ca41dc82be82470d0c11240ed81da089207ec8d702c225ac096816501f9021e6c18201010e048a004cd39056a2c6420a831b001217f458d8933077a26fa18dcd83062d038e6cb8d8301c604f20b6c16d0d02066a107cd831b2e1e5c69c8b1d0fb237040648317063619dc659411b82362c6209eccc7162e170c09e8280836f360c08281b6810708340418b1883b3365c33940a9896202a20c3ca6f023e29ec0c34185839e2dd40ec41699a720ccc58c822702961fac6648185041d041e3ec869902d2169c083877f0f42075a14ec2b5104632ca13dc8d7034509b646b840703473ca45938b251e2e0cf414e41618fba273c75c88510d3e27e40d186e102c209b406540fd884203f413d4229840208a2015ce9f03ba00aa18dc4150d2e286a18bcd3916320ad420a831684df2c6c34c826e863300bc42241ab96420a0c0d5414f8fb6053a14ec6d5053a032a18bc797019109fe0d782b284f7076c0654235935209fa117c02304f5030625882348023004400b822e815f030405740cb819602ba0a9c153163104fe0a5813e83eb1f9c0fa42778ed22ca20c6c18d164108a613b80b2807708a401d4315878604e43734307860e04e437441bd837a2c820bcc1791641066616d859911c105660ac822c823734e408d40af815e0662189cb1b0012201a186cb1b0012360c2b040af827202ba05fc139017d027609c809c81af04e406b41a38272068a040c1390101032e09c80ca8183) (q (ReplayFast.packedGroup 6 0x360c0248015163e0e2c0468b1d00361a6456d820302460b4a00acb1d165201f40148b2700362c6401f805d1362009c2588a890d6e0054442804d15de26942868acd00fe190c03c8017010611dc15585a70f3e0b4201fcb1900522c9c01f80150e9606b400b87d9057617bc33b82f1162901760148b270d32017203fc0290d322c9a02ec05d09622ca426a830105f101760138001096201e458c83630d6e00a4593801b010e20d402e8027096201e40148b270036021c41a8bc10132028401384b100f22c645448029164e006c00b81070fb2147c0a4807f038d0176155805d02da0c0a050c07d1651026658c8a890d6e2c543e18527039209c2043cb2900522c9c58c80270cb2020c03e80168107009c58c8a890d6e12c4022851f0de6013203cc163010d014600d81ee809b2c6432880831095010635b80150e96278c3ec807b041a010201fc0151652006c5908283009a014403c846103e600fa043cb1915121adc0b3811700ba020e0a4832c80831f0c020407980a22c6400d804d138227241a28027164e2bac03c8b2900f901e603c8adb0e2e1c4c486826309ce0f5452a405188322c641b1801b165201344e58b17068a0054028800109622c8414183c5078e1eb40f3829f09a6014c4f180870131014659380510fb2006c000804d16320d8c0138a890d6e12c44108b270106006c3a581ad12d9021e03a81d2810707540e9820d02921d343158abd156e2432026c04d164e2c6400d88fd135208ec42f8b2900fa005a03cc02715121adc5908b29000e005414188211352005c3ec869910be011428f866f00b608dc449405196520ee400d8027075a1c6c447805108320c12028ca150fb2078c4b684190591012658c800702350056590801509622ca420c826a802f005c00d4015802a2c6458f801b164e005c03e8b28802f28540194015965201f40138b1f10be2c64544851f0bbe3a7c6e080011b060124664852f05ea34e407b82db13d63924730894d08322ca415d8bc1019e136c3fd83bd1dae365c3ec8797039600ac0288015002e0f44161874b0cee1b8c0db81a511ae109403c8419096209aa03cc3970345014615d84b108322ca44f180510ae60aa2028c051122e00f2024cb1f00f22c642f3804900fa2ca203fc7b307d101e620c8b29164e12c41354073964e037a028c00100a206b458b8b1f1632179c5e0803d0036009c2d78259164e0eb456d88c9122a020c0fb84bc80a32ca458f8b171632179c0248b27083212c4135404d89622ca420c826a8093006c01383ad034d00ce0198026807f2ca41e2801b061625944b1818104d100ce38d8468806327e43708051019500a62588b29083209aa00fc333164e006c59480011b06370400f87d91632046c35b8cc90c8a055c44e89330f2e365c03e401f903a2c6200dcb1900361f6458e401b8002360c01885611a720ccc40e82db1b8227ac0668b290052106400d84b105520f4c1df82d309aa2c7476b82ef1e2e007c46781a311ae02cc03e8e9f1cc2012401f401b806200046c180cd164e2ca403e8d97163a2bac57786b700362c840668b271652000403e81810052106425882a907a60efc16984c509aa0c04167800b011a00c40138cc9198e191448b839d0566183402982c50faa296c5308a5f14ba167c0a68721045a0f5423c87a106ee2714176812f05d1006e0b58d4b1a72286c7308b21030200a420c84b105520f4c1df82d309aa3b5c1778f17003e233c0d188d70166002c04685610666207416d83bd1d6637044f580490f1a06f403f85c31c963924398838b045e293c4c6812b02ce006c1408b17006632ca024cdc1006234e4199881d0002360c6cb87970d6e352c59080cd164e2ca400580271266046c107817f0f8a331c3d9815304de245c0028a5f08da1834443803480671d8c013871b0d6e2a242f3870903ca15f4138401f9b8200cc58e8031003e207469c8332803f1adc0008d830062158416d89eb0b3203345938cc90c8a331c590801f0bfe2ca47598e6100e6060400d86ad00fa07746cb80a1036500ce0008d830062158424d82db13d6166400f811b0d5239846c1856105b627ac08d878d0515007e58e8b2900fa07746e08e490002360c018819d09b6009c0668b270e36365c58f85611d66007c4f582db0f2a052c24d88430e6232cc664871500de179c0bb88c905421d2474f401f9c9200046c180311a96067426d80cd164e365c58f8419165200a41778b211d661fec0bb8e9f09620aa41df80791cc225340d9818d05360b04499801f02d21e5a017c027164e0cf479480011dae04fc01f87b111ae109436a80cb01c6076c0bc8990805300a478b81dd0002360c0188d4b0ac22c745e0874b035a1f6433b8cb302ba0b6c3f28d971b8203345938b21004e0cf47948eb31dae39840cc802f1c92253469c8317082a1f74062402f801600040468b75071608bc6c180311a9615846e08b1d17821d2c0d687d90cee32cc0ae81991cc200a478b81dd05b61f9459080cd164e2ca40c086b71b2e009c19e8f291d663b5c0c883170f1a035c0de813d0b86006c4c6402983ba0c040058001011a360c0188d4b0ac22c745e0874b035a1f6433b8cb302ba0b6c3f28dc10b32085404186b71b2e03345938b291642062c0d781b116ea0ef479484191d660ee4144839709aa0c5c2e086a903e2) (ReplayFast.packedGroup 6 0x27ac724894d1b2e1e5c58c8d39143603243ee808080572c84003808d0042008c2588b2900122c6c1c58243050604042a2401f9e522ca4258841904d5005603e8b28800f2c74594800916362c840038b1880272ca42b9800b09620234180838b054a0aa40d789e308ce08f413a86ee801b2c840068b290772106400a801303620b0a00ac3011652003420c8315072d003659483b900122c6c006800f02f62c842358014803702b40518196802b1064309400980122c5c59484b100fa0c0400f8b29002a01f4590818100122c5c3f3801b0b5e018c3a5877d00a1007e033803705f213240328b1c802b019c00f84c916422ca42308009162e2c742f487df002a2c7c141801b1396009c01b802b003e006c58e8b21165211841e28009162e17a400a8b1f0506272c29b805b068e1064099402b8b62060429b860f016216bc56d815700d2232402d877f102a0d1c0ef84f305fe0be409384bb0cd1007e0048b17163a17a4594801b11fa272c013807d162e02c4034803a8013007c58c800916522c840038b1c803f00245948015163e006c180802b00122ca400a801f163d00ae4588b2112a611ac1ab833f04be0c1c149805501b206a200fc39305e2018a004c009165212c412a826a801300c465880151c9600240008d830ac2057416d8dc113d61b0c58f8b210bfe06742028193163a007c6648b151cc21f74100802b006a22c45948b15163a177458c87c3042a0bba00fc0391652138400480151c9600c473087dd0002360c0ce85611962057416d84051b8227ac3fd86c3163e2c842ff820100562c7458a8b291dae2c64016801b163a00c403385b10e8a2c543ef805d0d6e174c02689cb004e055c00f80490a7e00ea016ce9f0962273c0d288d7084a00b413581a280632c7400a8b1f006200440468b190082018a018c073007e00c4024cb29078a00dc185403f80622c9c58c87df0d6e191400d88fd1396009c01f853f007200ea01fc4191652005458f8031164e2c645908283006e006c01f846d0962245c169830105660d5c2cb403f964e1adc1a9403b964e16c450a8adb11921c2441d86650c6e167a01ccb2900f900de00d874b035a16c2018cdc1002a352c01d8e4b001200046c185611992126c16d89eb0d862c7c59085ff1cc21f7410080390ff600ac00480151c9639843ee8b1f164217fc66480011dae2c6469c83bd04fa27dc08781a511ae10946598037163a002400a8e4b1cc21f7458f8b210bfe043c1de8b290506203400d80011b063b5c2fc8031002a2c7c0468b2916420f141e38041061500c679481a30062112c122824910a2056c03e898d03b100de74f8009002a392c73087dd163e2c842ff810f16520a0c0008173004e3b5c0a880311e523cac230833d01f2032c0ed80e51e2e12b41d180ef09be245c115823f006e014c38389e302e201d40eb403b96322c742ee87c3042a00ec02488b1007d012658e85dd16321f0c10a80628077005472580090002360c2b08cc909360b6c4f586c3163e2c842ff8e610fba080401c87fb00562c742ee8b190f860854594803b006900fe00a8b1f071600042588b21165211841e28283016e0bcc22082d905ae130c1888233070e082405484bd03f60982015c189005500ee45882ee806b009c59385dd163200043e1821508a6005472580091b06158424d82db13d61b0c58f8b210bfe39843ee82011652006c76b8f17119e068c46b81a5021e0c0403e84b113ee0be46cb84d511621a640b582a90b860efc469889c80132c640048cc9162e2ca400a8b1f0036009c0008d83163a370469c811b01ee10645e0855f0dc61f643e184530cee08543a38745007e2c9c56d8699006a0aec1c98709196201c44698195046100d658e80090832005458f8cc91b8200046c1811b1a7203dc5e0855f0dc61f0c10a8b29006a2c8414180d5058610bc2b98085007500fe5948015163e0f140c780b502f60b0a01ac0071641005e3f1822b164d002600b8008803f1fe43a782aa802f17a458e400980122ca403e40099b822ca40008015163e00fc0b980171b06365c58c8d39077a002458c8d97163a1f7c01f86770e962c845948015163e0a0c58e8b191a720ccc6e080011b06018c0248007198e207400f879708c2099412e8034801332cc00481371a9624cc0f58dab1b5a210c3988207198e07f458f8b21050610b40cf808d07160e9407a839901ce081415b4063811a0c0401d405d933a0a1a01fcb29002a2c7c00d80011b062c54658803f1b2e01346e088cd0f2e24cc45a86ad049e064201fcb2900f9005e5908017007e2c546588063119a00046c18b211b8220f45948015163e0a0c00d8b191a7208c41de8cc7020a03fc20a8b1d1a9612e4003833f0f0d013631c81f480772ca400a8b1f0076006a01fc06300d600040d88dc11652005458f801b1b0602e458e8cc7009200ee3c384b100530d0c17c401796422ca400b80ff01f600a405d8573163a2ca400a8b1f16420a0c00d822b164e00fc58e87df163200ec33b874b055212c201fccb3119a1a6456d8203163234e42af84151a9612e41ab82cc80532c8400b80ff1652005458f828300362c546588b1d0fbe233458c8d390076157c33b84151a9612e41ab834b052d005e6e08001198e00fc00b8b27005100fe58a8cb1107a08c200bc419163a331c6e08b290002))) (q (q (ReplayFast.packedGroup 6 0x210c0058b2900122c6c1a289cb16422c5c141831c80072c740088b15165200040048b1b000a263401e8b190f86009c5438a811512177422880031b5636b43d185f70e62210c3e2817f000e2c842358283085a164c1588961004a011c577841d10962cdc2b98737134e0af439c81e10c0d004659484510e6200144c68843004e2c645448b1f0716010c27f8b20801f00a43c3400b800a000459480091a9a360c03e8d97001e331c2978175001637044f5400b80262ca400380010962106413580090626002c008838b1c92353403e8d971b0600140078cc70a5e05d420281dd1d663a7c0068f171dae1fec05e8177016609b2009cdc100022c64594807d1b2e360c0048d4d001e331c1138797019234e450d400f8602002c2588b29122e1064009800f04fd004e5908b290016245c306800d1e2e3b5c00381dd1d663a7c0048313001600441c58e4916522c6c6e084db1a9a000403e8d971b06001469c833302ea27ac3fd8177119e005405387eb0f2e1064590846b003e015c258826b0346228446b80130165005620c800b00220e1459480050112002458d838f0032117400f81ff096209ac69c8014803f002458d84c502a900560068f171dae001c0ee8eb31d3e0024189800b00220e2c7248b291636370426d8d4d000201f46cb8d83000a0ccc0ba89eb0ff605dc4678385071e210c04481fb166a18fc3f58797126602f405988d70345004e003800b00220e2c724838f1d3e2c8405e80c312650046003800b011a0c0400284b11652002458d84750f6e0c9401181730022008472582a7053200541708393122e01dc00982a308be137c025806c802b001c000800b011a1edc01180211c960a6473a800916362ca46a6807d1b2e360c0028015196616040ba8dc113d60c340a5859903ba3acc74f800d1e2e3b5c10b86a902ee233c00f88d70166285c07181c0803f12c4594800d003d008600080091636001c2588b291a9a01f46cb8d83000a0054659858102ea37044f5830d029616640ee800b1d663a7c0068f171dae1fec0bb88cf005e003478b8ed7000e07747598e9f0002360c004830d1a9a0054659814b1b821664594807d1b2e00142c0817513d61fec0bb88cf1636008c00580110726008447880bd005900be10b80bd0166235c00f402d816609ea011c0091a9a001c594800100fa365c6c18005002a32cc2c081751b8227ac74f8ed71c92008405e80b311ae003478b8ed7000e07747598e9f0002360c004830d1a9a0054659814b1b821664594807d1b2e00142c0817513d639243fd8177119e068c59484b1083209aa010cb29000201f46cb8d830012353400a8cb31b820c5a00fc1a3003b22c41354015802a001c005808d0f6e092c58e8027003a007c3a2874704ae2c6200fc01d002a001c005808d0f6e092c2588301064a2ca4013802305f20cec00f802b0ed62c6200fc0070016023400f8b27003a00543db824b00422c62015cb2900122c6c147821e8047007c593801d002a001c005808d0f6e092c01180010362007458f8015000e002c04687b7049612c418084751652002458d802716321dac5448527051e18a4590821f08d6015c12f88a113c6036410c81bf011e006c06d818480472c64010cb17163e2c74013876b0e3601644ce899b0b5215342fd887a803f2ca4258841904d500762588b29003a1064135401d80122c6c0038b2900163acc0684015800e0004005808d09620c04192836906da2ca40048b1b002a093c0b98093003a002458d80071652002c0088eb3036222c406c818f01a1007617c80a9098a0cd419d820912bd005600384b10602001423a80a7163e392476b80071b822c84594800100fa365c6c180091a9a26cc659814b0f2e3a7c73080050b0205d44f5894d039602cc46b800d1e2e0774759830d033205dc46783010962009c58c8d39082a06dc08180e502fa007c013800d1e2e3b5c00381dd1d663a7c0008d83001226cc659814b1cc20c346e0819902ee233c072817d16422ca40c580151652003478b80091636009c2f8801d01e1007e17c84c9164e0076794833d0139005600381dd1d663a7c0008d83001235340a5830d033205dc594807d1b2e00142c0817513d61e5c00584b1116209ac01740059b822c64003801500160c0400084b10fea092c121808d021619f458f802715120f6c00483131c92136c09a8b1d165201f46cb81dd1d66008400e841702de00140118e9f001a3c5c1868d831dae2c847308715080605dc38d88cf003e002458d8b1d16522c842358243163e0a3c42e8186803f1dac0dc8cb3113a052c3ca879713d624cc4a687dd139e08a408188d701ca03e40ed80ae802b0c0458e80150bd2272c003801f011a16bc3ed800916362c842fa8b2908d6008c00e84b1021600c400a8b1d0bd2007c2d787db00122c6c59085f500562c7c003808d096223a40138b19083200b4593871b00462a2400e88a907b6092c15c403190120a3c08f82b8805b2ca41e284b100122c6c2c382f313c6062c11c401f802a2c7401e85af0fb617a401080231652002458d8b2108d617d40d5401580460084594800916362c5c00a803d164211ac02b81aa802b005400f8b1700122c6c0008d83061a33241138b211cc2066402b802b004e008400e8417001a3c5c76b800702de3a7c0008d8300120c346a6822705b6) (ReplayFast.packedGroup 5 0x4c19e800b1d3e003478b8b1b1dae00741a28b211cc2050c23580570f1a3ca440f89e3057600cc58f8e4b0bfe1f74040401d8036001c1808027163a2c64009871b001608ec00e867d05421c24397883b1189007659482bb11620a9200dcb2909620c04005834305f20cfc00a800916362c840c5821e80330054180800b09622ca40048b1b1642006c19f83430032087a00dcb1d16520054590839d00122c6c02b846b103e1f6c2f48007060201f4005801315b62c6400284b1001a007400a8b21073a002458d8057001616bc4e5801315b62ca4200801f163a2ca400a8b21073a002458d805708d6207c2f4800706022c6400580050962100416e824f05060d5c0458085104a0a8c45082f901b2029404a801b05aa053c1c0821b0426025a00fc26712cd007658f803d06c60d8400e888d122e089445287470b560c3c12880d9070a0a3c10881c302be094c450854110ca0bf409d806105f5007600589cb0602009c58e8b1900261c6c2588363075a0d84126401586022c7459480271632004c38d800b15b612c458b801f0d22080c17c835706860d4400a88a90039007e58e8b170bd2002c4e585af0fb613b458c86a5000e0c04594800100fa009c009871b15b612c40068009003e002c58e8301004e2c64009871b06ae0d0c1a880151152007200fc2f90e9622c40d086f715d60a1415282ab077e0aec41a88a912ce04841d7829504f2155411181390799007658e8b170bd2002c4e585af0fb613b402d84b11652002458d8b21080211ac58f803d0c3a225414788a4802b002c1a8834306ae2c7458b85e9139616bc3ed84ed00b6001c1808b1909622ca40048b1b004e100458f803d15122254477888c80272c9c59484b10039004659484b1083209aa001cb19000600445938b29096210641354011800e004c0468005149e002c58e8adb106a005415e85ed121e16b40088b2100122c6c002898d009e2ca42358301001612c40108009163600144c6804f163a2ca423580070602009c5278a5f001620d456d8013011a36ac6d681fd040e12c403082eb05ce0b8c1be866112aa08941c787d7116208840da801f103e0be458b853701b2071410140219142062c17c835706a20b1a008cb1f002207a200ac027000a26340058b2900122c6c00a83ad049e2c7a00ac027163a1c6c0028a4f00261cc442182a10576001c046800b09622ca4180801505e200a416e401586020054005883509622c7459480091636009c58f881b008a0df41ed8b2100b608641b0846b11420d0c00cc18b05f100560058007096225ec13982dd064a19f41ed4013807a2ca40048b1b000a263412740118e62)) (q (ReplayFast.packedGroup 4 0xf458f800300162c7459480091a9a2c6c01380011b0601f46cb87971632052c1138a891966332466385dd0f8601bc00889b30a4e1f6c4e58419122e2c9c56d871b001a12c458e8b2905761af40a782b2801b22a446482a10da610a4108807b0b562c840af828f00560f2c329846b00ae21941338017018e0732001c00b000e12c458e80271632004c38d83010006243c454800d163e00f41b18a890a3e016400d8361104e2232006c0070602002c2588b29001a06c4042800e801b002c0138b1d1632004c38d800311520aec003830109622ca42b9800d0016000c58c8b1d004e004c38d88a9012202344ca805e801b1e1c19f834305f206bc3c289e28007002c0018357002a0c042588b2900122c6c590821f12a6062c146803d05ca106415940038036006400a80070602002c2588b1d1652002458d82f90e9606c400185ed0b5a027c3c38225007a2c842358057073a062c40f861d13c603641ac80d30155000e0048313061a001c58e8b2900fa365c456800314ae103c258830105f2370449986a9035e06c400a80271632004c38d833d1d3e003478b8b1b1dae007402c8b1f1c962c8473081430bfe1b0c3ee8f29010100760048313061a001c58e8b2900fa365c456800314ae103c258830105f2370449986a9035e06c400a80271632) (ReplayFast.packedGroup 1 0x2c7404d800b0012000c0028001000e35346c1800d165201f2006cd970f2e34e419987eb0a0a0d94060400b8602))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80004000800400000800000000000000000000004a000000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80004000800400000800000000000000000000004a000000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80004000800400000800000000000000000000004a000000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 85, 87, 90, 183, 206, 219, 234, 251] 0x80004000800400000800000000000000000000004a000000420100000000000 hsat ?_ (by rfl)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
