import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e638c59873)) (.fork (leaf 0xfa1d432835) (leaf 0x14785e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1298a2)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xb1d5c2b6)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11c63126e)) (leaf 0x1e636c69853)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x13a2540e815)) (.fork (leaf 0x15e27c4888f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x103e003fe)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xd1d9c244)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1386694d0)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x7)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf8dea25a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc2d7e23c)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12be50278)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xa213c2684b)) (.fork (leaf 0x1aa2744a815) (leaf 0x2b9))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x110619268)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xdedb624c)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x144681286)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 5 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 13 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xce12423843) (leaf 0xf05d9256)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb9d6c236)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x13a8c4)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1a22c448889) (leaf 0x15587a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x10a60d418)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xd8daa248)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13de744e6)) (leaf 0x1da394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15226444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xfedf63ea)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc9d8c240)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x133e6027c)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2dc4f897)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x11562326a)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xe3dc024e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14968b514)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 40 4 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 37 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf21dc39857) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xca15422843) (leaf 0xecdd2254)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb5d64234)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x139842)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x19e27c4780f) (leaf 0x153876))) (.fork (.fork (leaf 0xc214427811) (leaf 0x107607262)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xd55a3246)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13b66f280)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x6d05a)) (.fork (leaf 0x14622c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xfbdf03de)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc658523e)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12fe5827a)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023c440871)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1358ba)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xe0dba372)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x146685508)) (leaf 0x1fe3bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 1 5 (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 24 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 39 6 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 36 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3ec798db)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf45e1258)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11d88a)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13b8c6)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1aa2644a893) (leaf 0x15787e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x10d613424)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdc5b124a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x14167b4f4)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19222424809)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x101dfc260)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xcdd94242)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13666527e)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3cc5b8b3)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11862926c)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe65c5388)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x14d69328a)) (leaf 0x1ee3cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 12 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 41 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xeadce252)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x11a804)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11e635270)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xee15c1b817)) (.fork (leaf 0x19e27c4788b) (leaf 0x152874))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x105e04262)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x123816)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13a66d280)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x5602c)) (.fork (leaf 0x2022043f879) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd613425843) (leaf 0xfadee25c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc4581300)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12de54278)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xee1cc2b853)) (.fork (leaf 0x16e27c4c897) (leaf 0x63e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11161b268)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xdfdb836e)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x145683504)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 31 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 35 7 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(finish h)⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x112a23)) (.fork (leaf 0x1021e43a869) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xf25dd256)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xbcd722e2)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x125e44274)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1622b41882d)) (.fork (leaf 0x13625c49883) (leaf 0x15687c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x10c611266)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x12589a)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x142854)) (leaf 0x1ea394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18620c21803)) (.fork (leaf 0x13623445883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xffdf83ee)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0xcbd9031e)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x134e6227c)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da394568a5)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x116e2626c)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x128820)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14be9028a)) (leaf 0x1f63d4798b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [122, 125, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3cc72875)) (.fork (leaf 0xee1cc33857) (leaf 0x149862))) (.fork (.fork (leaf 0xca15426845) (leaf 0xee5d53a8)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xb7d68236)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12263d272)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x15a29416825)) (.fork (leaf 0x14224446889) (leaf 0x154878))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x10960b414)) (leaf 0x1111c7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x124818)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x141852)) (leaf 0x1da3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x610a212422843084)) (.fork (leaf 0x18628c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12f82e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xc7d8830e)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x13e8cc)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17a2b44e88d)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x11462126a)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe2dbe24e)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x148689510)) (leaf 0x1161ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 17 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 32 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 25 4 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 43 4 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xf61cc3583b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12d8aa)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc0d7a2f2)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe619431843) (leaf 0x129e4c276)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xda19426845)) (.fork (leaf 0x16a2744c895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x10e615428)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xdd5b324a)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14267d4f8)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2744680d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x102dfe3fa)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x122814)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1376674cc)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63cc6d8d3)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11a62d26e)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe75c738c)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x14f69728c)) (leaf 0x1f63cc718b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 4 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 23 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xea1942a835) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xe9dcc252)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb2d5e2ba)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1388c0)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xbe15c0f817)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1318b2)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd259d338)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1408d0)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x4e01c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14c868))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12e82c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc357f2fc)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12ce52278)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c2884f)) (.fork (leaf 0x13e2644b893) (leaf 0x2bd))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x110e1a268)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xdf5b736c)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x144e82502)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 16 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(filled h 13 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 13 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14a864))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf15db256)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xbbd702de)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x125643274)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xde1ac1782b)) (.fork (leaf 0x13625449883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x10ae0e41a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xd9dac248)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13ee76282)) (leaf 0x1ca38c62865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x12620c09803)) (.fork (leaf 0x1922a444809) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xff5f73ec)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xcad8e240)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13466127c)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c4e89b)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13683c)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xe45c124e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x149e8c516)) (leaf 0x1ee3d4798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 33 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 37 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [122, 123, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfe1dc39867) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xca13424845) (leaf 0xeddd4254)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xb6d66234)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12163b272)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1422741081d)) (.fork (leaf 0x14224447889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc214426849) (leaf 0x108e0a264)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd5da4346)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13be70280)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x79072)) (.fork (leaf 0x14624c41803) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xfcdf225c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc758723e)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x130e5a27a)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023f44087d)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x113e2026a)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x12789e)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x1448d8)) (leaf 0x3dc3f8780ef1d43986706e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 1 7 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 36 6 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0xfe1ec3983b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf55e3258)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbfd782ee)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xd619431843) (leaf 0x128e4a276)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x20230440841)) (.fork (leaf 0x1aa2744a893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x10de14426)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xdcdb224a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x141e7c4f6)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x13a2340e80d)) (.fork (leaf 0x15a2744688b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1025fd3f8)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xced96242)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x136e664ca)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c678cb)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13783e)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe6dc638a)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x14685c)) (leaf 0x1ee3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 4 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 12 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10c175) (leaf 0x148860))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12a824)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xb4d62234)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11f637270)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc214427849) (leaf 0x106605262)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xd45a1246)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13ae6e280)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x6704e)) (.fork (leaf 0x2022043f841) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xfb5ef3dc)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x11f80e)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x13d8ca)) (leaf 0x1ba36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xd219c32863)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x111e1c268)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe05b9370)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x145e84506)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 1 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 31 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 10 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 39 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 27 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1021e434859) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12c8a8)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0xbdd742e6)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x126e46274)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x720dc1a833)) (.fork (leaf 0x13a2644a893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xae15429813) (leaf 0x10ce12422)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xdbdb024a)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x140e7a284)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1322240c809)) (.fork (leaf 0x19623c45883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x130830)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x121892)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13f84e)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1622bc568ab)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11762744c)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe5dc4250)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x14c691520)) (leaf 0x1f63dc798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(prev h 3 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 12 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 41 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xee1cc2b837) (leaf 0x159eac292))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x12b826)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb8d6a236)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12363f272)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xde19c17827)) (.fork (leaf 0x16228448889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x109e0c416)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd7da8248)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x102169) (leaf 0x13d673282)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x640a813024043084)) (.fork (leaf 0x15224444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xda17426845) (leaf 0xfe5f525e)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x120810)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x13365f27c)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de33c5788f)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x114e2226a)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xe35bf24e)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x148e8a512)) (leaf 0x2023c4778e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 40 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 37 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 43 5 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x5)) (.fork (leaf 0x102a03) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf7de825a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11e80c)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13c848)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2d44c895) (leaf 0x2b5))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1348b8)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x12681c)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x142e7e4fa)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2444788b) (leaf 0x151872))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1035ff3fc)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xd0d9a244)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x137e684ce)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb0d5a2b2)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11b62f26e)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xe7dc838e)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x15069928c)) (leaf 0x1f63cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(forced h 1 0 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 45 6 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfa1d42a835) (leaf 0x1478de))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xe95cb252)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xb255d2b8)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x138840)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xea1541a815)) (.fork (leaf 0x19e27c4888f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x131832)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd1d9c336)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x140850)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x87)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf95eb25a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc357f23c)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12c651278)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0xda1ac2684b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x2bb))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x110619430)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xdf5b724c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x144e82286)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 16 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 27 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 13 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f23dc798b7)) (.fork (leaf 0xee19c2b837) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xf0dda256)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xba56d236)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x124e42274)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x340580a012223846010) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x10ae0e264)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xd95ab248)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x13e675282)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x11620c05803)) (.fork (leaf 0x19226444809) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xff5f725e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xca58d240)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x133e604be)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x14227c4e89b)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x115623444)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe3dc037e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x149e8c288)) (leaf 0x1f63dc7a8f3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 18 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 2 7 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 33 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 40 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 37 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xf21dc33857) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xed5d3254)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xb6565234)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1398c2)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1328b4)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xd5da4246)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13b66f4dc)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x72064)) (.fork (leaf 0x18622c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xfc5f13e0)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc6d8623e)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x13065927a)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x2023e440879)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11361f26a)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x12781e)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x144858)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 1 6 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 10 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 39 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 36 5 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 28 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe3ec798db)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf4de2258)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbf57723a)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x128649276)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2744a893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe615429813) (leaf 0x10de14266)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xdc5b1360)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x141e7c284)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2444688b) (leaf 0x150870))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1025fd260)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xce595242)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x136e6627e)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3946a8c5)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x118e2a26c)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe6dc6250)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14d693524)) (leaf 0x1ee3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 4 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 44 7 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xeb5cf252)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xb4561234)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11ee36270)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x4207c0e81b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x105e04406)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x123896)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13a66d4d8)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x5702e)) (.fork (leaf 0x2022043f861) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xfb5ef25c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc4d82302)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13d84a)) (leaf 0x1f63746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x20238440861)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11161b434)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe05b924c)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x145e84286)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 31 5 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 21 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1021e43a839) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12c828)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0xbd5732e4)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x126645274)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1622bc1882f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x10ce12266)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xdb5af24a)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1428d4)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x12222408809)) (.fork (leaf 0x19623445883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1005f93f0)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x121812)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x134e624c2)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x17e2dc578a7)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11762726c)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1288a0)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x14c69128a)) (leaf 0x1f63dc798e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xee1cc33837) (leaf 0x1498e2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xeedd63aa)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xb8569236)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x122e3e272)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xea1941a825)) (.fork (leaf 0x16224446889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc214426811) (leaf 0x109e0c264)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x124898)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1418d2)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2402803004003004)) (.fork (leaf 0x13224444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x12f8ae)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xc8589310)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x132e5e27c)) (leaf 0x1f636c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2bc4f88f)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x114621440)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe2dbe37a)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x148e8a288)) (leaf 0x2023c4778ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 17 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 32 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 25 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 37 3 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 43 5 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf75e725a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xc157b2f4)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x12a64d276)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xbe15c27847)) (.fork (leaf 0x1aa2744c895) (leaf 0x2b3))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x134838)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xdd5b3364)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x142e7e284)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x420740c815)) (.fork (leaf 0x13e2444788b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1035ff260)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x122894)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x137e6827e)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc728e3)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11ae2e26e)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xe7dc8250)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x14fe9828c)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 4 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 12 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 23 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ea1d432855) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea5cd252)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xb355f2bc)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11de34270)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e27c4788b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x105603262)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd2d9e33a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x139e6c280)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x4f01e)) (.fork (leaf 0x2022043f87d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12e8ac)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc3d802fe)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12d653278)) (leaf 0x1be3746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2644b893) (leaf 0x2bf))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x110e1a432)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xdfdb824c)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x145683286)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 16 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 5 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 35 6 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 27 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x106a0b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xf1ddc256)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xbc5712e0)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x125643484)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16625449883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x102151) (leaf 0x133836)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x12581a)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x13f677282)) (leaf 0x1d2394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x14620c11803)) (.fork (leaf 0x11e23445883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xffdf825e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xcb58f240)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1346614c0)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be36c4f89b)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1368bc)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xe45c1380)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14585a)) (leaf 0x1ee3d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 3 4 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 33 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 37 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfe1dc39857) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee5d5254)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x11b806)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x121e3c272)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x14227c1081f)) (.fork (leaf 0x1a224447889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe214426849) (leaf 0x10960b264)) (leaf 0x38c3986b0ce19031c43046))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd65a5348)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13be704de)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2102202402803004)) (.fork (leaf 0x18624c41803) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xda14426845) (leaf 0xfcdf23e2)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc758730c)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x13165b27a)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023fc4087f)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x113e2043e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xe25bd24e)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x148689288)) (leaf 0x1121ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 25 4 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 36 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩,(bitC h 54 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf5de4258)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xc05792f0)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xd619431823) (leaf 0x12964b276)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xba15426845)) (.fork (leaf 0x1aa2d44a893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x10e615266)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xdcdb2362)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x14267d284)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2744888d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x102dfe260)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xcf597242)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13766727e)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba36c6a8d3)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1378be)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe75c7250)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1468dc)) (leaf 0x1ee3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 12 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 23 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf21dc39867) (leaf 0x1488e0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12a8a4)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb5563234)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11fe38270)) (leaf 0x1ea3746a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e27c4780f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe214427849) (leaf 0x106e06262)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xd4da2246)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13ae6e4da)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x6a054)) (.fork (leaf 0x12622c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11f88e)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12f65727a)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xee1cc33863)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x111e1c436)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xe0dba24c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x146685286)) (leaf 0x1e23bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 10 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 39 5 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 36 3 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xf3de0258)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11d80a)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13b846)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2644a893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10d613266)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdbdb035e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x14167b284)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x15222414809)) (.fork (leaf 0x1962ac45883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1308b0)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xcd593242)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13f8ce)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1722dc5a8b3)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x117e2826c)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe65c5250)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14ce9228a)) (leaf 0x1f63dc79873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 26 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 12 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 41 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 8 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 44 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfe1dc33857) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xae12423843) (leaf 0x12b8a6)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb956b236)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13a844)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xee19c1b827)) (.fork (leaf 0x1a228448889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe214426811) (leaf 0x10a60d264)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd85a9248)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x13de74282)) (leaf 0x1d239471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19224444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xfedf625e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x120890)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13365f4bc)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3544e895)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x114e22442)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xe35bf37c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14968b288)) (leaf 0x2023c4768e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 40 4 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 37 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x85)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf85e925a)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x11e88c)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13c8c8)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xee19c2b847)) (.fork (leaf 0x1aa2d44e895) (leaf 0x2b7))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x10fe18268)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x12689c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1438d6)) (leaf 0x1f23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xba1540e815)) (.fork (leaf 0x19e2444788b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x103e00260)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0xd159b244)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13866927e)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb155b2b4)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11be3026e)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x129822)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x150e9a28c)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 23 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 45 7 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe1462344659912101c64544638da2237436744619932080c64d445f908e14ec471853c88bb2094430445b8bee17d40e8445990a213d43c1876088af16ec47685bc88ab1bfc2fb84f70955114e1bb88bf06f1114642886f50ef61d9a227c6fd03a109f613e884c889b17cc42a4115822a15fc4294247848e090c0e4444b90a60d8c1b5807f0702074a1f1c24b07c511264138624888f21542f5844390362012220c84503be018405a442f83be05e40ed442d85ea0bcc0e9442b90aa202c47c88068853211403681df0169109e19683e6883b14c442244138e56104a20ac76b0ed22182209c72f03d90fe629a884487c709240e443d787b60f5615b82b5039106364278715031a1c621e7c845061a018c05843cd85060a240e943c199723322129c25316390efe1298b1a874f094c58c439f84a62c5a1ccc253162908261048a36872f082451a438f841228ca1c6c20914610e261048a2e843f087c5144387843e289a1b6c21f14490d5610f8a228677087c51042218442282a19cc22114110ca61108a06864f088450243258442280a191c00b13f50c8613b89a2863f09dc4d0431b84ee267a18bc27713390c1e0668980847b08f44b84305847a25ba11fc23f12c50a8611f89608467254c150823312890bee150894085f3210c34b4129908204a208bc83d022d0bbe3b78850843b0874346885285bf21443af88f50ec50b7640d84bf0bfd0b6e12283a48587214437a877b0eb90afe42585c511ba170a159c501106a192a153c84d078608bc13a429d8ab2156c430405980b20722129cb1100022c4a11dc1f50dd21c04427806300b508e642485b511b216ca11ac97912f601c62608071109d08864ff81f71401087e50e8a1f024f1614093884a8417283444c8a0e82a328e40a5c14b02a221242cd884a841328ac0fe8a2c819f27ac4f489bd112a26fa005c00b13ca274a005c2a7019e09dc4d28237132e094c4c3823d12ee087c1058221046a08e4104800b198e3314483400b80162452104c209124508e611c892c846b08d449d42218442252a105c20b12b5087e11d8968819f09dc11b80cd047a08fc4dc89bb1352268c4c989951316260c4b88963053a08cc10f8943128a24fc49980cf12610a764a9894f05390a9e13b8237019a273c4e889bd137e0a944da89a3132a26044bc888112f50a964df89bd134e223c4d442a1854224bc0f889308543087c499429d8a72211a13bc99903f2266a11bc0cd04a62612066c277053a08dc119821f12aa255c4a78943128a24fc49980cd12610a7611f896484ef08f44b9425384a608fc11d896684a708f44ba423f92ba000c4af423d92d607d44b6423b841608dc4ac420b8442082c4a44221846a088449c4235847208d44954239847208ec6628cc3120908ee0058912847308244904237841608cc4a3420b8442082c49b4221846a08844944235846a08dc6618cc1120508de0058910846b082448f42338416087c49a420b8442082c4934221844208cc6608cbf120108ce005890e8443082448e421f8416249410f8221197a32ec47e42218016242a10fc2091231082e105821f197e32f447f421f80162432105c91b0413210448b400b907a2422004c00911ae002a102c00911aa002a101c00911a6002a100c00911a2002a0ffc0091196002a003c009116a002a002c00510e2001a0fec00510de001a0fcc00510da001a001c00510d6001a000c00110d2000a0fbc00110ce000a0fac00110ca000a0f8c00110c6000a0f6c843107e21720e9c841107a216a0e8c83f108621620e4c83d1082215a0e2c82b001507063ef800a837f1f7400541938d5a001a0c8c6ab000d063e3548006831b1a9c003418b8d4a001a0b8c6a3000d05ae34f800682d31a7400341418d02000a09fc67f000504f633d8002827719dc00141398b22001a09bc58d000d04d62c580068267162400341318b0e001a097c56b000504b62758006823313a4003410589ce001a081c4e5000d0406271800681df138400340ed89be001a075c4dd000d03a626d800681cf136400340e5894e000a071c4a500050386250800681bf127c00340dd893a001a06dc49b000d036624b800681af125400340d588de000a069c46d000503462358002819f11a400140cd88ce000a065c00708ca0012064c00708c60012063c00708c20012062c00708be0012061c00708ba0012060c00708b6001205fc00308b2000205ec00308ae0002053c00308aa0002052c00308a60002051c00308a2000204ec003089e000204dc0090892002a04cc443001102562208008812710ac004409188520022047c23f0009023611e8004811708ec002408984720012043c205000102160ff8008810707f40044081827a001203fc139000901ee09b800480ef04d400240738266001202fc12f00090166082800080af04040004055812a0012029c093000901460488004809f023c002404d811a0012025c08b000901260448004808f021c0024045810a0012021c083000900fe02a8004807b014c002403b80a2001201bc04f000900d602680048063012c002402380920012010c0230001007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d00560028017000d004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1e54402452f808a014c17343f9908a14bc46f83f88d2f21443af88e70ecd0f9645181da801319d400487d10f1220ea1efc85507ca22c41ef446388c6213204bc1f9012d16fe2df884a8b8b171442543db87b621522e0c5c11095170e2e1884a858f0b1c427468380021a0a100c2010fc11a363d788528407080c417443f8d922132102c205087d02d605a88448a5b14b442244ed83f213b2340c717109d04a609381288cff0004103467d8e32213a251c003094519ee365884c8cf31b3442646778ece2142339c75f10a119c63b0885086c70d8c42942c5858a213a164c2c9109d0b2e165884e859f0b3c42742cd859a213a2c9c1fd0b2519be0fa805a815f02bc42240b181622112059c0b3108902de05b88448cbb1d944284241800a09021b5c36b10a50d861b0885286cf0d9c429436586ca214a1b4c36910a50f4610083d082af055c424456f83ee15ba32bc75d10a1194e3d988528b6716cc42445b58b6a21222d7c5af109119263da885284ff09fc426427584ea2132323c80710a9190640588548c7f200c42a463d8f56214a31dc80d10a9186640488548a8b201442a43dd87ba21522a0c541108d150e0fa84aa8a7f1514423453b8a76211a29ec543108d111629e8846865314fc423431b8012111211fc329063627cc4fa80cf108e274c4ec89c3047e185e4d389a90a0a214218dc31b13a51856428876d09f60b7a126c24d049e0722092c423024a08222e7ca6d0b9e29ba303c42d05a10cde19b81c88c071ce43a088608b6f16dc4a8431b863627721f9c3f3191d17f61f98c8c846b08d44be45658aca263228cc1b9036e074c10a851904d517ee0cd889b033d17e65c1828b1709178655d863b157916f65e9873117a916ee2ed816703da00140e9453795ee09dc57a450d95922aec4598abc89871cec4304491893a01f4312447d80020aa42c24471845e0dea224c26b10e6099a191c491108d0c7e428841509b90c1e4298219080a0d8a152c4bf098602e642280b910e602d213dc4d5089109de3398846830f06240c381c8846f135429d422188fa215210fc48d091e082e13d884c84130f2c294411583e211c2089c113022a2122066c6eb0dce0742054c8510ec223dc3ae400b841616ec104821f047a286c110831f060e002c066823704ee27ec4fe82a5064626a44d389eb13d225e44bd80a90a1a2112191c981132a0c8c4d489eb131614dc4234323934626444d089b71396274c4f04307860e26c419180cf138d0c7e19180cf063e272c4f1800b13f916ee0a88a428417295c52a85bb148a082c52345bb847a285c1c3839706730544520423d867216ec18d89e3047a0c7c4e645bb93f20c6c4ee89d2863708f44e489c7054a08fe11989ac847b08cc18389b284670c6c2dd85bd047a08fc2db82328b7b08d44bf45bb8aca263a2dbc5b7108e2534248894e8b6f21342db8847129e123c4a645b79096253c020894c8b632c0c0038b048b5b2cf40028b3e8b5321445a58251169911964238c01063a300a1ddc3bb08ca214c62f87cd18c10eee4248c5f07763182232cc5f076231821f9c3f319160fdc64443f390a6119464583f31911119623288548b4b32a41028caa864332c40048cb2863f0c1c4db83210aca08dc4c94307863e169411a83068b4b15944c8423592f208d4422806f12f5166e5988231165d16460358067109e1db4422458f90a2113c0e886b10eb91636429832b0895073655d81cd157915964c4849d1315158e4f489eb0aca158c0f6458b909e0aa410682ce8b132154405880d0dfa116a2c3c1ed03f2074a2c2c229049a081a22cc8510d6611622bfc68b0e3915c623b85b682d3214c0b881690f55064636a8190897312e42ff41918db607b20c5c8530322062c3d744f189e211d4238456d8f1a1a6a2b5c847099214f4082862a826331141c58c4681c3212c2df813101c207b22b4c8530f6223cc3d94567908e03b408c853c8263212c25681310b7d156e151829903a514e6425866d0b0612b229ac07903a514ce5e98bd505ee1d0c42742db87860b6a1f9c3f30a630fdc42943e187c22152294c22f06e1149e376885087ef20641fb88548a4b211c29f80e90a47152c0f64519836a06dc0dd81d3052a142c42f4517902a214a28ac3a90766217a289c5331089144605a80bb0ca200ac424450f87fa06ec0cd450b87520a5c135416f836e05bc083819e8a070e041c181d289df027c05081c886970d2c1a481c889d7213413f831d108d13a640a84e084a31ad4128884c89cf213c38c88f30e3503a6423853f01d214ea272c07301020dda271c3cd04c9138638a884e89bf1eb442944dd8ec6214226dc1b903a513663288653108a0c3426bc06d0161130639f874503d906660cc887d033912b62dd884a844f089c1c084a986f622741ba444f8dfe113a232cc891916119440e884e894f1014163427984f22132252ca73151106f655d81bd157904be38e884e81cb039409781d088bb208c22e44a18aea15ba24fcc73040231d217bcbd305ee2f5224ec4d7108d126e5d38bba893330340ff8c0e892732542494497867a0f6a24ac8f908b111862308c9e8927118464e431d8f160c74426447f89ea14ba23ec3e5115e0f6a237c54111b6150a236c84d078609ea235c4ef09550cce199885288d317242e144678b9217344304385988a)) (q (ReplayFast.packedGroup 6 0x31143e38c46806f02d401b80b082bf29b40af8a6e901b2f4c1818bd4901730ac61d480995262a6a322c3f107cd130655d8645157904b65e984c117a903b607680e70cf9040609681010cf9040e097810309c1061611683708307060c0c281c88fbf05d40bb81c886ff29b42ea8a6e81bf0dfc06f4133904e135413d81330c5518ce31987de900f123442348058ace19f2401c9eb13d203d607a80fb03a51f962b781d08fc307b420986930e4d1f7e31c88608fbb2f2c5ef405d80ba19ba3edcbdf17dd1ed658f821b16411ece1e183a486fb16bc06d85b481bf0df442f40d981b2037c22247b18c6e07b23d7c2bf0f5b16542cc81d08f572a6c55747a98c6e18aa3d1c8470f0e1e8a3d2c00103a11e8e42384d5091a14ea09bc4df026e19223d0c8470a92132c2a0479f908a12fc32c852c8a6319443c74409881214c210ec853076a21242be87cd0ca5086e10e821b109d1e6e1da802b04c51e4e24e853a8f23193c3c7c5970c9507160e288608f1b127429d478b878e0f0c21f47898d1618f207fc0ff01fa217a3c0c4c90a92151a2d0c5a30b4207420a2c14503911df6343868f0d05167e42587cf0b9a16fa070c43f0cf205ac070459d8b3e16740e8433186620cbc0e4477584ca22e41344771908a12ec2a4841c831f194c0c784de87ef0fdc1f786188edf0d0c195833d10a6205c2a2407180e221123b3c88305991d961fa83f70a89135e45283a4866f0cd419b43b9908a078c26b436190a604441dc8219060e23341b04763841a19fa3b0c06101611d7e108867e868f0d1c1a281c88ebb01b4163440784320ee413143f787ee101c42947558f2a1e5c0e847438f2a1a54341417f82fe04240cb47418ede0c3c427473997be2f8417b8bc70e6f2ea45d9473583960652366c3ad06560b6a364c42302460dc235fcc2918710e7e60e8bf9073d1ae65eb8be88d6f2ebc5e446b5975e2f0a357cb89173d1ab65ae8b728b532d745bc45378a6e16a234ccac115a916ee5608ada8b6f0cec55545b1952e2aaa2d6ca9715610c961928a8882a3054453245a5949629922cdc15114bd161e5258a5e87330d542d88b8a86ab0c142d68b74860b161c182835507322c9a2c3c59b16bd0c162c383050d7e2bb22c3c49f0d722b5a24fc3890d6e2b0a1c4c33b0d6a2ab219dc33b0d5e2a6219dc3250d5a2a2a192c2a3071229d2151c151067629820a8c32502a2293202dc1f5013e018c0c2805a85330a8c36c86e10532161a21ec5d502ca16ea0fdc8290d31046e0fd811a873b10f41ce423384661b32150c23313b20a842d289f0864b08cc192849f13b50fce2db83f287770eec36447338b6e1b22398cc4118a51cb66218c508e4b3104628471d984630d238dcc2318651c665f883be8e2f2f3c5f2471597a22f8a389cbcf17c51c165d38bbc8e032dfc5ca46fb97022e52373cb81172d1b7e1c78b6884a72b8412946dd95c6094a36dcab915991b5655c8ace8da32a44551400b80162a02367c00b14fd1b364ec832484671b3411989ae8d9b26ac4e2432199460c821cbcca106410e1e6518ca686733284653423d847a29a217dc23d14cd002e11e800b14d508fe17d8a4e847b1b3419c8397070e08fc11e8a188d9b0bec52946cb85f62942190cca50641118664b846087e7321c1f946c9990a0fca2fecc830bf91b0664085fc877731741dd45b798b60eea2b2cc590b6d126662b8564877f2ffc1df43a797fa0e9a232cbfb0932119460344998932304a2d8cb710b5b166c5ad438f965a0e3a1c6cb2b07190db6594836c8b532c941aa459b873216a42d68b230b362cca2d6c5ad168116a62d48b4e84a72bcc129432795e20c9a18bcaef062d14de575830487331afc1cc85b115d214dc57c45b18b622c1a35fcad30d732afc35bcaa90d6b2a54357ca870d5b29c41c4ca5d06770544524432593de0a820a8c5a502a20e2419d8a1113da0c920a8c151147516964eb849f9356270211ac93f04690f0649e823486430f0419085a5195d0c861908cb687830f0424f85a51959127e1908cb48777127c63883bb18cd127e24f8c7a8b6f16dc63783bb18c916de24f8c788acb159463683bb18c5159624f8c76877f0efc2328c0a877f126460b43a7874e119460443a7893230521cfc39f08ca30121cfc49918210e3e1c7839f0b362cea1cfc5ad16910e3e2d48b56871b0e341c7859b16710e3e2d68b46871b16a45aa436d86da0e342cd8b36871b16b45a2436d8b522d4a1aac35506da166c59a436d8b5a2d0a1aac5a916a1094e12983550a6e2c021aac5b1161d0c9e1df83270a6e2bfa193c5b116190c5e1d383170a6e2bf218bc5b116150c161cf83050a6e2bea182c5b116110bee17d838f047e28541b642fb82a228fa150c2a1071a0d541938a128543054451e4235862e159411a830505420bec2db447988f200b442246ab98d20f1c63546a98f2e15dc2f5856e8d4f2fdc5fa86a717ea0c3c5fb46a785de213a18ec31d108d0f5e42a841907ad016641b83a502aa0162261cbd317aa14cc26144ab83ea12c425546a5909e1cdc2bf46a383ea018402d46a1883211c22c2c0010b0915c642485cb0ae113c60f884f08a2f0834427821d041e145c38b44a183ee128234fc1f500fa016a103c001041e0cbc103469d83ea018c156805a88d707d4235445583ea115234dc855102e) (q (ReplayFast.packedGroup 6 0x76a3e9c89110a51d7e18e8927108d1d7642784050eb916be1da85ae8d971b2c4284525818614923a1c7d306560e9210ec3ad04391be637c8742865f0cbc116875e8817102420542b1868a0ac245bc249067e234a278c48709e1169636c855b0dc21aaa098cc45188e04c445b44d38782169222ac4b509a61152493c8510eda13d426e492588761862491c6890e3d24864298815031d247e40d8618923b209c30c491b867e0d040e44919869619fa48bc81510a924563aa864689f713ec489c6670be614c21d3cbef074d244624684ac8ee70d1c3b9490f8b961702446c1df033502de05b888d015d243629b871a891f0a8c19284a502be2962020c041091e212a021c043008e066a466c84500ce02e2416cbdb08cb23345f5846483671ef4623405180ae06ca027c04f00aa066a025c04b00a2066a20ec845083a236428945f18b9620b22f7c5f10bde0742483c70d0e22137a09cc13903d9231600e801b1006211444c8846911f223c2b247db8fb60e9a376c6890d051ae65c188c517090e7e35c839e8c531bb4155884e89ef211c3c1853a828f18ac4758628828713dc25985e5120d03ce0a181470391037e06f80f301f2140a045c08b03a501360cb804d0339242e55385e112132abc56248e592122142228c783108d0b0e42882c311ca1142484c67711ca195a26dc1b709b51bde1fa83e68de71bcc37b81d0920f1bdc269854285630ac410682430ee516360128262842f214c20282170b191436565850d154e2aba45dc84d048a0a9a13cc84d041622ec13c446f88de211a482c48b0b32240e23a8114905320a426081ec916f0e4442f458f8e820982278c59909e1099e428858f0cad099613388b704c924061d684e28a330eb428c48ff919630ba47ec21303a50b2e45b82ca8a0f142428381d091ef209c40748e985d222ec173407191d2214a037c06f00e11dd6433800303a514663ba80270a3123d626e82df09d523a634688e90c9123ce00182ff03a523be01384e3848a138a090c12106e123b608581968b1f1acc2c748e78212078c0cb479b861a1e6a46ec027061a2372471c29310bd2386013826491bf009c0e9482b85960b3c032820d03911d9e5b68b8f16b21ab2059c0b1009602ca0b3c84b0cca20aa0b2ca6d14de05940b381d28b170aa410687670b15148e2a4852291bb08641d682628a7b211c19488e10a7901ee0cb807b0335236e109826a91af049c1ba48d5891a0ca2469c2a9045a1d8a3c8c08f03a516be42483ad10a615f43e685ae864719ac3c8404180820c8c42648a5887610e42a2487390a60eb4183482f819e274a38cc3f1105d098613088c304d10b1642787190589215e427806d114a101438cc8c7058d1b2e3c185010cad1aae0fe81ec8d4f213c42b868087e71aac1f945378d4e1c621cfc8730d4e0e7a24cc6ab09311196353846487830f0436543058f6a14da11ac3c10f6a08d41828b7886db1ed41b6449f878208d424f8ada871b1ed41c646df8f6a1b7a17dc3c105f508fe1e0823e82a308d41e08150847b0f0411e435587821ed411a83548b6f0f0411a85b687130f0411a8388873308d41e087b507322e7a2cdc2350782166a468c2350782127c56a4325878208d419242a3878208d415140cf878208d4067433b878208d419d8ab08da3002c36847338d561cca1ddc6ab0775159635585648e3b21cc38e471b90e61c6a1d3c6a7074d0efe3538bf3077d23364398c1e919721cc61048c190a213f437f8656917f054c0aa81c8917b229c1d24525908e0314240852491731bbc37881d085332e0c14c8b84916b009405848b19576072c55e48af8512009c13448a5909e01b420282c4914721542f988270c7d22760ef83e4913327ac2a889e88543213c5d582f70541225e089857d033d225607980f10a291ede3aa81d10d121eda449c43b09b922463aa86cf03a1223e6278c371875222e42484750cb216ba444cc4510ce311a443c23507820a8c25283250b9e296a442c7410cb92206142828710bd21fe1e6822504fd21f6036806f09c11e6642280b310fa02da23dc47b08e6045206ecc470f323114623879d10ce03742d943b9908a00ac18683b890f717e45c648778c4e23bc3124871863a1e0c13a46cf90a6205434484de80170f04367887714b221d4438800a90ef0bec005487582be2912439cc190686306a1e0ca0d0226283a11ac873046a11e41e0487390920f04017823490e308fc11e486f89fa133c2a140b5808a010c05a486d8b9e291a435c22f10d30f0c1b848678f8e1f140f64865893a13541734863863a1dfc176485d89fe121c08a40398072211c3c1884c90b713f427f81d081af150406b853a8f5313243d44859908e1524264853e90af237c0974843908e07b424185249083211c2a484c90a8111ae267846a87630ec44294773845619fa187c30f0ee6213a41fc84709aa117a22bc4571095017603a805c8aa715542a98860900b039c402483d9096171c2c085c49077212c2e38581057d20e609382be906f0f1c33c482f88360f9a082c0eb020a1112416c5c703d920ae2e485be8d0b1a1434140e781de039c222416394da058c53748299576190c55e481f8b9e296c2c342a197662f1c5ed4233899e1892067c233019e0a8240ecb8d10332d845bb45dd94da177453748138af20b7632c82dc9023) (ReplayFast.packedGroup 6 0xba621682e88bfb2f4c5ea880d0d55124e2fe84929203240415749b98d5a169415749b796c62dda355c7450d5526d65e389b3971a26c64c98bb290f721ec4c949af838e001441445d594da29bc0b281f90ba925fe54e8aa712162abc4bf4535978e20b2174c2ed05d2088c29a49ad95b20c5a4d5c4a5153a2aba3c8c2ed00921e424d4c8551156110a33fc2290cfd269e02483cc934b20744c949a39096199c41d4945988a2624623493f927e212a244c48902291c7638e81c88bc7079c189894484c71ab415740ad8bc617940e840ab815a02ac131468f8d1e1a121fcc4770a960fe22b7c5830add0d9e1b38852933b29644ce884a93431e0c32e481d96de21345ac85f9103914b63b6852c933b166c4ce499f8916045217fcbd305fe2f524cec4a510da0daa43dcb6f109a2d8c5bb887a9087210442148f397a62f5440688f3025911ae25a846a8bab17542ed81ec8df31a2437c499b890e07420e3cabb038e2af24ccc1f903d9265e0c6810103d90bf65e982fd17a92656425848d0a7123462f2846a910f1b640f6471d87aa1612360c6c109251b8e3b686e30c2f13d43bf865c891f1b8c3bf892686d70dac30b848e8d5f0dac30b8886855f0abc357423586d6185c38e8234893f185c1b5849e8e0b0abc382449b855e126a0a8c61702a116de30b836b0b6d0e2630b836b0711166e30b859a9137185c1b588d0864b185c1b583248547185c15140cf8c2e033a252c36b09490cee1b5861706751b461b586d080170dac0058a911549118644d84608927226c2494993855e2e8a4c8c36b151d263e1b58a8c931b0abc5d247b188120fc42a243998c6a1ec21aac36b055e185c1aa86af12e20e624c5c1bd154d26263ba81f910cd261e204897d05892616093886a9307001c42f4981843611224bfcac7152616c2011c023050125f640a806d109d25ee3ba837292f3123407480e092ef070c42f45bb8b760c5a487c10b121d1dc630c88fb0ee125d629c896a8117211c3c188d480a7014c01f808a86370c6418d4973899e25aa48fc8550dd2247a088c111121d25c65b686b916dd226e64884251925143655a850c83971684335864a838f072c0e381d286d72a0c0bd8a8486cf0dac44d836692df136c2fd402980520a2413247578eae1d2c097496d91fe30f24b5c6b10d660742017c02f04c51636186858c829b0c544564145829a0512480c6ad08f31a64182407d83a6009c480402f88f200bc424405b80fa0ab402d4969839213bc1ea869e920b13e4359890492cf1ad41cf495b861a256a2b0c9eb13d215842af88608de70744379868292cb185c42389d311320a8a417c82f0c2f185c42349638bae2dea4b0c3371179257e3a9875b0a75257607f832892b7213c10c88568d570bfc39f86aa92b32e0c2ad8b8492af0c5c5628ad88b4b2e0c2d28b8492ab0aa40e448c785c6231c17242a18542119218bc71d062d0c1638e8304864f1c7419346dd8e3a1b72129c71d04a50d5638e835487331c741cc42cd909e074c21682130599254e204863a80f301e417346ab8d56074a41bc3c3106d2546186884e929f08bc350807706e1251e426878301c10d5e10d83570c9210244a3494d863a218c024808a91ef1bd447b404985da0124171494b90aa206c372864688872154374844286d3214c087838306d125262de8bbe90132b2428685e11011251e0bc83e6921f10140cb477587260e540e946738e820c3433986e9109d12164258485121d15a61db83ad0ad1177e53685df14dd1b865c186e1170916d61db83ad0c790df61ca877482730df409c85b48f471e8c3368846928b0fb410249438be208e2450c8a10f65170e2e285c300820f1c13a47e58fca15ba4a0c68b00e124fe24285cb0b7d17a600281ec864720d42f483228eeb0e4c3ba493d8096233249dc869078624e603b837a8cbf197c2c3493780fe0daa289c84f0e56144a46cc5cb08e616ca3f2c12710d1029e05180a70b2a15d42c187e4915b06ec0da885e915717ac2f681d08ee321542a4863e8977211425d88d90ee11c7657381e515c908f638e823d0a4e298a11ec23d14f5149e5368a6f14b622ac52c42af97362e641578527109d1f963aa87e48f3f1e7c0a4884883c7155c2ae81ec832b01b40f18197115a065249ac4d501ad023e0478089059924ce1d6820f04c51ece19e87b2812f012c0278043012d24c652384d3109229dc53c815f14b2161a497c84b04ee201c2df492d89e6192a495c46512532f6c5ee85bd177e1ad2020c041108d1526157884f0dd22142289c68b0d4d12ee42284bb0a92144a441c8470f0e20fa0cec19d1106067a36dc6e90db5234e42886f50efe195a465cabb038e2af2459c84f059a220c16747b5880608123c4c31d11751b6e40a868c8dab1b6c36a8abb157a2acc4598aa68e37214c40b84de8d1b21542a288f10c75197e42389d30c2e033a2bbc8530b9a17242d385c7082a07b43df878889af135c16d83a5078e03820e2c85510a617ac2bb88170856137c34681c1038914de29b865e877f0efc32f436d877e1c6a18bc31706d90bee17d8a7a8e3b08f453e465f91961c721c7c8cb18610e361c687b5071e2daa2ecc38d16cd175e1c68b648a0b0bdc427812d0bb2175c26141e98a0a211a0f2c1e5109207a432f88448f6f20543db477380221dca448c1df0fbe)))) (q (q (ReplayFast.packedGroup 6 0x13cc298403380662132228c45110a11f561e387d490df0adc0c4809f00b9207e37f886e85970ad416542c9903e24c2035c06b0591267600c801502c1247600f801b02c1056e093815b0b8122ce427821305e622ca44fc02d016100d613f803504e91fde1d688bc89d3086c10684e9109d06560ca884e87b705ec21287f707b515ee44f884c847315ec11c489f934e08bc13f479b933a270a3aec5f1057d1b6642482450f3608340a2437786f6227c1bb4139923a04e233dc84d0d2619ec36c826a858f213c10c875c832b083416340f78226065206fc0df01ee03c42814a19876a0992116c7830151081e1168206923b214c2be8817031d228e42a88350dea247447d88a2942f1d5442a4a15902e191a252c8150949246648c81c893db20d4428487990a2094412284511099190620483f50c811f36426831d09d621e413e43b18f9a0ec24e1ca591096212452285cf138524e649c837090df17dc437493b8b7a2eaa47ec9ed03a522b6117893a8897214c0e9821508950a7e2dd89ac852f2f7423242958e820b7a0dcc1b703720a5414b829f03a516463748926859f1d04427842d05920b3c2c888fc851b0a344564a0d85e6088c43149e390c21f0c350471b8afa1c6a2c2c8170eaa203a1efc10306f90d2603b8790868f215420c834707bd0b2e1a485848593213c16582c890132a6c55a88089363010424682a685a3086416844f7908e19b427a848d09ed262e50688508dbb08bc02445bb905e0f0453189c9153a0cec4d88316894b215441a86e90a890bf65e98bd50e7e174a0b2c2fd17a5058e1c489e282c329b453781651092173c425816302c10c5e41783c114c627242c384a50dba2a4c1c48317131616ea509c8cb113527b6281822506f50d96087838306c91cd642a88150e6914c63358530926f179414681c28e6b1d542a24363926e0d8a334c0670e69194633485f30ca1238e3c9869c8a2b0a0c28a45e389361c4a0a6c14d04fd0a1e1d48287089110c635e8972852310c42f141cd89b60a4445641c395762af40e681c703860a444714515844609fa210c8810a2a09aa18dc4210635025e26d809703a524b642a881513d91946328892c923b21542f9891c9423136c07c88ac82c305840e94a0f88ca26d45ed4a0d8f0625ac0544a0b93b207b24a7c419129d282662a8564836706cc622418183021a8a04bc067012d11ee23d81d081cb137c07284e0940f10644354a05808209e220bc4170635280e0f286510161280654d8909921226b22f1c3b30bc5207e26989c9103e24ba1e8c51507a127fe12f80ae93fb1f341d24199836e0662019c033051209e20ccc10f033127ee5628326897318dc25c49df8bae277a2d5c82f0b5527be5e38b6313dd18ae26a862a93f32e4438249f788f2178414d49f5853616dc2f084788b57134c4e44301898222c42d542fd97aa0c0417e49f3818204b24e8c84d16de17e44e849f18efa0742403c80709ed0e5e428839693df2ddc4d949ed8eaa1a32157c2af0d5a11e4001c8290006071a1c3c4c90c5d0c861c3832093cf1db422849e583d21e8a4f1c5e10b75268624680e88e3b17645bd4119823211ba184c30911590d2e1a5871c918f1274463439783d20e5a228c4f513410e5e228865c86730ce41cb4973908e25cc27b44b5896a1382485c90b1359233e2c081ec8ba727ac0f189e88ba317442e9886087bb233c1ee49e1819e161a4efcb7b13bb2e444a6499190b61e8a4c7c3f500da066a4c6c9eb01fe27a24bfc847091a19b444149778d6e24aa36eca93153616b44bf4305979a2f7a14dca93071211e44c58304852b22b414d82948bcb2aec55e81cd12ed16ae2f28a6c8aef31141be8c4681b712042df40bf8b56036c2bb40a7817e17d4053438d8dba0e32129c25307191b7e36e86de88c3094c36f438788c20e1a19cc46106711c164c6870492d326345dc494d931a2eda17dc2fb132108f611e8990864f2b7c193492f94f2263a468c18312d1170e15f85c28f131dfc4a6451183ca14421fcc3f91089185e30b88508ee31dc442a43238a020c8a375c7830f111b6e36d885483df07bc4974217803a006410b458b8b16213a25bc6eb096d12ce25988d08dc71b8c428448f891e2142197c2a9065d045e089811685f308c417c49d780c2065a44dc9eb13d2275c401430591360c123edcac50b75127e5e687da852b0a5426d4317893e0c5a4c1c4a50b59139e177830d09cd130e268846e85fb0bf44c184c2926324c44c749db8c0613b24c9cb8f132526c62f08ac4903b20744d849a7845e269a176c2ed10ca0c7422f405580aa0b920fec9eb13d207f440149d9900a1d3c074477790a21da43bb86768d331a6418249d7800a078a443c38f18791a6635586988ecf2d644268b6f0bf2098a1bfc37f05311b865c18b850dc2221a241c4830a791ae64c986b90ecd27465bb84aa92ff25fc0de8ac481ef03dc06f49cf95ba0c9a4e6c74f1009272e6228775188d272653b898e91b70a0c46d4247848e131a4e3c3eb07cd27161ca877391e620b22f2c43d14dd12de25b85e4898f0f543b981c889572e344c941fd83fa078a139c4c7095509c6138827308910a5614a88ac9387161c252417d82fa06040e449c1808e0154474425184a221422f2c5e510dd090614182408b2718d42c949bb894a2a72355c4a50b61) (ReplayFast.packedGroup 6 0x76a532c7b903d9298662287c3188d1b7620c86dc8dc31b842fc884c94bf053c42584f30292212252ec4d3144e291a198c85303920cc4085830694b7173c52bc9e10d551b4652c86d0886b10d4355494d93ba253451fc97116ed1bc62f885c4896b0a0c51f403b909e1bc425a40238076008a3fbc32b078609143fb4a55937621b43434a53863a19da528c84d050a24be18a827e8a4f053c4254519837214621b3c85306560d9a269c4d3139224bc2938586949f11e40b086aa949b260c4ab89ad149706f44844a49908e274c44c859a9487272443a80ce94831aac43a85b090d30cfc11588688d030f0c1bb429388920d741af8196851b213c410868082fb0aac20c817d146d07360e6829309b5073614681cc9473180c2f84909954e1aaa39ec9bb1211033e06789c9125e149c4f046d18dbe298c4978a27148e27822d5c849148a173c2d544e98d0e26ec52385cf147229121a3c6d10e79021e007821b09d2021c2708409068d1d8e3b1884c82a31b7c0a8494d972625324b4cb9312d11c165c987048dcf2e444b445d98bb21b9a512c5d916f9175e2eb86e69447175c5be4327958e0c9a4d6cac713590bee17d8a9e90ff0bec550400b85f6002a11ec23d153d20be11e8aa08b5b08f4005436b86d616b22d8c36b0b611a1e1b58a9c89a720bc26943c1905e0f02067c0cf09a519861db83c70749193e34381d080d701ac427463990fe21322b9c64f10a902b60568572864b25ac31c4163864a058a27dc83509f5192e2cb86610c9a192a3c0c4f50f011216242884a895f13f4257473594462142348c3c50d21129625288548b27090c2c943ef85560fba196c0bd0e6905ce1968172816f02dc422446b8de211aa4fbc277093a14fa120c2230481270e5ac82c88e7b1b5451282528dbf033c1e042c5909e0c3410982c488a31db4066896b08a10b264fb823f047a274c06782c90e7a2a8436f850d153a274c067814f0292270a4c3caa70bc2261a51fc21508911cf60058aa10da90aa6154873c93ef052452249c78dd22142208c411138d24a61c489f691cf01b4473449189221a8a1f3c6b712510cce21c8409102a0ccc1f340f781ee212251ec3f507e2213c34488529477211401587b50161267600e801503be136c033816d0bf514a620c852887c32eac42786b707c1176e6228c470f8a0e4c5368a6f133a10d44a288490bb628e60af884a8d73274435c84aa8c5318a44ccc54910a915ce0e88573133128de1fa899388720cf41f346ad8956264c4b886ac935f11e44ce85df135d0b1e427830d058d09ee336858304f528d600088be9467211c27e84cf100d129e423877f046d11ae2fb846a85cf213c03284a680eb01d417348b5908a01b418681df11691bde19e84390ded130e26188469463049c503c33d140d047e08f838306e91bde0bc86f691d7246c435450f80da143a327c82708b618fa242c93f11d612120f2c1e50c9e076a517c33908760c8239dcbd30e762f5237bc2ab0ded28b65b7884d0bf21c02515c28f051928a63ef86a28c57209c31544e9841e13a442947818cda1e0224ac851092a11423c0c48d0f061e02513c84b14b2173c5104a259012273a2aac55509d904060c681010be10ec61d882da81ab034406a85b294471e0c46044af8dfe12ba035c42d00d6074a357c6af0b610d16009800f10aa0d141eb46fb806a074a373c6e70df625c45bd48d591aa211a2c3c82f0b0d288653189c892a701b40cd898f12a5287e20281988f1f199c3c7458d84961632353c84f025e0bbc3534241803e006412042ed85da211a296c52d108911fe422852308fd28160f581f310bd244618687708de705b40ef81da8d230f1c1e1891110991a1e34886870de5128e2e584a290ef19b426a8876930f2acc56447c1806a1e4227bc7bb0f822182206c49d09ed08de423866d046d046e08d840c8ee320544c346518a920aac3b8459d8b3a194221ac5df086916962d284aa80f3213c21680790599238647084da8f6b2144186884f0e821ba426e430b86161ed2120c42d042609022c8c59110a11de618c885e8ec707e407483cd14091bde20c86f6892f125c42a473d84521d8a167c21b04d1089601982ce84170f34112820a8a830a0c39e434f908e153c3bc8540869b0d341a781969223244442543ef87de109a203c30d0056101a50ec8470cd614044034029876a091401449998f5a15ba4adc11f06f11e1e0a086968e7b084c13446a192d62142317c95b109d189e1e1833d0d41164e107867e884f106421344978832125a075c62d01d618922b3c847091a159a1edc62f07b6189a2bcc5790b2510d62ee899902c1105e423848d0f0e19b426a8444840b10d420b41e183c2081231cc1d10d2a1bca101c8210c721cf43df82029437029c0e849a78556151239ac8550dde1cd2498c8550dd21cd2454c84d0f0e118a353c6810d4e01bc058487f90fe074a38dc71b10a51e6e23283e185ee2f6a1eec85507ba0f82262c44f10a912be25784c50a851b2611786c88d5f20bc3cd436b8d5e0dac4244719909e030406384130dca1a022ddc0c9018e174c4234531908e13d43bf846e805f091401742fb85f629b411e823f148e29144548a6e88430914210416382c60c5a0b9c1730e310c9619285ba853f0c9414f45158a2a21321b2c36510a50a1e122828689e7)) (q (ReplayFast.packedGroup 6 0xfa61f4840f132526be3d083a690e70e14612479b8d6e1e6a3d0c2f706091776423877f0f4116c62ee86e08ac72a4c5228aa70b6221244d7829a8997053c265416190a60cac43940c9937a0dac4628a93148a134c54d8849149a158c06481608ac72a4c4de8a4509a62a6c424884506d6158c52644838a96120a105c84d0416074a260c853075a0d9a1b5ca93148a134c54d884906d60a8c4ab88b1152629344ab84c102c10fe61fc81ec93732f1c3dd89b293072a4c4c1832692f308f42d64737953e0e9a299c3ad048a0854141826a8097012c0e944cb90a61fdc03241cd8a662a5c39b8a90829b07340a6446f899611ba2d4cb590b5109ee2fa827a92e726f4524884486c3214c202836090c32a4c40682ff10c2293a447c5f913f121b64ee8a9690c3190c46588f280cb019442a843900ca21540bc8345092e0adc45f45d5875a1d0a139ca8114ca1752066c0cd04e50c9e4fd8a4b064d0f765428bb280cb05241ee8065109a212c4228849014e211c0ebc8510dd2075c4f344d7856e22fa1eec14900ca21444248847108a1db427a84bb109a1e0c1ee884b091a214c19586e90cda11ac1d6887902961d0c4ba84d68dcf30ac543866f0e660ce444786c0881b20c4419886087eb188c21543dd887621443c1859083af11ac4b5406580ca213c42a843902f20fd415583dc80cb21440328845109613ec0a48848801320940044065829221445d589bd07822a4c11e8a5d15a20d1c40489cf152a126c032884f16da213454d8a59109621144248a450b9e161c526871d18aa2f9c42389d3113224a45ac8a8516c62ecc423878309ea212c4bf87810cda2efc37387390a4a30dc17b8bc711121bdc0eb438f871e2a32180c301081a29e4436836a86ab2d641aa472d909621344bc88468cdf30dc3984307920a286a0ebc82d0e59019618381d700c90c1e18381d900c90c1e183884f0dee212c2e78bab07822a4c11e8a5d15a20d1c40489cf152a126c4278a9b14b219bc4268845109625fa337cbbf05ee1c4c62a884f05ee2f9c4298405184e2eac1c28361148a161c52685e90fba30dc545440d837a0c02183c149109101964538064852f20b414b880d13721ad2032c84510a2214c1d6884f109a212c19588b7060e042c4b9824b07c625543ef8065081a19ba4b9c853075a213442587430296211c246866d09ea1e043c1853912e6038254ec2f715390c065538aaf12ae0c045264a5d87822972396c3a7077e0e3c4438733189a1cb4517469b90aa1bf434d492590aa1bd44138924956321544138ab092972154413894a95631b9430c4aad98760c84627872c952f2efc17b8a9695571b045174aa996c21b9c39c8a8a952f1c4c54b48078cda201a421c78309ea210a468c06111a124d63bf893491bf1e6446688de8fff1ffc3fd87970f2a2a9642d86569547117c4df4aa1853a07b243ac87509a513de27b841288f7216c23d4a9f8bfa1f7254bc90d152d2a3e17b8715060a0db45474a8d8e662a3254ec715060a2a2a43ac87514412a665e38a7f13650546067887502a12a263988a88952f1f745474a8398562a0a54acb590bad2a4638b8bc7121a1b54547c725074e1ccc4b68a8d864231343964a8b921a0e9c392896d15131ccc62683390e5b159436046bf8d7e312a1c7c38f0e592a1e1c78c3e91ff23fc3964a8391fe30fa53dcbcd17c11c5e5e587168dab2f2c5f045ad8b5a1b52005c00b0da91cce63e8732877731f41dd46c198fa1b02530cc7f0e6528ae63f86c08a8701bc2a149a3906a2152043c011010d17b6212897a843b087442941cd9456073219dc68706750c462198310895f268c425436b8d0e0daa154c5ed095d090e12182a8865b0294196468789a61a1a51fc34308a5272602e81c8934f08c41ba415182a22722480c49b0e2916962d28bb28c7b0e54480421d8d161f1431e4139827208721ffc17108c50fbe10c858c875701fc229431187560ffc18881e08263061c1f740f1826203c42bb473f8366298414e8a7a886b10d423c473b988a311c408839511351a6655386988bbf08341a541618bba177c0b04739977e1ce42998bca8dcf2efc38b871317960bdc5d489de8a671b9c51f89688a0b14cc39d85048ba31cfc0fe89288a0b1744282444b90a60fc4541844a89db180c2a984ec8c5318a44d34a8596c62ddc35c4a8390a60fc41b44643957a190c55d4a81803e00744ac4a7f8182030c3704a658192032c37047bb802a005c4ac45e996b2277a100c2010f7629920b0c5e902c129f63d481ec94f7311462381b311121f0c2a943878c6e0e1a3ebc91d11351ec63d8842683f707ec3eb43db89920f6a52bc849148a177452b4a79930606f2531c6ad1765290e5318a429043214c410868900e129de255896892030a6448045638bba158a4efcb6113bd29d64dd898294e71b5c10049df944a253224cc5f913bd124e2498c550931248e0ec8ad085a3101416846ef8dde2054491436790a6140c1b34a5594b2212c368859b14a9203e4e3880e920317844804a718bf227720dec1bd12ad11965498a4c87c30f842324a6d8b7a2efc5e346298c522142535c251063a195a511c98715262022464cb6114450bae17288c905d5268e2cb89a28313062445f4a6996c616a21f3c3d5084d0f861f383e092ab0ab44aa43eb881e0fac4c94a67914e) (q (ReplayFast.packedGroup 6 0xc1c4bf84a70a6228b4243873f0936050c06485e9153a26945d94307829e212a0a1c855104e179c0a186e685cf21542f38a1485bb121c11b428b851602b4422848f108d0a8642a881b0bce2ac2145c84510aa02b414587f7109a0cac1d682c304a222f41e2897f10950a2e5d5828b16de21342fc8ad1108a02b44238b59137a0f044e98899020220bc2d684610e02126c428884f0a4e30944298be7186e315415080ad10aa214c42886f504e50a865498809139e258c4ee814906d626945d98a8f188a311c40887c50a461354298428b815a215442886f510a6211416186b30d62152c42a427390aa209c2f384a2849f120414541cd8b92173451c4151988a311c408863c8203054452e40f3902a212442284bf0bce19642be82dd0c6a265c0a58570815b02b408088a7137a0f040568a93047a1e4442380f310aa214437481490b5620244bc88451132274c52286871092173c4b28983071a1db427a84bb10f2132c0e68ba9177e19b405384fb03ae2b44516836b0bd2126c38b824e8203053c03240ad908a211c0e680f30f2221540568853075a1fdc426848d10a2053c374876d09ea1e0c43c88930292052c3a1879f109211d440d84bf0bce19b429c85bf117204042d382dc815b03cc4238791015a2142126c96b13cd02b605681491091073642881cd10a6211c0798791108a2154374876d10f20cac1d6846b0cda1fdc45e884d078e0f142468781029625d44a341cd90a203cc42381491092211442a8791014e09cc4de83c1049a2a4c11e879101e6211c0a485ab1012211444c89d3148a1a1c42485cf12ca260c4bc838d10aa13ec568836b0bb2029c336846b09ea1db425d86e910f2315417b8bbf186e08bc1e187f7184a2f9c0eb8b6f0e3a223c389824f087624b447a8475090e2d644d2828b16c222240e6427383ae2132127cb6f0e3a2f9c3fb8c2515a21e442e78c55108a211c44c89d3186e26f4139831d049e0e240a78a5884e72dbc38e8be70a4a22245ac89a51551093e1e1822f0f2230dc42289b1006a145413f81c708f22d8c43d87391516222423b828a849b1e4407988470292212442880ad8afa21542f3884505ba18d4053865908d612fc3b684f50a5a107423a854f0a4624c43aa80ad106220cc377863303261f243db40f381e621544f68847108a17cc52f40f3908a211c44c89d3109e0bdc5d58791177e30dc4de83c115a2053c52c8a5d14aa20bc28685ad139e0e340798853184e0e14126884d16da2a5424d871310a22f9c4868b590e4a258c62a8733145e1b042b28c4d12da0e9c3ee878106c209ca126c0f30fee214a079c9bd0782053c52e882f13a62114423889914aa14342d68ad1139e0e3452c8973109e0bdc5d58791177e30dc62a8be701e610ec126885510a203cc47c8845108e13d40a787910cda12cc12788550bce205c079843b108a211c42884f517ce31544de83c1029e297441789d31132295428685ad15a2273c1c68a59109e0bdc5d58791177e30dc3fb8149184a212452285cf0cb215f45ac829f0972175c5b0849b0e261e6a127c84d091a201c045854d0a9e242c0a48848849b23ec2ec85e90292126c2328849148a1c4c1c785cf053611fc15040f395a226f41e0814f14ba20bc4e98845108e226452a850d139e113c5b68855109a2d644b1884f05ee2efc5d585ad071a2a5424d871300ca205c42887830f2213d45f388b718aa296461b866d0bce1e0418388071466120c4248a471112093c2328a970ae63094150821906fe093431187550ca21164079830f05cd113e5f38c55137a0f040a78a5d105e274c42288471132295428685ad15a2273c1c68a5912e6213c17b8bab0f222efc61b87f7184a16a45d589bd0782053c52e882f13a62114423889914aa14342d68ad1139e0e3448e8a2d09362dbc4288be7089e052442445a991f617642f4849b08ca2a5c38985730542311462387c51022274c4228847113226f452a8a5912e623ec428866d1086269223fcb630b51113e42a85e70d36205c3fb8c25048a0f0c2fc8c550f2230dc42286590afa029c25c85af1756213c42a8845089e13c45ac874912c611fc43645af8d1a12cc3b787550f5a22f423a85ae923b21144288791060e0524424447f908a3114623881111121f1423f490b90aa179c41889050dce187422e87cf08ad0c1e423866d146621542f3869b060d23ee5498845108e22644e989bd060203221bfc845108e22644e989bd154e242c5b08a8516ee27d4255891d06fd1dce5e388110ee51ae66228c47102227122d4c5a90d711e6e4238bab109e2efc4228a25129a11941c78a8b054222244e88783090511fe23b847e8f23053c425438f874e0efc1c746e790aa205c3aa842a871f1b9c439838e839b2efc0e64465977e0bdc3ee415f88ca057c1b5463f8b061282251c855094618fa2b9c3a7071e0efc1c28c250ae50ba621183c3045e00d4174457398562a1c3378733186e2ab22a5c8270ae6116c251c8fb0c310a2e2a5828b094516c63dd8a7f12890fd61178034871f0e9c1df8887151210ec1c74273948a21244ef89dd0b620a7a127c3c109a620bc343850d139e277c4ee8273053d093642a85e707ea201a091c423049e093409188ea8907120c42344cd845e0f2c1b9440f905a24ec3cd436f988a311c1b783950f21051e2668637028d) (ReplayFast.packedGroup 6 0x309c5f38b5909cd051e3db84d5104e051c34a86b10fc2036445440fb93a6291407d89f48e7b21445f38439124a2d642c3873d09cd1ffe1d688510dd2212c3b681d710f21d0c4ca44e796da258c5d4884f0bd2206439b42cf909e206c2bb89cb097a1cbc38c80270512139c16743c9874e0f223c2c849148a296a06dc84b0b96036a3acc21d0be103ee4f589e9118a03ea36ac5db0eb22732225c84711121324074853f0f0a1cfa07dc0fb08951a065df8ba9109e1f7436a89b90bf909be13786808faf148c61b880a8cbf21fc23f865e8d8f215421c86c702f22152363c497068a0adc45f42078492081a187c6c7061d1cde39b8a7f0e911eee5d489df10321ee65d4884f0fba1b5454c812c8df727840de45b1811a1bea247cbbf12c60bdc40c848f184a214c2d785b10c691b964298c27070a1c521c3c3870dca1ea22edc8470f0626821fcc90d0fba0e9c38a85dd0bb620b435583f88f6f211c253827b10b51e4656887908cc7032c06380c30cda0daa25fca69097e02b43314471878611c23cfc22f0d0112e632c84b88f371cf440c42338cda08ca3c8c95702921ce23c0c84b0cda20ea39bc483177e1d2438a87bb0e6d198e4d7871487b719b41ed44699096198c2344749977e29dc2598715074e119436a8ba9136914d65df82f70a690f264b683c88e731b4452c884b109229142e789e1135518f61d3863c8e671f7438bc3a70e2b24341dd46ef90a221542f386ee8e271ae42ee422d90a207a411688468e0b0c145368a7a81ff03fc05b46ef896e215437488170876229434d87970d0d01d617a80748bdb07e41c381270bd909ce42a86f504e51afe4e98a4513c2295c35f45af977e178c4ef85ae8dcb10944c246e394a21082362ca6908e91afe4e988470d561f5c1c446af90d2060a356c855104e0b9a343c85b13151946056890d136626bc1dd43c98a1a0f221fcc47907f115ce5d48573109d0eee4b688ff077518d617b8bbf14ee11941d383bf136618d22a6c7f7184914e65b6871d0a71152e4ef849b121a1c9426983390d8214342a5896c886b2a04532854d086918fe4d9854d08f118f641685c88b5f2434392846509a60e9c2d78a2e8c6b2f1c41685dd087617221ddc50d07762aaa318c5350bb91726443873109a6172419045ef8a1a1b022d6cba907ba2f1c53d83a70a6e16b42eec8870e62134c19c85c98d821596286852310e6202a256cb6d12c620642f484ad121a1c9426983390d8214344b68565074d16be2d286c08b5b2ea41ee8bc7052d16a662488730d7d03362f780cd03a1169e1d385a592da14322c0c31d118d15ce3ee86d510c227ba005c2fb001515c61e0887e8acb1f7436a8bd317aa20345e387450b49153e14c8a0e837b29d40de89091359153654087bb038d12ae5df82f70a7217e425540c98fba1e842de80c8852f2ea414b454b874e1f7436a886107f10a2e145884e8a732db42478b59103114ce5b689b707190b7616e88468997280440c44bf94d2298a241c483129212b214bc4bf018e0a5a1eecb6d07b912fe5d4884f105a27cc14bcb6d052e213225dc75502710f261f9880b145e312424941399092214c1d2814b13fa04e20a8c80b0a460fcc517849318921afc0a88966840b0f240f9820487f329a45318bc6871b2d6423a422196b21182079cb5914c503265d589b2815b0bdc2414065815a1bdc1108847108a213c4e380650996214427a876d0292212425d8845109e12fc40d84f50eda0634064406584422114423884f015a271c40a833d0872214427a876d10f2053c425866d00ca052442480a7076212ec0eb87f702aa052c0a983f90a260e32032c221109e053c4258845138e21443b68065029203ca1fcc0ad08720cf442483b1078620544e38845083208bc31383d5069e0c743af85250ff608e44338940871b211c33684f5071a177411cc8490be208e40f6436b873207b42c086308193211432c80c907f10886056841906d60cf40bc8221068a0adc45f452d94ea0c9a183c5ef060d11de4948a6886d710e40564101952604041b54207856a081a11ac16312522d8c11a424f88ee093a1e0c3c110ea2972293c6d10dbe290a291cc4f14110eee62683ba8a1b313450444f9985a30ea27bcb63144913a662a8a6089a7315439943f398aa0fca259c9f90e2d12b638287168937126c38b44ab93f21c4a247c7050e25120e382871488ff26ec28644758d5a25a2230c6ad176911662558bb48603227c422410182020c020afc10102bd11563ff8850889f210c423407d8a6601f220ec9e710a10e3e4038846871b24d4423438994821aba080c10109d10dfe4e7834715290d8627c8902810f07240438246869f24e42bd430f8d8a12b2183c63f03a10a2e344828c846f07b43dc8a728287058c40c40ad90a221540568845029e052442584fb109103262f38635102502b642280ad019221340a7897f109503260a180c910a1050e3fb88528193211c42a828b029221240a180ad108a03243fb883310621b8c33684f50efe13540538455102a1b944138531046e24d41a7854d090e07443aa8689027a01c427b87268287053c42540c981921fdc42940c9937a0f0442a828b087621440a48a4509a620bc2d687f7184a3154419883117ce2eac4278ad1015a30dc422884713a6259444c84d509ea13a428689cf071a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ecc0aa81530762052c0c4413990a615f41d8818f078609140a5815302921b1c0a7884b0be204e40ad81e510d213ba0c4c8530afa21443c1814f10961234363884f1036281c3138127043a1aa40c486bb12d6056c15485f08313214c2be82450d8e214437484550ad21c6c367821b10b6091c442886f115e1dd2004c8a7001105463c1848d109e1ba440d82770daa0a2c3cb84468267204414b40d989de2242004c851108e21343c1814f109612345b680fb0b9e1b1c42786e917522b444e18be714b2179c25b8c370012029c4b58a5d0ae205cc0c4814f10a2211c07d884b109a123436385e7109e12dc00480a712d604cc336814b01b21e041d681d7137e17845b685cf17522b444e18be714b21b840a889470e020f1c0a48743148a092c124815316b213bc370832b186e21343c18b6d0dd22b4409686ed12022efc3ee83a7077e17744168bc7136620644ab889113a606b419d84530706226a0c4cc2516b2052c3c086e10e02062406c812d0dda2efc2f187330292277452289630b0e11fc4e74189829e212c3368851096e213436380a712d612343c0857d0f061ba440d8455031207b417e847a83131a2c0c583ff00e105ce336828a81b3212c33685cb08f6171405286210dcd0026426814f108e212c3368851109e1b1c2f38783091a1ba440d88530266052c2cf80d909921b544028445123e00243b5817281b3053c363884f108e214c4268851103603ec425848d0f06179c25b866d029604cc1d68ad10312036c2e587430b8a094430f86210b0611ec215813f08c603620c4cb6d0d8e270c0a7884d0f021b84380884f186e21443c186e917522f9c09686ed177e178c37283a702a21f720b9c8230aa505460a7884d0f021b845d489dd14b215c452e884b16da173c0a48a450b0e11fc4e78b5912c504ce07d8173040e135a07dc8470d8e213c5d48ad11386053c07d8151114e17e442580a70afa19b442884b70bce173c3748be714b204cc122884b014e15f43368851096e179c2f08aa70b9e1ba440d8be714b212343c18c370fee052452e8571184a29144c38b590b0e273c4d585d712ae277c0c4884b0cda214425b80a712d61e0c2be85e710361ecc22a83b702961b3c0c787810d0e11ec3f78a7c8313052c3c0859f0ace04b44808733099212f43d486370bfe209441186550cb613b2099cb6f0e02052c3f08149148a1fdc11f8c25144e2d6443f8987139e258c4ee818910fe261c4e78963186e179c2f08aa70266204439b85870f3506260c487f7184a0f0c61b8245014e19b425b85e70dd201042408487025a1d540e886e712021ab44108bbf045e09e42a782890bd906260c485cb03f61714101857d096e179c052879510421a6c36786e7038220c441987530eb60a72101c85b03a203543e487cb07620d0c3b782e710661d4c14e41fb9096029c2be866d096e179c37480c501b611ec05287950d12208434d87d30d5a1a0c0e0883305f207ec3ea4189984a30dc2be85e7103604b40b48901099212f43d486370bfe209c41286550cb62efc3ee83a70e2a06cc39f89da82a303ec423884f109a054421c86ee82a31b1c4e18ad1029e29644278847109603ec053884d0ae2261c4e78a95091a30dc42884b712d617845538be713a60f240c48c2516b2104c07d88510d8e213c42384b7029e212c0c48b59184a213424680a712d60f245df86e90cda0a2c4e989c315a229640eb89bf0ae2261c4e78a95186e1e0c5b685e1154e173c5d48be7029211540a58791148a1e042cf89470bd220643dd86e10fa2126c4d983a7077e2f1c4b6873105fa1a1c23d88310fde04b40f68203105a15842db81508827052c3c0829712ae052439c429d9046187414e854682d3309461b857d0bce1ba440d812d03da24042a78bbf0efe1354413894b08260d0c39383b102d11f8640d84b70afa052c122884b014e19b43fb81490f660cf41db87d3090e20f439e88d90bce0e1c0f6473d843a189a399c54f177e1bb626a88270fc1159e4b586e901b611ec36187950dd9153e09688890e650bf60a78419067a212c00088210d121df445f86830be221bc11885c506fa235a0c4c14f10962144363884f01f62134423848d096e029c4b583c9177e1ba4336828b13a6270c5688a5903ae26fc2b88987139e2a5461b8b6d0bc22a9c2e78ba917ce0bf40a7884b10a21b1c42780fb109a211c25b80a712d61ba4336828b0296062217ec14b0f021b840a48a450e72255c5ac85e910321eec24d89b3074e0efc2d68bc70bba27d417e882c87931be43db4189840e106419583ad109a212c24689470e86092c0a9818907aa1912145c783091a039c2ed85670516216a14bcb6d10322ea42f4884d109e2efc25687bb0936311462383a7077e0e542ee88f30a9d051e23d81ec81f7214c3fb814f14b21b1c568884f108e212c55385e10bce19b4426848d186e0524522823f144e21fc4c389cf13862a5442887830dd2274c39c8957100e2db4568814f14b20524522823f144e21fc4c389cf0bc22a9c363884f1036211c42585cf0bce309c42983ad0cda21342468c37070a0cac4e18a950e7a274c39c89570e3a2ea42f488510f061ba45f3814b0f021ffc4df80fb07ba26dc241890d0e4a051c426878110a60e1461b8c2717ce2efc5e387b916b20a5c1e4480782961e040a38853070a) (ReplayFast.packedGroup 6 0x29c426896b02961e044e18a95186e19b41868be7091e2eac37481770261032e426814f02922124425866d10a21e0c24686c70bce032c1d6832b117a0f1c22b8583028e002409c88b700b6054c0e441478c5e12dc0a3896b106220cc41b878b029605ac0b3893f0b7e167c4a38399039a1ea426484bd0aaa11720a3c8510f0612dc221868712d604fc3c54139875a0fba07dc14f0292212407d8853075a032c425884d114e1d0c0a584850012086442386c7104e179c0a7884b109a21443bd830d091a1354336867b06d6043c3d440fb829200240a7884b109a1b1c42480a7104e179c0aa88510dea211c3d180fb09fa13fc00086b102721612087c05b116e22fa07dc991108d032e42386c710a2032c4198831087609241258251109a0524424800915a2053c425848d029622fc0fa866d0f02167c09c80fb00b609ec0874139909a053c424884b029619b43c086c7117e214447c830d014e1f7c098c1f50f06123434e88e3093a13d427f885b088a1d543be81e30851043e33685e7109a1e0c413862b0f5218cc0c884630d261a5423d839881db269c3c540cb81961b1c4268251108e1cd442887830492053c52c8149148a08fc42588490b9e28840048ad10bce029c2c3810f117e016c07680090492092c0be40ed8d361a1c5ac80ec821f179c40b885104e6115447b40ed9386053c42585cf14b221fc23f89cf152a2eac5b68c370bc22f9c55389ab12ae18bc24740cb829e1b1c00481491092211c42980cb0432309c428884d118609445b68a59148a08fc42585cf144221fc56889c317ce179c61b832b070a03b437a82a1104e13541618bab07ee198c4df83630532226c2c3870108fe273c4e9829f0e3a17a43288b59103103b642988470292002406582490496230c56880ed00b60cc207dc8530492092c098805b01db0bdc5df884d029e212461b85e110a6230c1288b6d14b2291411f884b0b9e288443f86c713862f9c4288aa7130e273c54a89d30e72255c38e85390dca0e9c23285e90a662eac374841d137e27d40b08217021e200a065c249049610e409840c7878e22f2060c5210a7900260048149109100264538008805f2ea424d890d109e26cc08c8bc7102229ec479863c8013213c06580c7018204b42dd81f9029e212c42886c7027200243fb8b59028e09140a48a45047e289c6128c370afa17e44e1802f16de1c042e786e910362ea45688be714b2179c25c865f137e274c4e7829f12c617a440c8901136604644868305059e03b2065c14f109621443638847027200243fb8b59028e29640a48a45047e289c43f85f9138600bc5b787010b9e213c5d48ad117ce03ec06580c50b0e11fc4e7896313ba05a207dc8510d8e211c09c8009028e213c07d814b0786054c3748173076e0ec409a833f02aa13bc0c1814f109617c433682e7084a188411785c503be12040ed81ed035a15e43e3837282e7053c42585f110a21b1c423813900121fdc427814b029215f42d9857d109612dc33680a70fa6121c239883d03d9051e363884f01f6002412281390fee053c0a9802f108e2144425833d02aa0ec40a382a908360cf41e1857d0cda029c3e984ff090e03a4253831d0c4e253c11783d50f81051e00481390fee053c0a488510d8e213c423814b067a0ec42be881b109612dc33680a70e7a1f4c2f880a5090e035441e814682332ea44ee8119109d05465d4884f0d6e29ec1d385371256177209cc0090fee214a08cc48313661d2438a85bd093d03b61d38bbf0c610366016885c805f002407d88470d8e214442786e91036053c425848d0f0606240e0857d005e1aec35886b311561fdc06c83b701da03641db884f0012070401787f70d8e214435986bb0afa211c0a7884b091a03ec40d83430eaa0aa40a5842310d611c43ac815a81db26a4215818f0eb61d2c212814b0742079409c84bd01da19f408c413982aa053c425814b0be204e40ad86ae81b3213c0048189038200bc3fb86c710a21ac435986bb108e053c425848d01f61ba440d8135135220c4419874b05b6054c0a58155067e059c48d81f512d60364427868b0d4a071206cc1e501b104d61a182da805f07042be8851108e002407d86c7109e1ba40a7884b0fee052c01783b7074204d42b4871b0d9e086c0a880c1055205cc211822f0bd61f920a8c009038200bc1db83a1029e212c0a581350d8e1fdc427857d1036063c2f8815082e71e0c122885b03a2221442e88af005a26241378260826b0edc00487f70d8e214442786e9108e15f407d881b029e212c3cb813502e605442f885b9051505ce428884f0d8e1ba4423814f109605cc425848d0be219b42df415181f6053c4258847001219b415f8127084621aa09ac21d0f3d00be0a7884b0d8e070405380fb0012054c16d833f09de055448d81f50d8e07043fb884f0686053c425814b0312214442387830dd2206c0c587d10f9e00bc379884b0296213c374881b04ee05440e78567026a1a2c3be87bf032604bc146885b082a07ec152418b829e212c3638851109e211c00481c10fee0d0c07d833f02a613bc0a5857d03121e0c246881b0316079437941fb8abe022a09ac84b0be207b409a82be805f01c4410821b10b60744442802f10b907960a885f103dd062e345818b00e205c436941c180121fdc4294189908e002412287f7067a)) (q (ReplayFast.packedGroup 6 0x4a603b884b014e214401088f1065a04a442d8846827308d40a48a44825301dc01088f1065a212c0538851108e0e3c267868682171f3c3e48200819b01dc42886e90042209441188f1094a20d43cb87950a0e0b7c3b4876b029e212c25786670b2e192c233845d0f9e1f242cf84850916033411b407790a21ba4412882311e201dc41a814f1096199c2cb8847091a1e0c280859f0c960c7a03bc14f109629642e78077144208fc0a48a4480ef01940048a93029e296417d884b0b9e2b445f38021186e209c40489cf06fe01dc0de89d313c20524522407790a61fdc5b68b5912c60eb41958385184e139c40c88b7043205841f784050e920d9408583310fbe25544ac84ef00b901a654986df047a1b444048a591096212452285cf13c214b201fc5fd128a04e2011c22f0786008c01f879880af1f3c034404990920ed40158156808723245d4884f177e206453b84b300c626cc1d38bc702a20efc2ee8263105a2f4c5ea82ff0a0a29bc2e84021904a1fd44288021109a010c21c81491092053c42588230fde0194024817903be013435886b30fe623c40aa815307aa1ec442980a703a228ca026c2770cce299a024c84b10a21ac40f482df0dee05244278849108e0e3c3b4876b0cda187426784670f5d010e0328021109a1fbc3f987f5104a208c21288510086211c36586970f06195c0bc81df03d2012421c833d14ce1bdc44e864504ee213c4258853029620ec3bb876b014e1234233885b0b8a167c3be861d00d21112024c1491091010e15b82b5117d008612280210086212201fc03f0251010e21c88a08043008415b82b5117d00864138a07024e1fcc0a588f1087221440bc8425067a191442984a10762264c1f6862700ee10441e187e70fde00840268049045e1fd44128823048a0f340a780751096061c21288271046209403287f50fde21440bc81df0086052c3f987e70092189c503812700ee091401083cd0872053c02b884b02a60554478833d0c8a214c25083b1009a25ac35d86bd03ea11a40ad834b0b9a086c1ab841507bd061e2368a510f8213ac0208319108e217c33680070b8a173420a831f100a216c1be8a3d0c91015e4258057045a1ddc5338277061e0afc33b876b08cd015e42583c3045e11b43e0804114a6211c3b587690cda119c2e2404f89d62304423404d82f228da024c179146e213a021c0430b2e053c4254043848a21440108827045e1fbc3fa8825104623c421283c3140e0cf437b894f024e213c1e6814f1096199c021831d108e0acc280821f0c9a17142e6831e8087212c11782e30af6127450e402190a201940ef80650012019c413822f0fde1fd421284390786281c19e804f03d2010c1ec83d3009a015c01083d480870124297831d14d613741d2874102f200840a9804310de27fc48c404f80ca0024413822f0fde1fd42128179030e010e02189c10092263c3af884e80870aac1e9884f009e010c3af82ea830f233449e83d30a5d060e27c85230b52051a099c06d03ce100c0cd40ad93ba26cc05687a1026505f64db85f914ed05ce52c8785109505ae2328062826724341d3872512da13a4099414787e6051a0b4c40f0a69051e249813082731f7439283a709a625b42f78130826714345158131867210ec190406390322efc031412b977e21345d48b59026612b2094c0310501043e4db85f9136503ee42d838e8197193c0f1408f8706256a03ac3a9077a0e92004c1490d8e21440a7884b00122124191884680d3154c55040638f76030c34040098012052442480cb00d203ec03180690196002402d810e80c71b1c2f382ab087209141868851029e212c50386270fee1ecc158833d02aa08bc20c807710a6054c1d4810f030e01d4094884700c60fa409587e10cda0e74047838706fa0e6a06ac5cb01aa11ea087c15502a6177c45f40fb8d8e002403480cb029e212c15888bf00b6209c4238a3110ed01a60a480cb00122b44034810f001101a62f0814f13a62a9c39c8957109621242e78a59148a08fc510887f13c211fc4e788470d8e1fdc42980a70bce205c6128c370bf20c344e1885116b2175c0a9806906860cfc2158425104e2094411822f02aa0e8445f895500ea03ec3e487cb0ac204e417b823f144221fc4f0847f139e23245f387490b5e20645348bab16de27d40eb89be81f71b1c4e18b590bae053c4258853014e15f412285f9061a1c6c098821b115e272a034c8a7048a0f0c0a587f710a621241d88153029e212c2e78a59148a08fc510887f13a6278423f89cf0bc22a9c39c895711921b1c4e185d7108e19b42f3857d102e30dc2fc830d17ce214445b838709de22fc0fa806301f601a432c888b097501a6423866d10a621240538c2503be0c0401b85b300d217c43a4818f10321e543aa8b6f10b610c442e4139988a311c4e5839511dd011602282e506322252098c853102e179c428842b104e0bdc4648c2517ce1d242d7881917562dbc37484b70fa6241c3c186a109fe197207dc8470bce209c3bf86e709fe0b72034c8491396251403485cb0b66077c18040cb8196027c00488b7117d032e06586f70011032e42380cb029e052442485e101f6002452c8a45047e212c2e78a2110fe2b44098810f001104c65538987139e04c44ab89d30e7104c65b688510d8e214c424814f109622dc45f81f516b2) (q (ReplayFast.packedGroup 6 0x1cfc2bb83910652019c0f484f5112a02e204dcc4513a6014c4f0871d00aa10d43a48b591031017621d83a5067e016202ac9b702fa1cdc4278bab16b212fa026cad1009a209c010805717ce10ec05988b7013501360278057109a0f0c032800903be109445f8061009a0cac23880af1179013621d805715a22f9c41380210136212c032800900ae054c45f806102aa13bc5498ad114b20bec11f8a27068e20244e78a2d12aa1a7402e884713a6014c5ac805716de1c7403281df009a21341e1804f17ce209c1178021186e109440c805481671b3442640af86a20d4c0cb409b909a17e45d4884f184a214c03280091526296417d823f144e0d1c40489cf145a2dbc5df8c3713a6014c38e85e9093624345ac881900c626cc08c83a7178e1c4a02acc2503be21342fc830d0e92272c01a803705120b4c10f82ec80a7033c4258a590b9e1bea027c057048a2132023c9e10b36291c2ce89be808b0194004811d099a01fc040819e805f011c02a401f803e053c425401f808a209c61b80650042015c3f587f1003e10944268343115a2d64004804f0786091445e83b5028621245f3822f16de244c568805300ca019c4588015048a0f0c45e825900ca002454983b5148a08fc11e88490fee309442981df0bf22d64164870108e222b461b884713a6093c067802f128a202452c89cf024a258c553817480a711b427588f500820302022c0450cda211a022c0650012209c61b802100ae1fac3f8801f084a21341a188ad16b2013c1e18245117a0ed40a1806703f22a4c522823f047a21242e78be707661fdc612885303be17e45b782c90e0208bc5288803137e16ac40480d104b2096c05980af13a6248c02982a3037a273c022871d1032026c078874881a3209c61b80650042015c3f587f1003e10944268343115a2d640048159009e0f0c12288bd076a050c0fc88490b9e29145f387f7184a214c0a085f916de0b243808a93100621ac117846d09d601040ae853b0652211c4e98a59099e01a40b187550f5a258c40c80d101ba1d220bac4cb0e91050e42485cf148a2f9c42687f7184a214c2fc8b6f05921c04549824510060f0c11781d3079a00cc23684eb11ea211c4e98a59008219b4034853d01d2258c29085770e9226fc0a1404f82b2050402b884d009e1e5c3fb885282b305d403280091526015c426824516b20d0c212882708e222b443583c30fe21fac1178b6f004230dc47887970f2a013c0a481df10a222f44248a4517ce195c339831d09d60a9c01a83cd04b6019c0ac8ad1108e274c0ae8a590fee3094017417590a6015c3fb884c805f096c1e6823f0b9e17e41648701045e2efc17d8a211012273c4b189e1037a20643a48a77188e25140178391049e10b402280ae82b30764501878e809f214442d8846803f1fc43f5834300ae213411784250032007c00e815905060f0c12288fd009e13ac423885310a21d5427f865682b3015c42688510786015c4268283028209440ac884b000a007400f8019068608bc032842506e20dec47e84eb0416049c0448853108e0104224879710b619b43b1853b076a133c42487ad0de105663f887eb0686015c426822f084a0f2c2548209044e023442987970f2a05d4128815904f105d6428808d109a0f2c1178245108e13ac5524161909e0c3410988b30ee218a20adc1d110b612220abc8b5006e1f7c49e81d2827300240ba88e682531f7c4e4405780ae05244244057829e015a090c3c506820482085c9d3108e2a4c0de89570b3603363218a1280af211c425806500ae21443c1866d091a18bc42980a7019a212c2e78a59144208fc0a48a44819b0334358896b10b6133c29d40cd80ca002402b88270c5e30944298b590592213c5498a5905f6212c2e782f717562f9c4288021177e30dc40480cd03d2140427a8ad1137e0ee44e78a450bae161c2f181bd13a616bc24788c90e7625c423b8634819b0194425866d10a2042c06684950a42022a085c06500ae213c45b809f117d03360328057109e22dc246866d10a21e0c45a87df11c622fa03bc175121d015e0a780cd15a201dc42886e900ca002454988251046212c053812910621fac02b8aa70272055c09c8823104a01944288077019a212c05381291062042c2e78a5915a2002454981d7137e29740de859b13a5055e4ea814902e61ce44d641399046209442886e900ee212c053812910621fac02b8aa7027205240ad4139827226fc0ab415b80ca00240668ad114b201dc42580a71046209442881291062042c37487eb00ae211c4e981d7137e158a02bc6210c46186c423805702961e020abc0771096029c0eb88468273208c412807710a204a4418810b0fd6212c05386e913a604e455e86430c12182c302805682730334568806500122a4c52c82fb14ba20244e784f7068e1764094843b1096173c5f38021104e2efc61b859b02720e342418157025210ec03b884b0b9e29640668be700ca00245498021104e2efc61b8c45188e21cc4088395121a0a6447987dd074e17744168bc708b22b440a4815a82af055c0048a9308ca0e9c1df85dd0a6a08841aa81491489055e5ac815680af212c423838f01f61e0c246875b0efa115c02b84448217212c4f589e90b76211c336848d0ac215743e785cd02161b5c467845682b729141aa41579752152c61287f70b59) (ReplayFast.packedGroup 6 0x4a60bc8697117e1ff43f78490804710e419e841902f207143228853076209141178065039e01ac0e1845506660fac37b829103be21444e3807109be0e4c3e187bd071615d401188350ffa1fbc00381db03fe1da45028103025e18941be830310c9008e122806503be214434b892701521d0446f805f10b602140a9815500020304094802303a503ee4268073091a107403086a3017212743c98445010205f42ab855d0296029c3c081ed0d1e03ea0ebc14f1095075642888310ed61a5a003c14b106a20cc20683e508ce001c06085c2839f070c19e841902f210e40e2864510a6115419983eb00ca0a4442889c703d2028404f865d015205f4039876b0ed220cc1e1822f048a0b6c0a98075098e086c12b8071043e073c19e841902f210e40e2864510a6019404f8073045e09141e1885103d20b6c0a980a1098e095c10f84a6839f07340038665018203a436e837d0c4d07364f187bd0c4d071615a82b7117d05f60a48848803f21341228175083208bc1e1800903be05e419e817d115a0f4c00f8638838721443bf831d0f06213412283c3045e106419e815502a60f541a741c183be0e940a988bf04b613bc3b041bd94ce054c27741918036005c429820f0981063e1d9830a83171d744254189909e1cac2bf41878702037c46f418583d213d445a417d909a189c5038175083208bc1a44175909a0f0c1fa4163817615440584097802a006c00e809682c3077c1ae835f041e1f7c4eb81c882bb0aec457415983e202ca0a1c245115d04e623286808243213c40a851281e305e40788854823b1d542c4410d829e212c2e78149109103c60bd80030945037637a8854819f000c06740d18be6000c30c40cf88b61862060c3150ef102ce2778955025102be42584570b8a198404dc9210be102364ae88de80e7053c4258073108e2134428866d1466023427f8149109222fc05387a4811b01cc426814f10961bdc4278815011a212c42686f7109e271c20c88470cda1234428878301d228cc19e80a3014a1acc4c5865d106605240a588bf109203840ad8207078e02fc41c8184811b023405381491091023642588470cda214451981d1000222fa040c1e90a022272039c43902f20cf40a9815507ad01ae13b866b085d017e0f4850114cd015e36284be80ab2efc23282f70bc61c5a027c0fb108d011642a88151172245201ac8550be6000c3748835094500ce039805f03390086428814f109600841a181d50066077408681d500420d0c0328009078601b40cf808100e6114a019c84909f6211400481df078608bc272819d00be0eaa017c7550dfe128a010c065106a000c2f9864100da00240ef81d500f5007e033802f0335000e010800311e2214400f8033109e129442980570fee2132019c15510a2000c41a80650012077c027801f00ae213401088f100da00d42a28765061a01143ef807b00aa0194004806d03be007c4788851000620d401a876502aa013c0108545008a1f7c03d830d108e00cc0ec8057109a08bc36d816102ae13cc4248139005625540e48129105602ec035869d079a00c4169827c80ab214c03b821912aa0152022c32f041a24444294035908e023401a80030066199c42886fd0dfe168447882b30a020194374854900da209c0ec883503be007c02b884d045e1094186862f0a2222cc429852f03a6011404d88510006140437e86ff0b421524333815500ca076400f8057109a109418380d30f1a22b448d833f1451026e4248a5f1475011618688510a02168403686710a560ee41808044811b2144001850100661bf437f85a10dd2199c032806d104e07640ef804f003e015c426822f084a0c743a883c304ea0104046809b061a18bc1dc830110a60116424885d060d00d603280030066199c42886fd0dfe168447882b303b2013c02b884d0512009c26c8a19109100ce428800300ae013c42588470a0221341e5806500da055441a801f045e00844788425024201144aa8035015e109402b884d10960554032806d008a08bc090800303b2013c42886e9006502be2a2876509ba1c44112403392aa21341e5806d116e0c3401981290599026e4288501106a0194478851b0a3e207c0e5408d8a7a160429f405d96b217e4164870080ab22bc303404d8fbe23b40e4404580ca077c456804502ee246a001c14f000500e649b828f038500d618e87cd10e200e401a89550f11000e026800302922912026c1491091000e032800915262b444e98053104e008402b8be715a2013400f88510006214c36d884f00ca00245498a5905f608fc51383471012273c5168bab16de30dc5ac848e809b1fdc426400380ae213421d86cd10a2013c02b884d07860194004804d02ee01740b68aa715262b4452c82fb047e289c1a38809139e28b45f3882716de008461b8c25013630940328009009a05b4553805715262b4452c82fb047e289c1a38809139e28b442585cf17ce2dbc4268021186e209c4e9805313c21c743558003002e006c46589cb08f20152001c16d154e2b440018177116e22fa001c8470cda3094429885110621f8c3f6843b00ae21341e180650012077c0278be7104e08bc5b78021177e30dc412884f175217a424d890d015e126c6128853152602345ac854b188e20443e288f300060fe2057cb8304fe13ac10f8573063227641d383bb188e)))) (q (q (ReplayFast.packedGroup 6 0x23212fc129122d0166094805910a909760948646811304a404440818252020212cc12911f2215212bc1291345093e094863a848f04a4205423b825208ec42a416984c605a422c8ba912ed00e64268039125e179211fc285140908e63b383e0846f120c1014235909a2dbc0bc422785c209fa112c2ef00f905a62308168800f221c3988565000d088615783e082f32d6424c413794e2126a094c179087204a409b82b7117d057e2cd815e843f2a0c33787d7000d087638287a1109d057e549838902be206431f810e819b16c413f4031954e2a4c35f803080a7014c424403193a6211c23c80cd0ac5007e00b8031003d085e1d684b48417277c4804209977e11943dc42078936252448042058e061c4430c41e5977e2db42f4816b093607920f3c3a70a6e079a0b4cbc702d1032653b80c883cf309c4298c37070a079a101cbab109e0bdc48042019526071c26d869883ff1f6c08686aa83f71fdc42941f993320b1c032401f909a091400f41ed829221220f2c90d03c9079e39281e683cb1c940f241e78b4a001a0f2c5a7000d02b64ee80ad0ca1062604f8011145101ce0398844800f001c0c484d283bb0a5442841578012055a0edc8df1089042e1e0810a83af165c18341618012058208ec003023a2152026c0090099056e4b5815a83ab1a1c428415f82be040203bc00900ed03260648464839f0024446410f821e0f720e6c73b00c90716004899c838709244994131868e28b2029ca4500a5040652c884b0b360402003c0070261002600480648383002403240078d82001c515402380462152010c02110a903460688854805f00bc42a40cf819e2152043c08710a9000e0018854815b001c0564189800e13a20c1c27b10a9060627d885482fb11ac42a4147892a215209bc007068904be3da8854825b164442a4129800e125a090c81f10a904164be8854814f029c42a410391a6215207fc8c110a903f63e9885481f7116c42a40ef8dfa2152072c79510a9038e37f885481af1fe442a40b78fd22152057c5f510a902a62fb885481371ba442a408d8f2e2152044c83310a90206418885480e7077c030809f0161001e37b8007109d01ae423866b0115008e5228a591096212418b84fb137d007e1e68278800f007c21c800702f2008c42983f102a605541f340639096211c246866d1466115c2c1896a80770c2428c402390a221340a7884b0292212403981f5014e25aa00fc00704a210e400f88a11091007e0bc803b0872001c12881550786054c1ea83eb108e01940e1833d00ea1ecc0a58149029e00244e98069148a0a44040884b03be08bc37b8c250046043461b8a070c4e253c093809b043e02a435d801f063203040358be717522d6403282c90bae2efc2fc8b6f12c6277424d890d131a211c425885104ba022433685c50b96171c096806315a2248c41a85010b220232031cba916b22dbc4b189dd14b2274c4238a93177e014c40c806313660e9c5e3896d0cde20b40c1880b073e148c35a81470ece312414d888909922a8a035c2cb098e13bc514806100d6127422f844501fa02e2054c22f029e212c0038251108e0f0c21c815502a61ecc19e894f0136087c50381270cda115a04dc065079a095c43784c6807710e419e8023102a001c1288851138e1bdc01d80650e5e053c425815502a60f5404d82cb0436145c08180ef0e9a02da04dc4ef117e02bc0c082e1108e28c433689b10efe04141ed403b829e212c428802301520b2c01d809b108e1dfc1e1800704a208bc37b814908720cf41d881550296054c3d988bf07aa035c170827f136219b412c883f0382211206bc84b10a2211c3bf89c701ae07a404f8845024208e4336852481af060403240b7908e1dfc23740af91a222fa04dc08108720cf401183b1000e21440a7884b12d6165435e86b312d61aec3aa85830aea026c2e040a98872001c128802310a220543d98257029e212c1e1814b045e1bdc4e38847043e28c4253866d0e9a17140c485f0810f211c053885b094d00ee0fa86f70102008c40a815502a60d2c10d803b0872001c12887b303ea0f0c0a981550696095c11786f7138e1fec0438a07024e0cf403287f3100205e421c800704a205540a983d507d61ecc0fa834b04be09741d9814f109601d442889c70e9a1db43a38847098613441198543040a03fa043c08701c623d201dc071015202bc21c800702aa0f0c0a981f50696086c0a7884b067a020401183b1102a214409b807103da00ec3a6876b0ed21d1c42384c309a2156406b8675039900ee04081f50872001c12883c302a605541a5821b0046205403887b304be09740a7884b017a027437b833d076221444e38087025e00ec072806f01c61c843948723101e02dc4188833039a211c2af84c2815f12c438c40a98f8a189a040c3f102f210e421382b7056a22fa011c43910a60fc40bc815502a60f9a003c84703ae070c03281df10a205e419e89c7087210640e2864510a611540e7806b01f6052442483c30832271c0ea833d0a5222b4313812708720cf420c8179038a191442983b1048a01940e7806b0386115419983eb0522077c42889c70046086c344867f02521d043b488af02fa214c032821b050e08bc0a588510f4e0e4c3e187bd000e074c4c480a903f2120404080ae82fb194c2ba885b01521ff43f78491117d) (q (ReplayFast.packedGroup 6 0x23240038065108e214427a802909aa1dfc298852109b9001e5df80cf09662dbc40e80c702d62f1c42783a7077e30dc07a86b9000d033e428884700521e0c13340c790a2008456880091526274c36f823d0da2288c4e78b59119217e452c800b17ce2dbc40e8819043a0a741d383bf0a6a153410f406b886601aa05ec06514b22a9c0048a9313a61b443d5885100422b440868853184e2d6409780d11752031c3b689bf021602f452c80091526274c368885100422b4436f823d1446273c0058be7186e0e143fb81e4817b031c097884b10a2211c01481830056033c0328851109600ac423877f03061354429812f14b22a9c0048a9313a61b443d5802115a21b7c11e8a23139e002c0688ba916b20434063876d137e042c4ef820717ce00a400180bd027e1c9c0f3872b0fee007410e8b6d03fa057a05ec0bd10a200a413d870b064a1fdc42640cf819e07443878120818f211c014869701d6214c0f683ad04a2214419580c700c503ae42687f710a503460328853025e2144423802903be01b41868219080a01dc068800109de03ac03281df001201b403b8405061a2144001876d040a02e401b88b502f6012c4aa82f305a103ae34b83ad0b1a0944358826b0166013442680eb079903460328853025e077c004806d00ee10141868851108e00a400180d10eda1c44102827b019e05ec05780a9068607c403d81d512aa2134168859305e613bc0ab40d180ca212c429812f02722efc0048b5914b22a4c4e986d110a2008456886df047a288c4e7800b108e2f9c014869704a2101c02988c9095603443c1884d16de17e440c80c903cd0346032885100422b445f388470052002409684dd137e13fc01880d114d211d4065413990a2211c014800309aa060c3bf802b02721c9c0a28847005204f409f86970e2209ea0a2c0fb10b6081426e4139908e00a4384870704f61e1c067412f80ca18bc42940ad97ce0a744868a77186e21440108ad1136602b410e8c45188e0e9c1c987c50442001a07cc031136d03de61b83a713960a62075c0650012077c0bb80ea81eb30dc3fb8c25052101661e18059067e22f2075c06100f50366032831303c10346014800301f603e2052c06503be00241ad8359032d028e12f802904fa02f4067409d8052000c12f8045011a097203cc0fb050901ae032884f03be063a014c029009305244244029829e212c42880ef01c61eb404d81f910a6029c014826e801721440108ad100122a4c005825316b2175a023c20102d100d64df83b90ac500be202864104e6214a015c0a5108e121c14d402980ca026c014809f004622fa014c065108e19b4014809b109e07c418680230fbe22fc032802103be026c5338487109e01b434e88e313ee1d4406c8162805313fc4234023916e213a010c02900ca00ac429826104ae008c001828501c6053c42580ef0b4200240ef866700420474017826f0812075c2b785831092044c31680eb057e19a421e804880470024130802b10a6053c4258257000600d4142884f01c603bc2d08029005e008c137402980ca053c42585a30a120084359899f005a077c035851d03b200a4036830d016100a6010884704ae142404e80a31316213a011c0650006029c2b7864101ed00860108501108d008603280f51756053c52c81c115260bec068806d061a2dbc426805d04c200ac61288531096095c42389d30a4e2024001828100420a145df827501c603bc10a82f70bc6072c08681d910062f9c2888047121a29d4193823508ca0e9c1e1821f0a6a20740978065109a08bc06881c100da0c340a78423004600a403c412f954e07fc458801f038d03d6015803510a503460158853006a213a065c13901860822015c06501ea0344065809b04ae00ac09788470a0207740e18144825f0194068802b108e095c065809b01ea185428081dd00e503d64268245065603441d7884d078622f2068c065029e212c42481bb04ae032c04d80d1081207640c081df06560a8442381db00d61e0c1d6812f06d2007407a41db8fee213207ac0f503b50a8e46e8064854300d4065429f80ca10cc0f0c40103c106ee280884681f30a140f340cb8c5e0192025c07b009500f607280ca803301940dd801901f200f41e88a10842b019404d8951053d007600e801910a60854260429f84ea026c45940f381e617a410e429d94ee08da102c129040907e609481f8804704a401140218252008201ac1290069034609480d080ab04a402a402f825200ba08ec1290239011e094804710a901160948044819f04a406740878252021a001c129000500fe094803e808704a4021412b825204ac42741518252054202bc12900ad04660948118853704a43db8854853304a438a42978252152a14ac1290b910a4609483ba851f04a439b428d82521d22145c1290c690a1609484a2830704a40c1428382521be442a4181825206020bec12902f904be094812e825b04a409642818252228a090c129024109f6094892c820b04a408240a78252029a081c129020509ee094868c84f304a436d42678252099c42a42758252266207fc12901fd03f609480fc84e704a450b426f8252131207dc12901f503be09480ee81cb04a407240dd82520372071c12901c5035e09480d6816f04a405b40af825202ba130c129089902a609480a8813704a404d408d8252) (ReplayFast.packedGroup 6 0x2a4c4e986d100422b4436f823d1446273c005866d17ce0114015848716b22efc14b873f089614f43a9847a808301944288007001a054c2778a5913a6052452289e1109621240538009152600845688053109e097c5d4808108762a9c36886df047a288c4e7800b108e19b45f380290006052c45f81f50082019400381df02922124428884b02960034427825f108e00a406b87f7006a1a2c038819302e21d5c3538685005a217407d404184ba011461b834301ca13fc01584870fee0ec45ac8bbf184a0a5c623844b0f3a035201ac851000e1fdc6128c3701ae212c0a48849014e274c0048a9300422b440298aa702e60034427825f0bf202040448a590da21b7c11e8a23139e002c423866d17ce00a401a84810b96036c2e286010c1e2af44af847908f613dc34480710d0606fc36187d516de1f644db856d02320be439f877f088900d6427825f000e211c425866d10a200845688029105211e401a848d0f061e045054035909e29640048a9313a61b44428802115a21b7c11e8a23139e002c5d485e9040e001c21d8be716de043c3b38150801b0524032885100422b440048a9313a61b7c11e86d11446273c5ac82f714b2002c0068bab00a6082c4ef88c90c5e30942fc8847109619b45f38c3702a622dc277804116de00d4032884710961234428802115a2002454989d30dbe08f43688a23139e014c46480070102022452c800b0cda2f9c4418417137e1cfc0188056806b01541458c45188e20440e68a690f8a113c01a404190a2008456880091526274c36f823d0da2288c4e7805311922a9c0b98a5900162064056400d829201945ac830d001201b442885f914b22a4c4e986d100422b4436f823d1446273c0058847109619b45f381df1092014c05388c9008226fc0188a6914ee00341d68c25008e28cc4b58c37116e054c27788b5006e0c04059814b1396056c141828e808f01945f385f910a2008456880091526274c36f823d0da2288c4e78b5900a6232452c800b008226fc0188a69053a00341d68c25121a29dc186806d048a077c3b38461043a0e9c10f83c30a6a054c45b822f09de22d405889550392096c1138188801b01944288021001201044258849014e097c186806d000e091421d88470052077c00188db026a0c2c12e817b00b21fdc1e182db067e003404f8441037a00dc042804b07fa0ae416082bd031209ac05a83cd110200cc04a804704be214442380290eb6216c344868300e208c44bd4047808e1bac1368862808f019400480070876077c185830d10a2091446d806d108e212c336802100b20b6c19f800d013e11040de8037010a012c1fe82b905820624135878d110202644d8404180ca21440108ad100122a4c4e986df047a1b4451189cf16b2014c464884b1092029c12f8007048a17e421d8a590016211c3368be70052000c27a804d00ca211c0be884b1092029c5ac830d001201b442882450042077c00183b7075a0ea41d9804110a2001c1d68c25108e13d40108ad100122a4c4e986df047a1b4451189cf00a6232442485f901022964005884b0cda2f9c0158487120a13c45df84ab16de1d4c48688190a4a032422583a701e901060e8804501fa00040bd8113112e06f40cb809301060b044578451184a211c428802115a2002454989d30dbe08f43688a23139e014c4648a59148a27842fc800b109619b45f38b6f10320a7453b890d008e1dfc41f8041018222ea023cb6f184a214412285f900422b445f38009021a2efc06583c301820e9c28a8047043d013609a825d02f601345b78819053a29dc05187530a4a210444480af000e10ec36640af984a016404f88e30d3a26c461b82e1051d028e42580a7009a00a4003843b026a21443b6884702fa13d430b84f10cba032c0e8831d0d121a0c1188be7074e0efc4288007048a10ec02c82db02ea0ab41b780f4809b211c0be885100520932003ca5900122a4c4e986d110a2008456886df047a288c4e7800b108e212c3368be7017a04b44268b6f0bf2091400380091526274c428802115a2052402940078e3a001c5d48bab04f2028c09c8c3716b20d0c27f848709561fdc1e18819184a22f453b828d076e0ed40688c45188e21244df879d0f8a166442c8942800f01940148003017a0a1405480f114b2002454989d30da221440108ad10dbe08f451189cf0016212c5f381df000e26fc057802b0146047407d884f08120414000830d00f6042c0ab80a1013e27942778235103a01340bf8203043a309401883a7077e08e410f40af80ca001c0148003017a0a1405480af01e2214442381df0012031c0f484ff10b6028c08e8001109e1024082830d01d5031e5df8007137e00a400180bd050a02a40578a5900122a4c4e986d110a2008456886df047a288c4e7800b019e2dbc38e85e9026e0344063884e825b01940148003017a0a1405480af01e2214442381df00121e0c4b582670d2e23940f484ff10b61d04051811d0002213c204810501d5042e162806481d701ec162815681a301945df82450bf202f4428802115a2002454989d30dbe08f43688a23139e29645f3827916b20d0c3fb83c3103205ac45e8c25074e0efc1da821f006205a2003c5f90052000c05e8285015202bc52c80091526274c368885100422b4436f823d1446273c005884b17ce211c27a85e916b2))) (q (ReplayFast.packedGroup 6 0xce2c581bc805f06540de402b80ca00140ef800902da143c03681eb03e606940d881af033623a417882bb084100a6032800500060084006809b109e01b407180ef02da077c359896b01f607dc0178023039e13bc0d28a66804b0014032809b109e016c45b815503910036006802507862132012c00d078e0f1403181ec803f00140328853184e06440e2838512b2046200bc06500da0a8c00b400d801a1acc358801f006a214a00fc251075a0cac45e400d801a214c3fb884c802b001421b81f306350036032800504a20084004816d03be00ac036800d143e06dc03d803302de067c204807f000a0194004816d03be01b40cf81130266016c287830d109a00540f581f31102007c01281c904520834371401f80ca0c341328269076e086c51f84de802b0014032816d03be299c277827b0686090a006c00500ca00ac0ef800902da143c4268251008e0f3400a8065000a09440158047108e077c426805b0db20f34004816d0a1e0c34036842304be007c002806503be21341e6800902da143c12881b5001a0ea41d980c1045e09fa00fc19b0266225c16082b9050e22bc13581d3044609045068a510eea28142da805f0e1a137200ac06b002a06d400683a9018208bc13f401580ca00140ef884d00b61b64128800900da010c186816d0336225c204804b004e007c0148015028602ec26f820d09de0d0c364404b80ca0014004816d03be01b40cf806b0a1e0c3442681d3059a088c28a82130a82142c16b8a5105aa0094502805112a9011e426800500ca00240b681df012e1024001827b050a0d0c07286c901f6090c0ac4043800a01940b681df0012071405283cd052500e60328005109e097c010800902da077c1d68039033210041fd835d050e02ac224823f14cd00e603283ad00ce01bc4278225079a2604270402b80ca213c12f8251005601840218c250006093c07280388057213c12f802b0282000c127402b84a200ac61280030071010e0aa8041875a258201cc005004221345f389d3109e097c2118ba90bf22dbc02e8b5904a200245498ad1050a093c61b8343117a22b409283b510962124034805312c605e440c881d040e046410e890d10220e9c479821f105a03ec5e380d3010e2efa01ac00300f100c640c896313ba081c486816b074e0a344d98773052900ae032800502da077c004834d014a22f200bc065000a05b40ef8009042e25ba00ac065004e005c00a83b709c500a60328251043622ba006c00500ca0c3446d88e08017045c08d8246800b053c0024007804e01ca002c851108e212c336800d109a28cc0a488490056214c053804109fe216c002800102f61f7c04e8185109d0016020884b10a2211c0a488490056214c053803903d2216c51a8065001a21340a5884710a2001c21d814910921e044e98009152600845688053186e212c3368783091a2db452c86d10dbe08f451189cf00162f9c014803100ca0024030800d109a052c4238851029221243c0884b0cda28cc3c1848d0052077c18688e30d3a13fc27a849d017200dc22281e3000a012c202803510a500c64278ba9083a17a410389bf006226dc1ee80f302a2079c12f89d90dc22d64131404180ca00ac6128853007200345b6885100422b440048a9313a61b7c11e86d11446273c003884d108e052c0a480530e3a21243c08c370f06212c246808101122964005866d17ce00a4074853d0f46197437085210e7e26fc07c828c8057019401c800d109a052c423884b091a19b44288007087600ac0a488490b3e1e0c04080890052000c1d6862f0e861cb40b380e1132a10fc3a7885b0c0615ac073813b016e1c7a01cc851000e10ec006884d108e00ac0a48849109619b4519896b00c6029c2ea885280570524424806510a2054c1f18061049213bc12587df11860944006884d108e052c425866d14661e0c246802903be1e0401584ff09ea02e401c830d01661a741e78037093a09542228367006a078a01cc065001a2db4428802115a2002454989d30dbe08f43688a23139e001c12481530292014c38e8a590016211c01584f5137e00c429989b7046e13bc1f1806103be02e427f884d02961e04128884b0cda28cc3c1848d17ce00a44278ba901e6079c053827304be02740e8877d13b2062c0f1860f088900d6053827313e100ae032800d109a052c423878110a2274c0048a9300422b4400382490876092c3ef81530292014c52284ef07c6094461b8783109612345b680810112296436886df047a288c4e7800b0cda2f9c01480e90a7a1e8c32e88e30dc214844df8b5900850036003843b001a1b34429400d800e10ec00686cd18490036428884b0082000401c80fb00562efc423814910922d6424380a90f5a029c42d8a5913a629144f08009152600845688053001a2ea44278007010210ec55386d10dbe08f451189cf001619b45f38c37006a0a5c062844a80730194020800114b2274c0a48a4513c20024549885100422b440298849001a213c12f8ba9000e09142fc843b154e1b4436f823d1446273c0058847109619b45f38029021a000c12e8c37068604d43fb83c30456052c03a83b3184a011c0be8a33046626fc5b7812700621c742f489b7021e21a4103811902a2107c0e6803906a9011e6128003186e212c0538851108e216c0038081011210ec52c8aa70012) (q (ReplayFast.packedGroup 6 0x1940048001000e00840a988bf02da0184277869f05b2000c42681df029e05244258849029607d4423877f037a09dc12289b1094e20f441f80a709aa021c27f875b017200f42224009800a019401081df02da00040de8019034a01940028b59004200244e981df029e2a4c568814900a6000c5b78a5905f6149c40489cf109a17e438e881914ee05ac098829d17ce0e9c1df8bbf02da00044278ba9103a22fc5e380610bf6309410f882d17a62f5440687450aee03d2000c003109a17e45b7802115a200245498007029e296417d89d30a4e20244e7814900a61c745ac881914ee04c414e82450102022421d8011001e309445b884f175220741e1833f00b2087403a83b306da003445b800b00de00040a48849108e053c42580a7010e04844cd400d977e00545e38be7074e087c4168165036603d2005c00500ca003c00980110292000c4268007048a10ec0b681df00120f0c19f822b00b201d41d983770846003449c81cf033e0244005400f80ca0014009800f00062134003824504b205b40ef8009075a058400b8217089200e4144896e80330194002805b116e22fa006c0050006213400a814c8007001403280210012077c0b6800d037a000c45f8061034a17ea006c00500ca006400181c503be001c0a7884b0012211c2468783087605b4008800f0292212400683ad041e01043a18449015609c42fd81b70ab6018c33c400d80061fdc03280050042002400389d303be053c5498ad108760064001814900a6296417d85271012273c5b6871d186e05b453381f304ee212c424814b068e176419a800d109e211c246878304b22f9c5ac83ad00ea206406c87430076007c0f785fb04be01bc4ec80e10be21d2c0c6401980ca092400c815309dd006603280050042077c003843b02da09240de81f303d60964006884f04a20024423841d00060eb406c814f109612343c188bf074601842fd80b9004a06e406f8018801b001403280030042077c0a7884b0012211c246878302da01b403b8111062217ec424800d04a208641f18249061a027c0de81f3004a068c01781b9004e163c0948146801b0014032800300b60cbc45f4003986e00340a48002801b0014032805b116e22fa001c0210012001c4e9814f14b22a4c56880531092003417d85271012273c1a3800316b2175c5f38c2510a610ec09586bb00c500360018007029e212c3ad87a280070014032802115a200245498007029e296417d89d30a4e20244e783470292014c2ec8849184a214c4258847091a1e0c0408089014e19b461b800d000a01940038847029e212c3368a3310a6052442480a70006052c246878304b2097c00d84ff10b6011413980010efa184445f818b00b6276200dc00500ca214c12f8007108e077c0a781491092052c425866d1466029c001848d0f06022412c838f0bb6187c30982bf03160114442868b133e0d8405f839710fa0c02006c84f1756016c00688d5094e1cfc5f385e900a90036423885b000222fa003c14f003a0084011884f17522f9c423800d16b2026c34b876d137e0b2456880091526274c36f823d0da220244e785d7000e0c743bf8783046a21342fc8245003500760a488488037081c5b7884d177e2b440048a9313a61b7c11e86d11012273c4238c370fee05d44298c25121a00fc06180c50ba604040b58031003603da003c00500ca212c0108847005612340b681df0046213c04d802914ce07cc13b800d0cae13fc07f86970eda1d04211800704e6008c13c884e800f00140328853003a07141d68153065600b445e808f07c6001c0e9402f800a01940f9827703be0eb4195802d117a0f8c0308037004900b60028065075a0a7c19581df078e1e2c22b8231024e047c0c3837480570014032816d0046213c04d8847001a195c27f80ff00121a5c3a0884d005600b442981c500fa0664204827a805b008c13c884e805709cc0fd4029801a07a432b402580ca00140b681df001207142fd8503065606840d180ed06f1008e0328005001a00240b681df0006211c01481e90142027c08180230cae0c743c1884d005a0094002802d034e23aa012c19d12a600bc0328005004a214c0068847005207a4011802d0056195c3c1884d063a000c142860d0c2202a404f800902da077c4a9834301ca1eb409188ad08e21a441178047019900be1a18849024622b4084895505d100b621180048057053c425402380ca00a404d809f004622fa014c00500ca00840128853108e0024036800d02da077c533814f04ee0694425819b081200a4071811d09fe121c0158065000a00840ef8009004a214c0b6806d14ce06940cd84090052038c08e81f1035e08ec0d881ad11d500ae426830d0116058c01681150b320122014c065000a0084004816d03be00944298a67034a053c42581b1035a000c4a98285068602340728613009e21ac426402580ca0014004806d02da077c2fd81a5000a019401081df00da01dc006816d14ce028404f84ef066e084423e884d061a08b442b400d80ca0014014884d0042003404d806b109e0c340ef816d00da037413a802b005e0014032800d04ea037404d884f061a01ac014884d005608541288025035606a426d815d11d100960028065013600840b681df0012213c186819d0066019404d884f109a085418682f50576050c0e981070049) (ReplayFast.packedGroup 0 0x2144001884d00021fdc4294001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000001000008000000000000000000880048020000820080040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000001000008000000000000000000880048020000820080040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000001000008000000000000000000880048020000820080040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 43, 53, 59, 77, 87, 90, 103, 107, 183, 204, 230, 234] 0x44000001000008000000000000000000880048020000820080040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
