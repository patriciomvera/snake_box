import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63b47586b)) (.fork (leaf 0x19a2744888d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd65a5348)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x108e0a264)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e2744d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xee5d53a8)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11b806)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1398c2)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1a224446889) (leaf 0x144858))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe2dbe24e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de39c578a7)) (.fork (leaf 0x15e2b45588b) (leaf 0x2b3))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11361f26a)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x19222424809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfcdf23e2)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc758730c)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x13065927a)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2bc538a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10de14266)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x6704e)) (.fork (leaf 0x1422744a88d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12d82a)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xc05792f0)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x128649276)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x13e2644b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe75c738c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239c728e3)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x10616f) (leaf 0x118e2a26c)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x19226444809) (leaf 0x136e6627e)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2444788b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12581a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xd219c32863)) (.fork (leaf 0x10f1a5) (leaf 0x152874))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10ae0e41a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x85)) (.fork (leaf 0x17627c4d88b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf25dd256)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xbc5712e0)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x124e42274)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x128820)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3946a8c5)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x115623444)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xffdf825e)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xcb58f240)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x133e604be)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de3ac738af)) (.fork (leaf 0x11018f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdfdb836e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d22a453889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x110619430)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12e8ac)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xc3d802fe)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x108177) (leaf 0x12c651278)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xeadce252)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xb355f2bc)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x138840)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e821) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x105603262)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xba1342280d) (leaf 0xd2d9e33a)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x140850)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19a2744680d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd85a9248)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x109e0c416)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x10ea1b)) (.fork (leaf 0x1762744d88b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf05d9256)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb956b236)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x122e3e272)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x340580a012223846010) (leaf 0x148689510))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe3dc024e)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762b45588b) (leaf 0x2bb))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x114621440)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c868))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfedf625e)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x120890)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x132e5e27c)) (leaf 0x1d239c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdedb624c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x134838)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2744a81d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf85e925a)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x11e88c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x12a64d276)) (leaf 0x1d6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1298a2)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb155b2b4)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x11ae2e26e)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xea1941a825)) (.fork (leaf 0x1422744c821) (leaf 0x14e86c))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xda1742884d) (leaf 0xd159b244)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x19623445883) (leaf 0x137e6827e)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdbdb035e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x153876))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10ce12266)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x5602c)) (.fork (leaf 0x13a26c4a88d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf45e1258)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x11d80a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x126645274)) (leaf 0x1141df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe65c5388)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1a233c668cb)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x11762726c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1308b0)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xcd593242)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x13224444809) (leaf 0x134e624c2)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 33 6 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de39c6786f)) (.fork (leaf 0x16224447889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe0dba372)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722c454889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11161b434)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4d897) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfbdf025c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x11f88e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13d84a)) (leaf 0x1da3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1422644a889) (leaf 0x1478de))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xecdd2254)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb5563234)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11ee36270)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xba15426845)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x106e06262)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x19a1742680d) (leaf 0xd4da2246)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x13a66d4d8)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63bc758cb)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x124898)) (leaf 0x3703e0600b91682a04c038))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbe16c2784b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10960b414)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x148860))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12b826)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x121e3c272)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a228448889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe35bf24e)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x113e2043e)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e27c4781f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12f8ae)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xc8589310)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 14 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da394668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdd5b3364)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10e615266)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x79072)) (.fork (leaf 0x1422744681d) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf75e725a)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xc157b2f4)) (leaf 0x360300588ae1582a048030)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x12964b276)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe7dc838e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63cc758e3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1378be)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xda19416825)) (.fork (leaf 0x1822844e899) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1035ff260)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xa21342280d) (leaf 0x122894)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13766727e)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 4 7 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdb5af24a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2a4538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1338b6)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x87)) (.fork (leaf 0x1422744d895) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12c8a8)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbd5732e4)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x125643484)) (leaf 0x3bc3f8700df1b43384f05e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe5dc4250)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de39c678c7)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1368bc)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1005f93f0)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x121812)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1346614c0)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 33 4 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de3ac678af)) (.fork (leaf 0x12223c46889) (leaf 0x145683286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe05b9370)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722a452889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x110e1a432)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x12620c09803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfb5ef25c)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xc4d82302)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x12d653278)) (leaf 0x1ea3b4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722644b889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12a824)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb4561234)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x11de34270)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xea1cc1a833)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x105e04406)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xda1742680d) (leaf 0x123896)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x139e6c280)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x10e18d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd95ab248)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ca2b452825) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x10a60d418)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762744d81b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf15db256)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba56d236)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13a844)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63cc69873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe45c124e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1d62b45588b) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x114e22442)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xff5f725e)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0xca58d240)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x13365f4bc)) (leaf 0x1de39c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e23bc738af)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x143856))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdf5b736c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622a453889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf95eb25a)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xc357f23c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x105177) (leaf 0x13c8c8)) (leaf 0x1e63ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xe9dcc252)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb255d2b8)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x11be3026e)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844e891) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x131832)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd1d9c336)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x13866927e)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 16 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdc5b1360)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x10d613266)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x5b036)) (.fork (leaf 0x13a26c4681d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf55e3258)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xbf57723a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13b846)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe6dc638a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1b235c6a8d3)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x117e2826c)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844f89d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1025fd260)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x19a13425845) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13f8ce)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 15 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x114a27)) (.fork (leaf 0x14224446889) (leaf 0x146685286))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x12789e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da394568a5)) (.fork (leaf 0x1d22e454889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x111e1c436)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1322240c809)) (.fork (leaf 0x1be2844f88f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfc5f13e0)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xc6d8623e)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x12f65727a)) (leaf 0x1d239452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22844c889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xeddd4254)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11fe38270)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x150870))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x10760740c)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd5da4246)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x13ae6e4da)) (leaf 0x1da3ac7186b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19a2b44888d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x124818)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x10960b264)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17627c4e89b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xeedd63aa)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb7d68236)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12163b272)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023c4748d1)) (.fork (leaf 0x16228448889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe2dbe37a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x113e2026a)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xba1340e80d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12f82e)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc7d8830e)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x130e5a27a)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x15e27c4780f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x10de14426)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x6a054)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12d8aa)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xc0d7a2f2)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x128e4a276)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1141f5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe7dc8250)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x10716f) (leaf 0x13783e)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844f899) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x102dfe3fa)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0x122814)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x136e664ca)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19e2444788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12589a)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xea1cc32863)) (.fork (leaf 0x1131a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x133836)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x149862))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12c828)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xbcd722e2)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x125643274)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1288a0)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be35c678c7)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x13683c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xea1541a815)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xffdf83ee)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xcbd9031e)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x13466127c)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x11318f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b924c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622a452889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x11620c05803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfadee25c)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xc4581300)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x12ce52278)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422644b889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xeb5cf252)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11a804)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x1388c0)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844e821) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x105e04262)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x19a17426845) (leaf 0x123816)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x1408d0)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13d673282))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd8daa248)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xba16c2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10a60d264)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf0dda256)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb9d6c236)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x12363f272)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1a62cc49883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe3dc037e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2bd))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x114e2226a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfedf63ea)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xc9d8c240)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13365f27c)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1de33c5788f)) (.fork (leaf 0x15229c52889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1348b8)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xf8dea25a)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xc2d7e23c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13c848)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xe95cb252)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11b62f26e)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xde19c17827)) (.fork (leaf 0x1822844e891) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x103e003fe)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xba1442680d) (leaf 0xd1d9c244)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x137e684ce)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 16 3 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdc5b124a)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023e440879)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x10ce12422)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x5702e)) (.fork (leaf 0x1ba2744d88d) (leaf 0x159eac556))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf4de2258)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11d88a)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x126e46274)) (leaf 0x2023846f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe6dc6250)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63ac6d8cb)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11762744c)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227c4e891) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x101dfc260)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x15224444809) (leaf 0x13f84e)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1a224447889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12781e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1d22c454889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x111e1c268)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x12222408809)) (.fork (leaf 0x17e2844f88f) (leaf 0x160eba572))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfbdf03de)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xc658523e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x13d8ca)) (leaf 0x1da3a472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722844c889) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xed5d3254)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11f637270)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xda19426845)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x107607262)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd55a3246)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x13ae6e280)) (leaf 0x1f63b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15a2744680d) (leaf 0x141852))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd7da8248)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x109e0c264)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1762744d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12b8a6)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb8d6a236)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x12263d272)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1a22c448889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe35bf37c)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1d62b4558a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11462126a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xda1341680d)) (.fork (leaf 0x1be27c4781f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x120810)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e8cc)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 14 5 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12681c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2844e81d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf7de825a)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x11e80c)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x129e4c276)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x129822)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x10a16f) (leaf 0x11a62d26e)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844e899) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x19a14426845) (leaf 0xd0d9a244)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x13623445883) (leaf 0x1376674cc)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x142854))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdbdb024a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239434865)) (.fork (leaf 0x16e2a4538a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10c611266)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x4f01e)) (.fork (leaf 0x1422744d88d) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf3de0258)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xbdd742e6)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x125e44274)) (leaf 0x10d1df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2744c895) (leaf 0x1458da))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe65c5250)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x116e2626c)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xba16c0e81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x130830)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x121892)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x134e6227c)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 33 5 (by decide))⟩,(bitC h 46 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de39c678af)) (.fork (leaf 0x14224447889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe0dba24c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d22a452889) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11161b268)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x14620c11803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14b866))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfb5ef3dc)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x11f80e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x12de54278)) (leaf 0x1da3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14785e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12a8a4)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb4d62234)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x11e635270)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x20230440841)) (.fork (leaf 0x10e1a1) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x106605262)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd45a1246)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x13a66d280)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x10f18d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd9dac248)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x20238440861)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x10ae0e264)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x5)) (.fork (leaf 0x17627c4d893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf1ddc256)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbbd702de)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x13a8c4)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe45c1380)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762bc558a3) (leaf 0x63e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11562326a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x7a0d40e815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xff5f73ec)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xcad8e240)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x133e6027c)) (leaf 0x1de39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 14 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(finish h)⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x10d18f) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdfdb824c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722a453889) (leaf 0x15687c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x110619268)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12e82c)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xc357f2fc)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x106a0b) (leaf 0x12be50278)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xea5cd252)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb2d5e2ba)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11c63126e)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xde1ac1782b)) (.fork (leaf 0x14227448821) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1318b2)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0xd259d338)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x1386694d0)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdcdb224a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x10d613424)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x5d03a)) (.fork (leaf 0x17a2744d81d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf5de4258)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xbfd782ee)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x13b8c6)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe75c7250)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ba36c6a8d3)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x11862926c)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f89d) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1025fd3f8)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xced96242)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13666527e)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023c4778b1)) (.fork (leaf 0x16224446889) (leaf 0x146685508))) (.fork (.fork (leaf 0x109151) (leaf 0xe25bd24e)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762bc568ab) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13583a)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x15222414809)) (.fork (leaf 0x14227c4781f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfcdf225c)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc758723e)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x12fe5827a)) (leaf 0x1ea3b472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xee5d5254)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb6d66234)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x139842)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xde19c27847)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1328b4)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd5da4346)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x13b66f280)) (leaf 0x1f63b4758cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c4504e4791461ca4723872c9e1309141208e629e0f092c1248e629e0b089c1168e669e0734fc6a74eb79d6e2e2a780ceb717113bfe75b8b869dfb3adc5c24efb9d6e2e0a745ce8b153d3be67458a9c9def3a2c54d4ef59d162a62779ce8b152d3a5e74b8a909de33a5c5474eef9d2e2a32776ce9715153bae74b8a889d133a245394ee99d1229c2773ce8914dd3b967448a6c9dc73a245354ee19d5a298a76fce9514193b7674a8a0a9db73a545044ed99d2a281a76bcea113d53a6e74d89da9dab3a6c4ec4e9d9d3a2732748ce9d13953a9e4de8ea71d2226ba769cea713553b46448866a9d9f22442874ecd912a10b2765c89508553b2644a84289d8f22442054ec58cfa1f4a761c28b04f13b0644d85831256160275fc51d0b013af62c385050ad53aee05d88969d732e7433f8b9e9d6f2dfc7388b809d6b04ec44d4eb3906220bc44d804d11413ac608c856c9aeb07f46ba82049d5f22642b589210ad13a364f189e51d0f117c03e88a29d13299c7378a689d2f2a145438e938a522272747ca7511ce29da745ca931cee2a5274cc48d113d3aae5298a5111be289a752ca3b016228f2756cead149a28ec51e8e9f1d5a3a8c74a8a4d1d4a27f45068a1f1d5a3a547508a4d1d4a293c5198a35144e286c5058eab13f53a7e50888dd14253a9651e8a3b13e623544fa4ead9d5a3a9474a8a0f1d46280474f89f11d36278474c8e8b1d1e3a4c74b8e891d0e35346a589709d0f3a1c4bf4e899d12263274bce97132d3a4e74989a49d1f3a3c4da4e8b9d16271274cce9913a53a9674a8ea31d423a6c74e8a23144a28445098a0d13fa27fc4f989f513da276c4e68ea51d223a344d689af135226746f5899a9d4b26f44db89b9016a3a92756ce951d463a8451b8a39144e3aa450f8a0d13fe3aae4f589e311a22792754ca27142223645094ea79d4e2664735899a9d4f3a344ce4ea58982225a74aca031cea2812751cea11d3e27ba750cea11d463a547488e8d137e27044dc89ad135e26a44ce8de913353a8e74e89ce9d433a6c4ee4e9f9d3e3a7474c89d09d3f3a6c4ef4e9d938e39cc4e44e9b93aa39b44eb4e999d163a544e14e8b9d1e3a2c4d94e8f9d263a3c4d14e939d2e3a4c4ca4e979d2e3a646a58d4912dd3a66743897c9d2f3a244c54e959d163a444d84e8b9d1e3a2c4d04e8f9d263a3c4c94e939d263a546a48d4712d93a56743897a9d273a244c44e919d163a344cf4e8b9d1e3a2c4c84e8f9d1e3a446a38d4512d53a4674389789d1f3a244c34e8d9d16263c7468e8f1a8635044b34e8f9d0e25d2746ce8913053a2e7458e8d1a8a350c4b44e8d9d0e25da745c9851d13224c4c04e87911e25ca742c009123e002a741c009123a002a740c0091236002a73fc0091232002a73ec009121e002a73dc00911ee002a73cc0051182001a73bc005117e001a73ac005117a001a739c0051176001a738c0011172000a737c001116e000a736c001116a000a735c0011166000a734c895112222b2733c893111e22aa732c891112a22a2731c88f1126229a730c88d0015397e43d800a9cbb21e40054e5b908e002a72cc8450015395e421800a9cab21040054e53907e002a728c79d0015393e3cd800a9c9b1a440034e4b8d1e001a724c68d000d391e34580069c8b1a240034e438d0e001a720c685000d38fe34180069c7b1a040034e3b8cb6000a71cc659000538de32b80029c6b19540014e338ca6000a718c651000538be326800a9c5b192c0054e2b8c92002a714c53d000d389e29d80069c4b14e40034e238a6e001a710c535000d387e29980069c3b14c40034e1b8a5e001a70cc52d000d385e29580069c2b11f40034e1388f6001a708c479000d383e23b80069c1b11d40034e0b88e6001a704c44b0005381e22380069c0b11140034e038886001a700c441000d37fe21f80069bfb10f40034dfb8876001a6fcc439000d37de21b80069beb10d40034df387de000a6f8c3ed000537be1f580029bdb0fa40014deb87ce000a6f4c3e50005379e00383e30009379600383e10009378e00383df0009378600383dd0009377e00383db0009377600383d90009376e00183d70001376600183d50001375e00183d30001375600183d10001374e00183cf0001374600183cd0001373e1e480089b9b0edc0044dcb876a00226e4c3b30011371e1b680089b8b0dac0044dc386d200226e0c2b3001136fe0dd80049b7b06e40024dbb836e00126dcc1b5000936de0d980049b6b06c40024db3833200026d8c197000136be0c980089b5b040c0024dab820200126d4c0ff0009369e07e80049b4b03ec0024da381f200126d0c0f70009367e06d80009b3b03640004d9b81ae00026ccc0930009365e04880049b2b023c0024d93811a00126c8c08b0009363e04480049b1b021c0024d8b810a00126c4c0830009361e04080049b0b01b40004d8380d600026c0c069000135fe03380009afb01940004d7b80c600026bcc05f000935de02e80049aeb016c0024d7380b200126b8c057000935be02a80049adb00a40004d6b804e00026b4c0250001359e0028023000d35960028021000d358e002801f000d3586002801d000d357e002801b000d35760028019000d356e00080170005356600080150005355e00080130005355600080110005354e000800f00053546000800d0005) (ReplayFast.packedGroup 6 0x42062ea889ca0ff09dc46b8280a0fb0d4441c88a0a0f7081483cc8c3040141de7ec8425112d41d675286370c72226c44b8355009a3ad2839c0f5113a18dc44d507184fa240c13b506f914206fc152900ea0db069c1cf82d8a0d71d443a688b0a0d3068c18482dca0cf0d3c085832a9d4f151c2a68e649dc322242064ea5913e3a940c8863f11353a9632088969d530a9415388971d2b11bc2654f7f9efe2292751c89b0a4e3f6a750c2630eaa228a756c21f11413b762ac855b1cc93b7e15f832d05b13a2673583f09d2f155c2a88e649d17227428f85e50bb13a3e5f8823717e541868308e8f1d163a5c7748a831d123b7c76e8ead1d423a8c74a8a6314a229945088ea91d4a284c529849513c93a964f589ff1d4a284c5088a5314a227cc4fa80af0972225a752ca0d13f6282c5108a331d4a292276ecedd14363b847558a2e9dbf3b847558edf1466292c7568a649d1f414c556506195822afc8308aaf1d1e2ac2830cee914fe3bc477c8e9da0a62aaa774cee91d3a3a6c52590611dbe28d274eca611d36291451d8a3d14be294c4708a509d3741845188a2f1d52419676d8a16a0c33b6c76e8a1c9db73b6c83090651d363a748318ea6a0cb3a344f45061a09a27e2831d06320c2225c4db84251371418e450906320c2225c4dc8423136d418e44d89b900a626da830c9b71fb226e282fcb711cf62dca82ecbab1cf22eb282dcbb9039a2eea82cd059112e31dc1558c78a0b331dc3c98c78a0af33a419e8cea9ecb3d9468983951a213d967b288a49daf34bc7418d30a0ab34dc7428d389dbf3b745108edf209a3a8c4fe4edd9dba41547468ed6a0ab41344fd50539542227c2ae8aa2a0a3227429386370bb9413e594817b165541364f98f3913e9412e5288a53209313bc2748e68a08f2fac5ff8c0117e22fcc5f2890917b541161fc84aca08739a4820ce751ccd40fe1ff856ca07b14742bf50379ce2071481b503b9c9a39a2817c6f5205d40e64148817102140de0cf819aa06b115c2e350338fee1f727dfc29505163efc258503199920c3c665502f8df639a2816c81d102140ae1499022a05312041fc83f0a04f1a5c812c81b1021408e35286a904f1408644d857d2036381c734501fa03217fc7a7501d8e4e228a80dc89b1fb638642be50198c02180c7905017847608e47334d8b9cda361c038806e9b0f361c6c58166a02b0dfc4525013912e124c808c63d0995403e4508f051cce01047a0500d8f521eac732500b8ace2262804c897099e3fcc803c4db1cd140161028d7505c20b646de8da91ccd400e35186a71cc9400604b88969fb33f64027889a9fff0c241858e669ffb0b4c1688e629ff7228410f822311963fe63c988969fef1c1c3858e689feb228c39689510e5d3fce44b84cf1c16132a7f8c72911453fbe4108823034e07f27f6c4eb1fd713b44584fe98fce1f8c3f087e51cd213947f3c4e711613f9666487e919953f8e3b187651cd13f867828f3e9fbf3c5c3974fdd82ce233c0b54fdb8af2226a7ecc051084e22827ebc4f109e622c27eac45309593f4e2cf859b11613f462ce85a311613f3e44d88a11f0e0d3c7b78219027636d47e6cda31ccd3f1e44f86271f8d3d966888d131eca21544514fcb8be617b44584fc98ebe1d647344fc7913e14fc241863d1eb13f161cf82529f871fac3f888b09f831ec43d78e649f7f11644514fbd843a22827ddcadd15e53ee649484d49f6f19ec7dac74912661d0a7d9c0bf112d3ec644f853f0c313ebe39888a29f030ae47c04fad8e9224d43a34fab8cf639927d4c313115d3c9644d8f5511d63c927d3c7d712aa1f6a7d2c50109f13e8e29187d29f4333f473f8cfe9f3f0afc1c14f9d9992332c3fb87f91cd13e6e06088969f33189c44f4f979cd219943984f9584f6242c13b4f938a8620427c8cc1518513e3e2a188350d2e3db27c6cc851cfa321a7c2cd1d1f093e2e2ef889c9f130afc1bd4f8791420d3c10e4f619ec2349a7c2cf611a493e0e3f187e111613e061c883829eff0e0c47a83789ef73dec2684f7d8c4e120c2574f7b924e134a7bbc8990c4e3dda7bcc5e50bbd3dde2a58f759132159c70f85649ebb3d7444e4f738b5e13e27b8c39706fd3d6e4388f5a9edf226c1a78f249edb25944084f6b8ace3da62c4858d11613d9e664830d19953d9668883a11a253d8e373892b0dc93d866908e811a453d7e486827e9eaf3d5c44b4f5d90da3d6e29385d49eb3253430c4f57899624dc2664f458eea3d127aac14311353d4e7098e211cd13d462bc89450af53d3e37686ef11613d3625689370955385670a8e689e9722642b289450ac53d2633b86dc9e8f0b7447e82de9e8b1dec3c188a3048609e27a1c8a10dbe256436e4e479c8e228a7a0c8a11e7e23fc10e4f3f8442228279ece8107713cee15288a09e7311c444e4f379132189c2a58f359132101441085649e67070c0de8e629e630b641708da90612399a78ac1cf1e29390639f8e410e893cbe2928e649e5b226c29185789e5739bc27f854709f13ca633d873e9e4f1d1c4ab87449e4b04fc44d4f238bfa3c8637886eb1cd13c7e45086a9105e1b7278ec87711393c5e3a78f169e370a4c13c8f19849a093c7314e479c8e1cb478bc7531cd13c560e38e629e27226c2c189410af93c461d485da9e1f030c0628e669e1b1c3c3898e649e17)) (q (ReplayFast.packedGroup 6 0x354c6a88e6b008e3ccc01551a5a2861e52821c23b0df21c0411c9042a113164c0aa90889ee7153c3d38e6f0a46140c7b951a3907a144a8d0c83d0865467e4458606a33b222c218519b911219b28ccc8890b4d3d9644484f69daf0ac411f505786ca0d8a76dc3af07593bc67788edaa09b3bc4520904d20ae2962779cef11de63b5c5214fa19f423d928b4cfa122d145968b29168a32f331c66c5195998a33628c9ccc719ad46466628cd6a31f328465a518d994232ca8c5cc631d21462661f8c54a30f30f462a5185987e314a8c1cc3d18a5460660a8c2aa2ff2fb4601517d97de300a8bdcbed180945e65f78c04a2ef3b945eb4eb7969e3ada8bacb511d6d45ce5928b3aa2e32c9c59e516f95f62c3a774cafd162141868308aea9dcf41845744edb94823bca778cef11db62862778ca1514593c0e6948f029df334a4696516da2da2b4a74ed16d15a141868b6906115a93bd677a8ab8a2db45b474e8ef91de23b9c7748a80a2db3bd455e516b9dea2aea781cd2b1e053d8668f8f609ecb343c7b251699a1a3d9284ccd0b2131459e68490989f43339c7d0516599ca3e82831cce320c5458e67090629da7337c769516199ba3b4a8afcca520b3457464b4e9198ea3a4276acc731da93e366388f8d20b231fa7c6cf8d191945768ad915d18d6416463d515d9f1a32228adcc5922b331148abcc2f22ab306c8a9cc0b22a32fd4842cbdf1d73416c5e44ee597363b92776cb991dd93bbe5cb8eeea0bb2e4c77b505b9df6416c82e8b911d722e8282ed05d175d416e82d8bbc9d6f2d8475b4f0196be3c0277fcb5d1dfd417e5ac8efc9df7453c77d905f16ae42145b3505fa0be2dd28a7cb41229b2cb48a5cb1722932c048a3caf1228b2b6c771cac71dd7414c5594ef394ae4132829d05720a63bcc7758a7914aa3b8a829d0531549415e51f8ed7942a28a276cc9a91db141564d38ed89e073c0c82a8ed71a69415682a8d3c9e073c0c82b8ed71a65415e82a8d3a9f433e8467d905719e13e867d08d04a0c7418c67c905719dd418e7d08d029da73b4c67b905719d93b4e7d08d009d233a4482c8c829d233e346484ed59daa41646404ed59f1a323a746ce8d20b231f2746cf8d19153b967728e8d1d722ea2746d05d176d3b9682d8bc49ddb3bb47728eb9174d3b9682e8bb49ddb416c5e14eef9dde3bb475c8ba49ddb41745d94eefa0b62f0277bcef71dde3ae45d14eefa0ba2ec277bd05b177d3ade75b8ef7210a2dba77bd05f16f93c067808ef7210a2db277bd05f16f53bfe77f8ef7210a2daa77bd05f16f13bf677e8ef7210a2da277bd05f16ed3bd677a8ef71dce29f47774ef5a0a62aa2826d04d1dea3bb47728a7aa09b414c5534ed99db241347468ed51d223b4c83151438f26225c1578791114140a675390031cca10748144f3b8d3a1a8434b8f3b04ed45063399032a27f39b4227844ca07b226c2c3903ca27b172c2e487d29ff339b4039806ea27744ec1558ff8a2771d9c13e51399cde0af407180dca26f0a4c7df503f9132162c81f513591322074286856a9f3f22941c88f9ea26739ac8144fa59cde3e927f4c7e10fc63fb47f44e7d9cfa1d843cf51318f121e443c7900104fd44be022889b008e012445088350af13f562438fd49d7b3af444c512d9d4a1912895c4af125a12d2741c2911d060cc41de83c6a253226408f88e30241449e4528381121a0df27b1cf6311413d667ac889ea24b15f444d512387022292890c3791149447e1c188a4a23b177444e511b8bb2227288cc5db1139445e2eb889c9cf739ec32751158afe226a889c581113544462b68898a21f094c451510d9ce2197273fce7f10913a06740887ca21739e434951098dba2282883ce83078d441673a847ea2071cbc45151018e56228a87fce71033543f639688a2a1f739cc22450f99cfa1e7a87bc6e7114143d636f88a0a1e71b8445050f19cde0372877c255114543b612b88a2a1d7096c45150e99cfa0ad2873c25911454396736806ea1c739ac01550e18282226a86fce770209437673f836ea1b704f444d50d9824a226286bc11f113143567398060a1a7046c44c50d182422262867c1231131433673784f8a19739ec0ca50c984362282863c563113143162b58898a187159444c50c18446228285fc219114142f642788a4a17702e444b50b9816e225a85bc37b114942d62688896a16739b422650b189aa225a857c4cb112d3a7e26988969d37133444b50658c32227a84bc4cf112d3a1674283ca9dcf3b9c84b8a5b1d5629445298a5d09c228f45208a2b20ca284474c8a12a12f425c74d8a3d14763a7c74d8a3b212e42bc8328a2d142a3b648268e8d1daa3a448318ed3134e23144d44e9f944e28ac74f9064a15f284404c8a12a15b31047e48c42a157047444c50a98142027c73150a78c46117425850a585321dc413d50a39132402c7ba90a18b423c5a7bec4051ef9427e56b858f15b142761618e62a13702f444b4ebf9136161c75f501b91363c4c80d858b1cd1418e83189ba9d373a6c5224f659eca345a84ccf651a29425e74d8a469d1b3a344f3504da09a27da84ac0371af207fa849ccf3106633d2848cbf1045e2fca847cb290bd62caa846cc410eaa310a845cb290be22caa6dcc1fd1b7207fa844c59502ae39a4843ce791ccd42165b28ea516c5420e5f886f317e5) (ReplayFast.packedGroup 6 0x2b12976c229045622ba975cf0503564302974c0ed00720cec09352e7914242445ff52e5a1222fea971d11712924202755c6390b6e3aaa72cc6950d323992729ce531cb21f6a830c5b5113d4b6e1e188a5110a227a970c69710213b9e9458ee725c22b0c82a92db20c14b8674e9060a0ab4a345574ed999261ecc64a52dfa5be3b642039054a5bf226482a803d1db14b7663492af18cd4b6e77a916ca423484445152d986920caa7fbcf211fee3d0296bd09f156138fe07690aa9c87390c3ed4e4b9c9638fc3a0523da47a226a96ace651f8214947955223a4462272969c86f10ee447a968ce4b1c7e1d22967c8991cca3a9c27f9240a59b00bc8714e9b9bf2380c74d4deb9bd637a485752cba16a37dc8575261914a21bc93052c989ba137c45852c7912e136423190b0a58b24b47d752c3912e39a420b9008a043228444d883508423a5c81052c1912e136423190b4a57f00b401f90e2a57b0d2c195528190364a0295dc67d0fbd4ae644c840510423a9c7ba52b783424aca95ac8a1106a108488452b3835a43fa958ce4b1c7e1d0a957c29d0efe228a956c03321c538067028e0109553d5e44b846f1ead3d467a8889a9c87390c3e952ab9136161c28d8ec0a5531e8c85e52a788de1782707c5871cd1493639f924d0e92383c73452a588de1cfa951ccc3232e48d4950ccd319aa3d9c65b8cbca53f197c886529d95ae054c56c529b965217d4595529995c22b8c94bd09f158a457a826c39b220d3aae23490809de33bc4755904c9caf395c458529589c63d3a949cbfb25232f3c5f2528f95ae166456c528d95ae053456c5237a46e2282914c8a10de248a2945ca7701de29d2944c89b0a3a1f6c7139112a50f2264282859921894a166558cbca50717e4734528190420cf49388898a4bf497c44d527f9df23c0a92ec89b1d46149c92e527d95fe2c1a93dc89b113a146c8898e251f1549e644d889d0a3644747129112a4ef3834734527581da0592939cb290bf22caa7f1cc411fc6310a938c0ed05bd386e88c8e1b210149be330910ca4db075c0e88e62a4d7228487989531e1549a620b90f29f1f20847c7526798323082932cad70b262b62931cb8d03522e3a919c307246549864b290bca4bf149c4188ea324bb37e488952598bc649628fbc89d0bca47da92dd0cd1cc949662f488b0a4af309492acc39189d494e1528896a4a3012c8e3524f835e43fa926c8a10ce21d2472590f6a4974884924cf170e89491e4508f211cd2491633890f6a44324d42339220a4870a3c13c5241a18637fc862523f902e207c4585229a452228291ec8311d4548ee6608cd2a4730a9483f52378cfa20bc87b4ea19d42399a91ad16522c63d848b38ef91f0a3c0a919c305115d48c62f38e68a45f09f44828278a45b178c835522b960e2c72914d22912a6228420c88351e1548a64508419106a43ca913c4552165385644b846f0e8a390470a90b4a44b19c473452238bce119c88c521f912e1e3c90f52219e2e39a43388748a43f225c2378421215d487622890b2a4370fdc7445219913a146c2f2911ca42f38a470e911ca42b42c449990969f2f228c7238f1708b63e5a909c40109b612ca908cf171cd21994881520f912e136423290b4a41b0e5c85b520b865e419a904c8a30cd2217c7f852078ef61014902c45d0c5a12b2901c8a31cd23c5c22d9102a4032274293846f10e242028ffc19f1cc547f637f86fd1161474e8e9889c9f7f0a4c26c8fbea3f718847d851f98136027473151f78a3e44728fac899066a03b48fa810f215547d644c833501da067c8f790aaa3e70fec74451f18aa6153c73251ef821a398a8f6cfe9239e47ae1ff912aa04344248798e3f204147a62a485451cc9479e1fe8e88a3cb0af415d8e62a3c7038407a90f0a3c303848efc10721e147760ff88fb0405476e7068e13216947662a28fa4a3af116426c84b09ef3227428f8f78a3ab1e943d38e64a3a7118c2f391d19f16250c88c51cf8fca1f9c734513f88c244fa8e6c1c9013a46c284ec2c12139472e076833b034e41b448882d6a393067487f51c7805e027408490e29f033e0445251c5914a0e5c0ad9014a387228c1cb8075221d4706452839302b242da8dfc033236d46f616782cd1cc5434e44c833b01da434c47690aaa37705140a48e66a37301ec88751b7834e0cec0fe51b5913200dc0a490d0a36722640c080e1215546c6018811321c546be24790b2a35b07640ed8e62a35719dc8864e3b9c6a38ec3e94ed3999a3b4a8d4cca7197d469e6538cb89d1b32646368e8ca28f311c62d514f983a30da77ecc1d18613bee5fb8c0ca0b7416c5f04ef797962f8282ecbcb17cd45368a6905ca0bf417c82e5153965e2d0a8aacb2f1691455e8a28b18a2b32c0c58c515b96062c7a771cee315e5414e8298acea2bb2ad45675151a0a62b228afcab51591416682c915f1975416682c915122ba326a82cd059195145468a88e8d22b631ba8a8d15122b231728a8d15122ae31228a8d15122aa30ca8a8d15122a6307a8a8d08522a2303a842ceb9210a2fe275cd05b1d722f8a82dd05b229a3bdc77d8b94a0b7416c5e6514da29a3bf48a78b5aa29b452c8a68b44a29745248a58b30a29345148a48b1aa28b45148a38b04a28b3b8c8a28af49dc73bac7718ade9dd7414c7758acaa0a73bcc8298ab69e67))) (q (q (ReplayFast.packedGroup 6 0x225c31a84dd21614f767598eb4a7b7199c96253d99e2e39a433a8748a7af37e498451339baa44ca9ead00326b54f4e14888aea7a30a2c14053cf9136190c7514ee588b213642594f57912e1e3c7ab51339d4e44ca777cb2902ea2caa873c8a321ce234c8755171a2e22c4c5904e11895e38442564f599eb24c6e1e188a4a317462c98d4e919d224c6a8c6ce9123193bfe77f8eee9d3b3a74572518fa2da2b9a98dd31b231d498e98d8cb09ddb3bb49318ee517b14f367768bd4a7973bb45e94eb1880e3ac29e4c83106b2226a9e3c1850c5e226283ecf4120f94f167d388a10fb61f5c41d867f04314eb680693aca75735649d553799bb24de295bc1d104824ada9cecdd9273946e6451839f23713bd644f863d1de94c4e6ef9312a5d30604974530f8d2a4c3a985c11126154f0e8fd889ea78316c422a91aea3c7041c8f151b1839e46c29dfc3a310c14ed60e993b4a62f1a7c98b52d59bb64b529c5c04527154d861669360a6ab106c9aa52df8df2405c38092dea67f0c5c99f530da61a228a982d30511353aae755889c9da306a47685299a53245768b5915ca5c74b8c44e53bd8d5a1aac73253bb914a3ff485b53b9809642fa9dbc16301da2262954c8a50e2221ac95453b585964aca76acc611da94ece80188a0a76310847ed53af8f661eb485b53ad9cca3a5c29085ab27414eae8de92b2a7534e4c92753a7880a101c0fe53a58e2222929d1c89907f24ca29d0c50321994c5e20d9316a73f390c734539d9baa1c3c33d9378a7374bb410250219136228495a8677204144562c59114a733011c7d953978cea497c7345395a5aa39929c9c2c5058e398a9c8c3f31d114e3e1528282a5ab375c6e985ab25a9426e44b909b11923eca9c6d18b23194e2e04a810925994e267758ee31f764a34561537da6fa42344515077a0ee108c44d4f8d98964c7698e8c5f1f193f4656b8fd115b14e1e06684e1112d4e162038200a70712c449084b29c1f162c70750a195ae2b6494790a0a70316dc2da8e64a6ff389c734537d9882099c6214d9594a6294406692f7112d363e6c78d94a6f718e444b5379a01a198c8864e8d97e224245f95147a28e3a326cacd9502cd4dde21090f2a48b22843c492449e3f228433e8f1ea6eb446449f911aa6e716b4236921c9d8b20bc7624dbb9b76399a9b8c1651b2205aa9b7c89d1626423c58e8b32a5e3226420292f0a5cf334c8b15047a08e4b9a9b6c1a323754dae44d85870a36444a9b4c89d2596386c70a4f5b9eb622729b3c7170e3239929b2d07320e94d8e5948b2b211617ec4585361849206740de92b2a6bf2ce45898b1ca6bb473c3ed4f7b9ef6225a9adc41f0a824d661fc8e88a6af4a6c9398e68a6ab1504899509581c2049a7d4ccc9199640c47d4533f862a399c3fb933e9b7336e484a8e66a6a7313c6698c6119823b549a8d31b195d4d0e44c810d26854d3e47c90eca69b116473452d1a5a23d8a9a5c7890e7d41e619681c11e0a41e480253498c7242029a3c04d1f0d3dbe3ee89410fad3f3e44d8fcf1142226c021834f1f7a35e47b753458c461174256534391320cd49a1507d9f7a3cfc83e867f0fa54d0e01c90aaa68303940b2533f9ce639a299ec67b22194cee0c68f54a67306040b24fcf809a3f3a99bc0e505b14cd60c48164a66701e48764d899d76362485c533197b622845fd8bfd21062f1c77b532f95ae2b640aa81571ccd401e26c9006a1af069c19681fc9b4f42ac6d390d6a12f225c84b89311d3d4cb606380c9115d4cae6df8e66a6532264285881d21853e2645283911f1141de029907711414c9e0d182d6a38b36546c78162a64b229499282d3238a3ff2992c8a5072e448c88f81591e0d471678391c4a6473c2492150598922152420e91e6a5bf39dc7344ed99d324192951c7790f0222c2962c8a3258a4402849d09325453bd62419064a5174a2c562889b11322ac49468ef5159a2b8291ad09324694b7696e8ed925be498c9459058a3174b748c54e8d9db24b747464ed3a1263b4a8b0d09322c13e3696e8f8ca2d74a2c8b5505fa4c6417a777d2631ddd452e94592df22962d22776d2631dd945de93191769d3b4a2c74e5321a5163bd2829d2df2516414a8b6d28b22d93ae6945926325be3ae28a6d2df24c64a2c8a6505ba5be4a2c931905aa2af4a2c96f9156a2934a2c96f9148a10b4b7c9459263210a30328a8d2df2516454298fd2df2516452c5a14ee3a5164b7c7714eeba5164b7c7754ef3a5164b7c7794ef1a5164b7c7785145a5164b7c8a28b1ea2df3b9c8b74ee99dce3ba28b2d09322c93e868498fa0a2d3424c8b45063a126418a8b1d09322c5463e76c918ea31b3b648c64ed5a5ba3b52748d2dd18ca3a4298eced919394c6e76c8c9ea633121c2448e64a62f12042ab91f2a62b204c40c88b0a627225c6f0841520114c1e44c903f07fe162c98353119cd2473c33987d89c7716d42db889b0c6e149c71d8e6523e237c475150e9a5da43a4457530f8cf249ba986d101129e43f2985c34b01ea3ad2954c85125514c2644c9111260f24f48055305a1b623bc7aa5303913200e40c090d2a6032fc48218bf2a5ff2ca40bc8b2aa5fb07140e58e62a5f7119c3a152f9913a21b4293911ca5ef294c2708a50a5eb1d4c7058744a5e722641fc92f18c5a430a977d2df25163bac7dd8ee3213e) (ReplayFast.packedGroup 6 0x53ce450878f083a4422a76c40107f639a47e08e42a6f34de4a76889ca9e339bc78c54eb913a0c7418c80ed0726534c171891729d539167008f171cd23914881512f85c20b9488f54ed914a0c7418c8323063e4f24076839329a60b8c48b94eb114253b4a7782e5225e3dfc89193c70c4e0564a7890aaa25f229418e832106460c7c1a582e511363dfc89185550c6e056478c90651dea00cc74c9319112e44bc87154f180663c62a77c8710f4219f43ee512f8a4244baa76c8a529724e0485b91271cd6093c12682e51e3a398c87887a11d263b12a75c31d06320c84191831f2792419c96c889b0a4e1e84a3d4f23a03e3c8c7a754e990e64ff2a73c483200e12daa72c897054a09daa71c27911b60a02a53d2af294d53863f7906aa9b714743f3947aa7374f4c9cd537986320c7445293791142536c9ce94d2a463179491854dfa9564abc0fe54dd81c643c2a6dc7af1c6a0c8c18f831d06420c6496c906711362274a6cc87127c5535e01980a11e6553560199466a6f31a8c6ea88a5063a0c6433b937929a703b41c982d8a9a31e3c95a54cfa15209daa66c89709061e3c90792c29b970b646e582dca10b22941c2911f1b920b8275cd4bd298a525475c8efb29924212a65d4bd292a2bfc589914a9b772cd457f9158a437104490d4d77a2aa3bfa6d6c89900722264071833b215536fe6df8dad1ccd365e6cb8d771b7553265ed8e8d17b9531e68c88731a35531660394c5180e1c5460454c59146091c6044ee9a97a2be4774535f96464d7a9a3d3471141530e25889230969494e74c848324a63e52a60c17902ea399aa5fc8a30cca523aa5ecaed29722bbaa5dc8a50722090c85b54b9913e16ec44e4f89914a0f041218f88a9132294a449120a96f0b8447482dca96b0a4ca4e54b384160812a58d351198152be4108f92a95b069c76f51ef821e47ba8a9d15320bd52a60d394a8a957101c01e8898a9530e4417054a7807a12b2a52d495213e22649978d952711528e1c9816aa4e30afc1c99270a94309fc483827ca93f0a9404b827aa93b0a9404b827ea7674ecc935549b84a209da86ed0dd115d5266450834f03aa42faa4bd495112e28ec97b8eea9de73bcca4aca111d32284aa49ce3d1c923dbaa48d3cb17d1523e451877b08ba4072938c32f24e15236147809704f9522e34d869f1cc952264899014a90f16bc2d88e64a90b3c140b792eca907228c80e895f22013bce7798ef125ee28f2a40c95b102151fe35786b1095951f62ac90cca8f71f644ab87daa8f304440898f18a8ef0a7c144827a9adf043c0868f18a403227432192009ae735cc6bb82009ae335c46b78200a7a70a1c9e9501797e2405c5f954759dfe2ccc5a352df97e24b7c5f954738422083c10053f78a4e1f7a780c0e305b1364e8878d9321d53bfe8b68efe9d6f45b48b88b231d6e2cdc8bb8b4b22fe3c047c893cb23062fa49c68bff2322304c9fb9234a0bf45b482f5471a2da3c028bad16d22e951be8b68eb69d7345b475c505ba2da416a842d16d210951b61c882b905c151ae84e832d065551a665b92631982424c8cb8cab246a328c7f28cd2a047090c1459022a8cf028402290e2a8cb14548668e1f0b09518e44f887f259151861c3838d2801517e3bd8405095942f645288530e2242f2823cbeb208d51763d593a0a8b703ac18582dea4fb2cdc9af908f24f951661cf8164a22b226c20c9114a8af21c423693fca4f7227493d893524f1515656b85a115b1514e338874f1f5951465f8870117e54dfe920937f2189487e90f8643112d513e1c79106a89b1f4c4b087d4a3f716a444f8637127647eaa25c2e7196d45868b68cb722b62ccc5a38eff179e2f945fd8c11184230d4625931d24c633048cb915922a6417c77b8efb1dfa451c6568cbd22c1512632185270bc1458666a91631f423d8493f8f85213245846678cd11fca328c8d354199992332c3fc9418a88f444449290c4a88b03bc16c54439bc2379490854419d0217ec44e543f8c3a18a4458543d8832162c892543ba6d6492a9a6d34d114550e61fc8e64a86f39e4734543580ee02b2a19cf1727b2119c793543182d6059c9e38e87095936a66d482e0a85f11ac857534da69a391aa16c41b279d4f6e451874f27b550ae8e786750fb950a645090c111963ab2a13c8a106aa013485f54258c6e227aa11c525219941e676f80eb20f15086442889e9dcb3b9449091d69cfb139c73e541f89da1004255541d89ca13ac7ce516d96aa4f1c5a9518fa31e45b4a0d8acca2db45b4572541b95ae2b6456288f315855066664933f19954f269e4882f114147ce24491f2a82f0f04921c2432485505631b889ea827380c7344daf82ca36bc0b35411910a227aa07c8990076060486c540d88de4da2a05c46f2595502644c86212651501e4528f072419501624784911cc9500e450804d054a42faa00c14b028e22ba9ffc45321654ff639f895d0e814fee8a1878905014fe63b781cd04f135d614581a71ae94fde6128cd3187233049facc4f1daa4d429f9cab122ba22645708ae3251a2b0c8af53f1854a49b47ca53d1837e4f429f7c89b1d2e3f6a9f6c89b08424f3a9f5c639090642d29ebc89907fe4f5a9f4c8311c1e150c2c253e79132161c28390c4a7cb1e2c7ecd14304f541de83b8fd9112d4f8e29388310fa54f8601e8e88a7bf)) (q (ReplayFast.packedGroup 6 0x4f9e44c8543103a4f9aab4d569110a227a9d3cf3927f954ee8a1878b20fd55a69bc88992ad2189c44f4f35a2865512a75c7f70fa943d633986f921e94f566e893d4a8d339947e094689f6b19d47da521fa28239a2ab4d569114a4de444c831d06320c84191831f2792487ca5c88f502b2056ca75880b113a227c75286390c7618c42a58637112e226c40092bd069a0d3c4508f3510fe53bc4388f831fd21ddca9d4f3585b20b84077815f02ba3cd48618eaf274e101c148820128ce3c647318f7f210a371c87f887502a219fc8a090cb0fba4dfc0699136a0af401c895521f863e0c74452921f04a20e4c85b521f913a487c438831f063a4834452937911320c6419083232792415c44e921f10e20c7c18e920d114a4de444c831906420c8c9e4834f1142542c33e8897113e152c9ff92fb2ae20e4c85b82d905c2093c12680ef01ca398c73594671f82101c75880312a464504895851f2825415e44d85430a4e415c29388990a8621c440e93e7260e5594a19845908ce450cab792af0ef655149d381fd282a02a4aaf912aa0af0e4c89190b705b20b846e7824f049a03bc07280eb1b8a3724731903f1e6a0eac87183b10ffa415c7218d7106b639a473a8459200a4abc83c52fb8ea64bea90fc31f063a229490f8251072642da90fd3790696226c44c8543063e0c6418e950f260e20749f38f17113a0d24450921f068e0d04ab4920d114a0c841918f69255e4e9c86180ef0a024fec1d192c50cc6227c9ff9384a7f7448c78e82f9249643c49fd53ff8b6e4ffaa87c8a50726543c8914f699132150c452881d27ce4c1c78b8ff51d0e117422c8e6928a64f6c8a187850f1a0e8c42b885b224642dc1d282f9049a3da48788daf20853da67b49134a08742a49e9827aa70b400c9c255659132150c40e93e7260e1e8473486752ac94e169ad8e64a0f30e4c16c80eb20f23c149c284ac9ae314743fc947aa1c7371444d889921863abc9d384070b0e0a1c134820121c636f41068d7111420d6c82183671dae08f2ab7c8990a862074983956ea7f74abc8a1878f27f6551444b80a11e3155ce7038df924d555c6450867d113220743d0956d2aca4f5c1ff92412016140470393b2aacb39a48e793db2aca1f72ab7c7a11fea3c5cab6c8990fce141ca3d8e191d5d55ae443889eaad3221c44f55679132162c1ff900aaacb3c741d19122aac71fdc8855525aa4a41f2ab0c4131cd154e64a19538aabf384c88b553d958654f444d4dfd9bfa12c2aaec2a1050e09ea949cbdd11422f1c8489292aab31224aac9318aab71e84244848710e2548c33e852529f2400caaccf0d2a85555e957877304f155563b984acaaa700cc956812b21a1554633e94d8a357400c8d553ff88da4ffaaa7c1eb225155369e39064aa7b4544a9e554b9e2e11647fa54e58906122ca725547891216d47869546aa931c3492555478b6a16dc8019381201a550aaa2d2af0ee609ea8d5c6630f5246aaaa1c6632355482622e9208aa831cf49f1527fa30649fc9c69190a043408445051af88a611ac8d7553f910a227a93bc1592a4d414693c90511c8649dc840553d9f764b5ca4a52e597ba22845e88be525c954ee3f087e70cfa3e0c835878521f24ff4233902eaa7337846f28fa6a5874b04961527f97b62f448238be5294e4cc4612927eaa6f377c6f18fa6a21b198c33c910caa6b536ca99d3db269954c63318ff0a16337946f19007216224a4960552f96525304595552da00e4c4c20a952b926642c2785c8a1200638146fb93910cf23c2aa94c41327233b749c88e649f4f473c3ee8fa70ce6147c734527f987254146278c2124fd40868019020aa4f038487855259cea3c12a91c8711d89548628f8fa6a41b2294121920caa3f39d4734551d9e2e1ccaa52c0ed29494086450889b08421e3c7f99020aa3719fca7c54b3a9660a02a8cd05b1df5545e43388b0aa2b37dc25555138fde1fd445854f9a9f23992a88c8a11e1624a487b550f85ca0b82a86c6f91cd14de69bc889eaa1719f496e4e579ca2395aa84c8a5070a0e9488f4d7394a236546b98e66aa0f179c2f292590dee39a296ec78f1b8311bc43893fca4ff30d476a8c4b26a24c746608cab19a632f48b48ccf1ec2418c93f9167a2ce3e126e3cdc727a622bc6e08280a7130e141c588aea2c30e8c42f82d8a8d319ec9f15379910a4de2a52c3a310a20b62a5ed4bd2949531ea639468a98b531ca629160a92b52f4a4a93889d6f5314a638eb6a127531c84952efa97a52549775235a98e48d28b6d4bd292a53148b692dc9df7531477d514ba92a52f48a55181a98a46027c8d4c51f21414ea4a9052a29b52f4a4a914ca0b75254a5e905aa2af5254a5e9156a2935254a5e9148a2a352548a8531fa92a52f498f4ee3a92a52f47714eeba92a3baa778d4951de13eeea5e8fbaa28b52f4a4a9144a2df52f48b74ee7a97a3b9c57d8b109ec3531c7b04f85a98e3e12a82d4c51821540ea5e8af8aa0352f457b54a7a98a304a867c17d028e433aa7fd4ff294e0812a7fc77b081212b2904c77b241153f6076839305c5537e31190a729be44aaa7bc8970c72401c7dc90b4a9d7203c8325379914a4de4128831d06320c7c44e94eb29ee2282a7dc8a10f1e105c92354f99f8214943e954f7914a4f24076839329a63dfc17182e5122e53baa7ace0121e9) (ReplayFast.packedGroup 6 0x4c42ae3c31505c136b69e38dacab8b498c6604fa99f5206346c44ecda0ee3b32ae1d39329754e862d593a0a97b0b7448982d6ab57289c55895ab1f7639e4a5e55c1a72640daadfcbc711422f74848955aaa1b2fc45f994512a19425e20b90969bfb37f425655bd837e2282addc7f9267d56e644d8ac5251a4522998cab11132226c562928d2b413a36a828e8d266156de5f295a4ab6b2b1409b8ac2ab6739dc73355b182ea437aad7cb4b28e13ee696190071f713cce1dd82911e65528e07694a2ab5b2b84a8055a3ab4607f2ad5ca27156222647dd949524ca412aad4c2b929a542268448ad8ab4f0ceca7e55a597f65412ad1c20903f556868af8fbaab3f05640ad8e62ab3b056c936559b928e2042accc81b0f42251c40855979ae6332aac4ced5189656228c4d189189e4e34acaced524fd4d4e8c88c3926a5564e0b388e302d156465f48bff294d563e7dd8b08ab1b18cc44b558b819e22baaa9c8992726042444c833b058e4e4c97e95531ad209ac0fe510d8ab2443476e5589a63a531aac3cfbb22b156160ad93929f0b221445250b188c642c284cd0991f093bee77b92df1df5560e5e88be4ab032feca828c20aaff2fc41198bf2aafb4b94a82557ba4ba4e7aabcd52f1cf24d5a6ddcb091b754d4e9a99234aaef39e48255051a0a2226a6ddcb1326de2c746dd5575986a3e3276bcb471dfd44d67dd8b0916394fee03890e4aa6b00dc1168200a927289c44b8a3b25ee455a9c2c1bf27a64bb4101539b837e4e6a83ec67f1e7d3cce0c1944e9ed73bfcab7d2932a09559610288c704053da61c980ed06764e4c16c539fa5124e7a79ac7b30f42543e19d94d2a4ff46449a8923ba47648d27d7c7b71f5d4536163939325fa53526b9c315062e399aa25c7a1128e20bc813512f913618dc955543da87a226a9d0c525274146c602280952361410ea028e65083a3a22987c7af261d55060c68ebaa7174e2c78c4f2389f61464a3e5019a0323c8a8ced19d081d54ce28f87f90fa935c62328f26a66f0e4c99b557390ba3ac642c88b0a57f39949e0c46b2781416e82d90911df5408644b889b11424084210878f285d51a644e88710a4e4804755841b0b6a51a299dc38922453a0e28487c4aab73bdc77d50e38cc24cf2aa3c87111364e5c9f15299852607f27ccc6670f894de680194f29e57148c79554eb8cea53aaab4d1432865557eaaf88a52ad23a649bc8899063a0c64190831f113e12242438f9904a23c34a728f7f11424a641a582e511362274a5b85232a8e4034280947ca533557c452831f064255a474c889f063a3e641288f7f1e3a539445084890e1e121c9e4867d29f222727ccc31f064255a474c955f114a227c2458483112e121c9bc88990a9612241918f99063a0c649e4929911364af41a1834d069e22847e0867d21c623d40ac815b113a556c438952329f24bec28f94b705b245043ee8e931ce239a4077815f0626398c1ff8e83008a557488888af0b424cea871d569113e12242438319063a0c84191831f2532226c95e8fc1069e228474c955f0906225c9bc93c921c6556c44e50e3869e228418c831d06420c8c18f92bd0cfa0d3444c854b114a3e649e494b70726448c85b82d91e3a093c12680ef01d603948a08ec50fba398c79b8e1d062a438ca3392bf10063ac47338e752ae639a294cd379155e4c848c78ee92a062264ab4889f090628f477892992a022c348b8831f0642557c452848b18ae152c7cc8d07063a0c649e4909f167e51bc6b883a32a6652e444e8b130c6e2c844068801101649f4ab3954116960d241a5947111422f6c561936b1dda410c8af8ca3296e44bc16c945b1f763d9ca258309048603bc0b0815d1612305c79b90c315fe2ca458e8bc71ae6127459993012796289c5a3917f229a3bfc93f55339ae20e8c18f83212ad23a64aaf889f0916120c44b93791132152c1918f99063a0c6490691231b9e3c74a9983490682543c45093e7260e22749258f351ed154ceaaf88a5063e55a474c889f0916120c18e8d710746448c78e90b7241a121c9bc889909123e6418c93c91f8254cc44c854b103a559442b885b08b255bc4408f6aaa670b640728f192a66225c1908323063e0a940238f3304f607ac83e8ec50a4e227283ed07d0a4e2272a99c8a11d8a149c44e527f9f2249fa871c8992186438c20394669ae30c7cab4955f114a227c9bc88990a963e6418e8319279235c4a5c88f5113a18dc40688011016559caa08349069622849b59043225e0b6412180ef2186126c24c8e469ae30c7cab4955f113e121c9bc88990a9612247cc831d063248346b883492a1e228440e900d27ce4c1ca99880d09364e14aac4d71863e0c74aaf9569113e483419088a5090e4de444c854b09123e6418c93c91f8235c4a4995690912121c7e093791132152c7cc93c9103a54d4406849b273a4fec7a554938726448c16c8f1d01de3cdc81f8f17258a524c9a68e69255e39d48025043aab214848ec5541913a35c47ad88712a8250ca9c2c5011e954fee2809318aa6b4c1ca9a4f6b91321ddc24d8f6aa0f3380c255527f985a423493f4e83873a3a0a886d0032219557e442889ea82b221444f5571912e1e3c23790b4a26f3e147699098a197039487851fd97e247f45f94dc787fe136c89550858cde4a7a814ce651cd640a26b8cd71296e)))) (q (q (q (ReplayFast.packedGroup 6 0x2ffca539181273e2b1444c928d113e42349e48cdb10e24ffc4428947277a21fc44083c3290221c4450909117ba2f1c5a6947127962fa45ff94a7037e289c4668899251a4234558863925ee58aca658a3b229a569c3f4947b0fba3a4c28f85250cfe19d433d8f3f200e39947358ded22564f1c86981eb29c63c640839292a90328f4a658a531fd251ec3ee851f0cea412a949c1592195453616382c5215209dc1278f1902124532a65c8a129963bfc9499505184e461419d9609182e58729ded3bd29013d7e315861f1f05413e5948b2b209e05c49cd50cf913a226445081bf113e4e7c4668357219e3d7cb179373067654d46518bdd21222f1c5589321231e3ba4a819631251654045869171144e3bcc9988b0926be45d48bb917f1d32120c44b82a52bba305c7c89627147a2214683862308ba2b149468cb7211a4f2466d908f2c6e423c2d48871113222840df833b2a6a328c5ee9091178e2ac4990918f1dd245c49af917522ee45fc74c8483112e0a94aee8c171f22589c51e84871be6315c4428d0708ba4a3465b908d19b621fc44083c32c662cfc616867b1c663adc3ee910319925074a70563794a612ac8a2803d1666568c1488287078658dc7d4cfa92b2d4dce45081bf1d32120c44b82a52c4e577422e885f1fe2198c98c93a1113958be44e8899114206fcb17833b2a6a227ca6f8ca31ebe433c4428d0717ba42445e38ab12642463c77495032c624a2ca808b0d22e2289c779933116124d7c8ba917722fe2b149cf928d196e42349e48cdb0b524dcc1e19609182e3e4443f88811f56227c31c95d29f57225c51e8fab11420a940df8e6b1bda4d14b13809f1ed13eaeb198ddb1f564dbc7f59636ab2f565c664563798ae22848488bdd178e2d34a3893cb17d22ffca538c25230a4e348c8923519a633049a88ed52c0e313ab1ac7ef199558ce847887118ae32dc66d94f91cca19d4292942309f6412ca3d914516662d34a3893cb17d22ffca538c25230a4e346168c39189e3b549a88cc1232e48d46698feb99924104a0e87f50fde3faab17c89d1ebe2284867889f0c4606fc9cf8899279216a49d083c32c5e188c2d4863920c958be44b82a510fe2204b1788a1054a188c1e1845d037e39ac6f69345096a0a547f4828128f63c647498107058e49dab17cfab1fd2429c3bb95451f0618c476c562d8a3e57b27afc947113d3eae43893731f561f72867c887113d4ef635686ab09164ffc9c093bd284614943dc947aac534ffca7c5631ac62554444e5631a792227c2aa963107862214408833d273e04bc099889911420d5c1a296292a1e44a479980ed07260b1c1628033219e0b5c78c8e632736056c6e49014ac53227cb1893c90aaa204444e85270f7651eab18d6311142554444e5631ac62554444e5631a73e58c49cf81cd025e04e4099889f2c523a642458483112e0a947af954f1e7e19fca6c889cac5358a49cf81cd025e04e4099889f2792553cb16889cac53227444c81cd2aca082cb14939f025e04cc9e4852728f61fa41e1827b0502361419d95a72c5e44a2b18c89906760d141ab8133279203b41c98f33219e0b5c9cd8313113a149ca3d55e9913a21c431b95e89ebf3d7c13d562f80664e4ab16c63729b258ac83e554f83d2553ab15d143054a583ab14c887113d589e14a8f5f2a894e7e44f939f110a22929cfc8991e6a226c9cf88a12aa22272971c89b0aaa227443886370a4e48f4971841f08da3f029cfd39f0526226401c833b2b45589644d8555113a21c431b925f1c7641429cfc89f273e3e12a7fc20f29fe51cab11cb331aed577612195dc9fcf332466587f519963e74a0e87ef1fcd58863e087bf2589587e78b91cf08b21ccab0ecd0718ae581c6108c4f1daa3a44a63931d189630b461a5609837e5822af6cf17239e57b4734552d912e3784a964ec384863b0ab0dc65f2205452e8a58efea73f227c44c93c91e6a573aae9c5a92ba5573e44d8555113a18dc92f923d27c6149c43895cf273e16d49c0846708b24c646f491170c16384c25a4e29913a21c428f947b1c52446ab0cc7851f85585e44e85250b56446ab0ac3932c274e4c85b5611a342191aaf7c89d10e210041fd95ff29f214942d586750e7a57baacacc4f2b294de6450867d26f1583e44b846f10e24b0485a92cb239e51ec3ee960d8a3e582e33a9006ac13090c14594b2ac0f30b461c5289a512551ab02c465220940263f08f8320d61ddc7fa552b912e401ca959008ac07389c3ea560180e649d61c99274a477464491d55ffa916438c73255fd8ea6440aafdcfbb22b557e661a8c4f2b1157de8a19070abeb090c9e855f388363f6aaf8c07327253ebe3da8faeabdf48c488d53e390e219ec3d793e2abdb19d4333910aabd72274438846f0c8657a629392e2a4af529c92b8ed4abcf4a2ca8055e5a7e65402af1d05d2b4957865fe95049b5b3a648fc90651b3a36b2aefc777214d5776145827eabb728f477852ada5fa4ab2aecca5301a22942aebc2e111ca0b6a883c33907160a5c0c59106abab0b1c9c9926d238d43560a490d4aba7188cae8c94720c9573e44e889b0aaa18dc29390509bdf39946f793eea3a7474c8fb8e68a83f48c4a0f9258ab9b423c58a50419992332c7ce8317062a4102ae5d04b20b557265138ab11132225c51d92f729294c466f38de11bca) (ReplayFast.packedGroup 6 0x58a4a1185251c8651ec3de8ecf2346218c72e947f08b239a4a76912b09b613bc27588971cbe0a947528ebb013e02848548f192751388e28c947b1c4651f2953c8710a4a4a9a72fc8a10ef6226444e88712c52508c29290810cfe19d439e873701de51ec88e846f08ce485c72f88971cd20a947398f3f0e164e7c76783930a22467c302817102f653041188dbd115e0ce416b539f9fd243e47c155ef8d3e1a6c732877b268a3c8c200869b113a57bc4389432a77f4ffc44e551d872642daa3fc77b095a51fc200951c9cbb39749df5631913258c43d68f3511494e4698c8df7272158c644f9631110a2292b18d63126064e7aa6ac1cb29a958c65e38ab12c624a2ca808a271de64cc4a7f889f219e22649cf93c9110a0f0c6838b3f1b162274acd833d2642463ca818b0d16124d7c5a5947127963ba48b8917522ee120c44b888718ae12242438e990cfa423466d88712a464ef428f94cd29f2556499e8ca32a1e03b41c9948105ae2f6c6dd831717d22d1c98091791dfe2ffc5e794a717ca46045fd9505184e46149c68c2d1872313c76a94c7263a312c61a8c21182e090c391907129bf450c7d64d8b890e400c44e94cd8a4a548aa7fd4ff26064e7a96ec63925954e7643894f9244f11b491354ffa9fe52e444c939d113e433c9cf93c90c1a4b74a7f889f0b52227296ec89d06760e4c07682d72a1e0b1c162867d10e2548c28f92dd0fba4504a6681cb25fa42a478c8d8b25f64cfaa7fc899273a0ceca7f889f2792543c0768393058e0b5c6e294df03964bf478c815b110a0f0ca448dcf1b920d7c1b08edb2c3d537ea6f939d1132433c9cf93c9113a4b7619d839301da0b5ca8782c7058a19f443895230a3e1f7496e889729aa42a47b48f1925f6056c6c5933ea5bb19f496e54df8786227c44293c911324e7419d94ff219e4e7ca8780ed07260b1c16b8dc529be072c97e8f1902b652246e78dc906be0d8476d961ea9bf2264a8782c7058a0ceca6f8e6d113a226419d80ed07260b5c33e93c910e2548c8a095330a4a3c2c97d8e68ac3f3c741d551af813e4fee03f93fa9cdb39b48d78e6329aa225a9cec89f219e4e7444f90cf0cfa4f2435386a32c5222729ced3c92b36220444e881910264e7433e88712a4653bc9ff96292a6e14943f187b50f6e3fa4a948fa72c3e3c5c22c8467220a1ddc2f788b0ac5321c4b14510d8212041c7315535a63e417aa7fc89f219e19f49cf889927920d5c1a28211041e559414894ff2a6a227c86788990422083cab2828b052a4f24886889caa6b227419d80ed072621c4a39953505ae1f740198317062a0c4c7b48e672736056c0be9370a21b19f4438952329de4ffca9b8525221a400c408939d1f5e53e4a948f16a9ff084422e8623067653fa867c899219e00e445082930676568aa5ac1bf052652d4486949ea19f4e7c4508357119a2ac4990918f2a0658c49459501161a227c44c93c9144e3bcc9988b09219e48b4b048bdd114242445e39321231e3ba48b8935f22ea45dc8bf8e99091606fc2418897054a577460b8f9118ae328cacd833d2a6a32dc8468cdb110a341c1e1827b2aba2cfc1488c2d1696460ca38938d27962fa45ff94a7184a30e46278ed526a233048cb92351f52334ab04d22d2792227c867959b067a2f744509091178e2ac4990918f1dd2540cb18928b2a022c348b88a271de64cc4584935f22ea45dc8bf939f068a0d5c5628899251a423466d8885110e0f0cb048c171f22532c44e833d114222647b588972902534aa65caff1e66543c8ad904f29022ccc44b8a3b169a4bdca3894cb279656427b5c6392ba548b686788a1037e4e7c44f8899273a48b474c848b09064c6444b8e6f054a0f0c83894d51e3148b69e4889f219e566c40c8813273a0cf45ee88a121222f1c5589321231e3ba4a819631251654045869171144e3bcc9988b0926be45d48bb917f273e0d141ab8ac511324a348468cdb245a2bfc799915b209e2ccc5a6947127962fa45ff94a72302221444388810786582460b8c25230a3dac8aa93ff0f7e1eecb1093db28f61d4c3a8906b0a3e1494964861f1cd258ac7325155962a45648aa961c9ed722848488bdd178e2d34a3893cb17d22ffca53908d147a532c5298a512c421d447eb54d5821253528aad1551ed558ae1f9912aa45b227444f885f2792433cacd833d1142188c22e8819102616a41e18887110258243e19621245a171a867c8a1037e4e7c44f88992792433cb158e990916120c44b82a5229a227444f962b090628f42458bdd114242445e38ab12642463c77495032c624a2ca808b0d22e2289c779933116124d7c8ba917722fe433c6dd8b4d28e24f2c5f48bff294e46049cf8ac511324a3484693c919b622149de87e70fca412c96d94caa29b543c44e833b01da0e4c8a68375277a54d416b890d2aa60c5418b8d8b1ccd4ef6438947b0fba149433d9318ac572f744509091178e2ac4990918f1dd2540cb18928b2a022c348b88a271de64cc4584935f22ea45dc8bf90cf1b762d34a3893cb17d22ffca539181273e2b1444c928d113e423466d962b277a2272b15d50f110a221c1e19481112e28ec97b94caa90306fc152914ca77b2f744509091178e2ac4990918f1dd2540cb18928b2a022c348b88a271de64cc4584935f22ea45dc8bf90cf1b762d34a3893cb17d2)) (q (ReplayFast.packedGroup 6 0x53cc9e04dcb913a16a444e88711f5a50cc835863123ed4f0644288a527823cd444c53c1913a1a5cacd95230a3e4f0444e95230a3e1a5cacd833d10e219f444288a52896226493584131b96450407694bc9b974bec734539da792227cb18947f261e19f4a43939d11394f0637886eb0d721ad490154f384865232a88d30f0cfa1a5c3c7951129e64f046e591090de2521c7e08f2329f63c5c232845b203e1d2c88288652529372ea7992bea8ef51fc10b82150422227c44288a52c62512c987867d0d2e4fcc44c93c9113a21c42d4939d1cd6156c443887f11024b6c83f91072a164bec1278f19112e4e4c071809728ee372c76792e29b974f24acd9335067a0d5c1a28dcb2a813b3e7358899114a441c1a28357119a1ecc767889d0b5221c490d846f0c724d247bc911923a61f1c3e58f17238d3b3e44b8097054a3b3c78c810724ee225c09a80f11d76031c064932d27123c3a767c897054a025c4529107245e0a24aa083852bae372488f5541912e4cb4aa088aea38f199488587050e0649629c4d3890622575aa3fd47f0f5a22943d087b32a1e2262aeac89d0b6e11b431b8f5aa8d31fcc740500983024f24804889d10e24f24a3488cd2baa1a6c34f948b27023f7a804c897012e402446695d5039a522c79d91c729e1402644e887111364cd431b852708ce420488b94b90bf2528a7efc525269157560c095992b360cf4076839329a657549e7c15b00e60592a34c89d113651a49e74e238412082c83f5335913618dc944c871251157c644288a4a8ff4f2444f963127e6228444c889d27fe2214452947f297216a42da948b2bfe0604acc959b1cd60cf4076839329a657c40b2547f913a4ffca3f8885114a4b6c440887f110e21c444c93351ba6376c73794230a4a388ca7c80ef28f64d247218897012e0a94ae78fdf01de227443886230c3e12a4304900921023b3c39b95b49fbf3f7c04b81cd1e764e2cb124fdfab32566c19e88151fbe3a1c22e81810726534c0b2815b06ee3bfa7efc77b1fbe03bc3bd8eb11d9e468c4318e5d261a4c7c9a64fdf9fbe12da99ac89d27fe51fc44288a525b6221c3bd948b2bfe5664871959b1cd60fec8f9833d20ee4cd477495cf27223a1c22e80ed0726534c0c0958502c94e4644e8ee9291621c425b93911f6638a428f846f28f6225c90b82a529d93ecea21921129ce13a47058e13112e44641528fb29dff49b483f4fdf88021afc7ef531f89d641aa758ceb109da13ac458906b10b24c32adad1a3261a218c72e54ed81963ece7528ebaab9f090c147922e9dd3025c9bd95d0a66b188c076839329a64e4c0ad8073266951fe2ac855b2bfd4fceb18889f156222645138ef327e65404a3f848709123f04aff8ee9299a2272774c48709123f04aff8615167e1844245848312723a647744eb188ba1dec9088e4709ca139c75850498956510c8244ee9912e22841528bdd2642463c7749503161a45c4a3793c91f82388c2ac88851a0e229496d8e6f1bb628f462b877b144e423466d889d1626573c43894f928461494590928d119a19d4840911d24fa412c79c84670b862d2ca4a8fb3217239a4a768c2d15fe51c46dd95b509de3bb45a3931f09563bfc82f8e87279a2f449728be9208e54148bc94a7184e46048c28c39189e3b5474894c7263a312c61a8c21182e090c9f8815b21c951feb1893c928fe227c44c944b261e19f434b877b113a21c49ff96291ba60feca9480ed2c1a16e445283930c16384479a921eac1b512c3bd80ed113a21c433e86972c1a1eb479a88a4ac1b566c3ee87d32c1a1dec44e8871289619f434b959b0fba2214304833d242e22949df95eeac1b221419e8e1d1c2257bc452521fab361f743e9833d1c3a487c16b55ef9cd20e4c8a082d6a8ff51fc44f8885114a3cd444c5513aa26332a9dfc89d08b2119c2598e13223151fe44f947f0c1658c49e493bf2b36205419e959921c6221c44288a525b622044a388a111322274ae7938107f647cc076839329a644ac16b95ef10e2518c23784bd0ea21fd43a5960d28f557bea408896a8ff58c49e4889f277e566cacc947f2bde388c40a833d110a2294440894710fe227443894230a4a03bca3d8e431cbe227429288711bae220443f877b08ba4d14a0f961729d9397e767839323460b5c43187f51cba397c2008fed2255397e3bd8f171cd2116470886bf0e6557bea3f93c9113e4efcacd833d2c6256648718885114a4b6c4a388a10ef6226444e95cf27fe23341ab83451cca39ac1fd9345225612b474380ed0726534c16b82c5058e4e4c78c815b291205946d78dc9030655344578ea50c720a7c44b90a901aa3aea9a4c89d08de4d22b0bc4672c2d51feb1893c9113e4efcacd8815067a56648718885114a220443f8899278e188c30f860920d603b41c994d305ae51fc7118dd3110221fc835877b113a21c4292962928f6420439e87f5286622c427695eea8ff229416382c521c6566c1c9877b113a4ffc7328e6b1cc6056c0b28e8700ea1b0488155ef8e1243e29dfc89f2c621a6c34f93bf270222729dfc8a12792227cb1895cf068a0d5c46688851102251c43f93bf2bde51fc9e4889f2c621a7c34d888510fe22040e695cf277e3994af788a1068a0d5c46688a5128e187c3048e5ea8ff226434f869b1cca03b47118e6f039a2294450889d10e2) (ReplayFast.packedGroup 6 0x18e46f54e3ba60651da8e8d1d11139388e8a093349bdf55042928f0ca587225c31c92c2a66b227c44288a49d471c3c38988710cfa53e2a47c95d291d38265ff94a69b9f147c3f2952aa85f50bc44b5493944e225c51d949325ee54468a9908f267d3e1699f91571f093d768418bc69f0b423c8a95477a8ee227c1e18f84a8ef51dc7ae94b91136544441d889d0a4e2264aaf889f0b7215547c282511b9e226444d9511107651dc7ae8e09113a557c44f85b50aaa3e1444382510c6e497429387a1204a1c3c43895231d464cd4a6c873b1bde228488b8e230c16384c8954dcfa91203b41c988751b9e370c9d78e3b0fb60d744088361067a3b6ca5e8313075550b6a16889aa5f319a43634f5daa22226c41d889d113e18dc2aa8f5d114a149c92f889925f221c493d8f5b08ce390c73487b329d60e4caeb52f9a8ee544444f889b1076227431b92f89ebb1eb47ae52f9913a149c4388f5b0e765132721c89b113a149c92e90811c8644727aec89d10da226c2938f5d25f24974721ce0d1c855446a8883c320bd4b969399565a5fe4222711c1bf1c460a4cab2505faa220ae4a3b951104a222643888f7f05ca569aa83c6f52a0d53b614994e29e77522c79d8e6f215138a698c95d2aa2351dc38888a4a94b37747f15477a8ee226419d94a4a8ef557ca3b52618cee5342a52d4a505722294442889ea94b52948a088a4a94b450444c94a5113a49842dc889eab6f22845ee90912b6d4096a4590249e133c24a8852b383a24aca7d9c30d28d938fe0c08e3e9c871f6c72192171cd156ae44b8a3d2b5556163a289530e85486644e86370b524862a17c78f2c1d57368d88f1aa283557c8a04d779aee57348a551f18c7a153c8f89405285d4e4620f91f2a69b39749c0552d9bbe54b294dd29b20954c7e04b938eabe7226c31e95f2a0a34f345f4525797fe495a90cc89d0a36179490c4eb19d62226a751c89d113618dc29395d510e247c47518de920a1397644d86370aa6106c751525ba3e2496aa3fc9351f1557f622c95fcab572c4c44e8aff15862ac45138ef322be56ac44d4fd794a63f5c52855abab564564a3f51a397ba22845e88be521225692758d1f11cca107c31b8ea29dff421473456258cc64cf29c5c5a92462171a828d1d527024142781c5271c853d867b08f02a623149caa05009a152535c8045539aa724c42adac89f0b5218dc83252199f1624d490c536fa6de3b5a787c0a104f537ae44b846f0f1e37ac82153898ef60fec9a2532d88b6119c8824f71a41a24547b851c785f60bc489051d3a5fa3b0a7bcc915216d4b8e0df938ea8ff454c94d92ff28fe294c528904b01a239e4a974ecf8f52550a94ac6231de9407e778915ea9f72ffca815141a8ee226415c91409b97056c8de815b02b24bf47318f191b95450619d82e729f94f0612195118516538a7b8c2431ee146060df95f505164602986c89b0d46400c369930c9b9743fc17b8f7ea81f56948a9905ca6770e9499d547d8f5616d427e851728f93d5e44b84210c863d5aaa0c8710cfa51326e4cc3b189d4fd66608c3b27e94cfe57f8b132a69441e4979102a90b52140b692eca35715648d58edcac5317242e353ff890e4ffa9cec2b92b4e0e4c1729126a79f0ae4a87547f956222648a9953524e642268448ad6a61b14849f75009854a57c678c9070a303082cab252b3849a4aca776ce691e2e44126d6d4b91b5954a62448dd12a51589e3b99626a16342c444b4f238f6216bc7915175a2ea3bb2a37d46f1dd945de8ba91769df351bc8bb4f619ec23be2a53d4a72301573ea538c26aa07529c6124e9d9d3a540a8c7d18f2a0551c65a69470aa032b8ca804e459c8a228a7dccfb9112d570eae188a4a9cb3a64a724dc58ab63712ae9d5d3113d4c3e2d9889eaa871c3caa153d59ba64f52929c48b24a55346a6888a0a887379ca2153eba7d6225a899cdd122654eae6aa93aaa7e70adc085832f25794e863d393a09e670cfc79955d1aba2227a904d209114539f63bb8e7ca3f747ec44f52b785764ada82cc69920b14c2e985889aac6316d43d3852523b13b2e83b8eca9d9341dc7644dbf9b3236faa3bc89f28ee12249e4889f2c6251dc44e887127e619f4987848729f14fce9f9889f2c6251dcae795f1113222844a392db090e3f0480455cf913a21c49e4889f2c6251dcae7867d261e121ca7c55cf913a227cb1894770b524fcc43893c9110e3a64af888a1128e4b6c30895cf090e3f04aff8ddb0a4a508ca7c9081223a170439b85bf261957fe7e095fea8ef4fcc9e4889f2c6257c4a3b8899030251fca2580ed07264f3c9ce867d0d2e2274b1488711cd64e4caeb91072a66450c91b86f12865441e44f947f128e22749e4963127e651dc9ce8885110e4b6cb148dc51ba637449bc8897012e39ac43895f1289622640768dc3220e0e4c0c0867d0d2e0b64aeb833d2b364cfc0ac8f1904fa447c1448dcf1b925504a0090770262503c744533faa660e4c0769371275e4bec78c933f020e432c74987d49b8b226c20f86372479370e6e18dc5297958a6987867d2c522272ac4cc211876313c8a79588a73b227ca3f95f127e6221c44e950b296a225aa3bd47f0cfa58c434b889f28ee21fc440939d228648dc37886ef1b954e769e4889f2c624fcca3f9477110e21fc44092db273a544444b8885114a))) (q (q (ReplayFast.packedGroup 6 0x48e2a40c677270157fe78695fe9b5336a416c4f3b8cfe1b5485f51d99d4a4762ac4cf19299d3a3e3c58e8e9b873e448c1504f844e08b48275407ab3e501a742c18f1d0952660d5822704493a3e9658e14aaff47e413c5485a51e5154734504fa09e52129c5c45b27153fee33f8ffaa34756948d1957f1d1e54bc8a950a38c6241aa862c597218948967078584ac4b1e94b124dcf9b9e22144524ea390a63e5a6e7c8871b9d56663a89598a8d7567ca8e4dcf910a0afc6e7947903aa51441a7832d06554ace43892fa9b9f2004405834f03aa373c44b92b31dbe514415282770142027c74c854b009a51ac75192b31b9e225ca28923903aa0a9413b8e9929c64abc44e82a5009a4892751d20b1d46227431394510a9621c440394d90fa6147c851906529725852851ce931d4a174498287431e2e0ffc8514edf8cfe19f4a014ea3913a189c4038ea307f2430c07783931dbd3a8e43887130e1e3a8ca4c94f8a44b21c4313887f100e22049c194ef0fba526633f9498a567373c44b945103aa51ac95991c1299d373e44282bf1b9d55c61178fbc9f6b3c5c7da8e689db71e1c7c14dcf83aa51441a7832d065651e46e755a9913a4e049a44dcb9f7e450c14050578906189c7ba9056a98b4bcc73250578c4e415a92bd5af24ad37be7ee81671d0e517aa39c14f1ccd4cc6947945527b152ce0218fbcab331d3478b84032b3151aea35888511494da68a182a526d1441e7cb8f17220d4afe78692be9c47044c711546b83aa0f04a3551d99d2615c475a50cda19a476407782dea09f05dc0b98e66a8d70e4c15f8885069e23ec195811328d6056ca3c90b6a3c705648f15181a52e4154ad64f3587fe44ac7019308a70747b47f48459270556667e9900aa73b445c88d894b11393fe60ad8ff8a473075491c4dcf87260afc2418627078242dc44e86391b9d53f61fc912a9b9f52e4ae84e3ba97241928edd1db1cd142be83b804d215d550633f867d1d594fc619a9066a52f4574ad692972a013a5631c8e94ac6b58d466454cf854a533aa35c19f28d6388e0888e62a8a30f0c44288a4a2f72f6c450917f22f62fc45f9945117d21be49e5935728bb2ccca3854c18bea50dca60562990be140cb14945c9d9b57442de91d0a66b1f744a187d8a8ef51dc1e193349fbf22744388fdea8ef51dc19d8898a4af4f2c9a88be924ad46768ce8ecca8ef4cd49e4889f113251dc44e8e2304a24fc4388870d0e1e1c4caa083550f4221c471d81cd29ca373c15294d520e2027cb0a939302b253f49ce90a89c774fc4aaf94772a820d543d08357068a30b49e4889f1c461c3c389870d18ae25748468899251a2ac471d8a271de64574ad6889d16264c848c78b0d164249f47739171266a094466d95992b363ccc84881bf110221fc79a8bc72302413ca599177182e4abc99888710f421c3c3898edd27923a8ca6694732a5237bc9f0533197ba45fc7c89183167e56bc9e58be917fe540c61c8c4f1daa3a443dd87c10f7e51ec80e852708ba4cc457f8b0729894e763f4924f0fb9373e43887a1112e18e4b07873929f21f4c3ee8df11b9d55067118711113251dc44e933527922284aa086a71d464e746e594d52a16225aaa0c8a12792227c711870f2abe1c4c76e871127e22264a3b8e3b266a0944440887f2a8256a4acd88131db62264a3b8e3b2792227c99a8e2327e21c44aa08483112e53546e5939c9db73b6ca6a8dcb27393b6e4ae889d112e3b6c31c846f0f1e16d4ab890b125964b244348e1b244a1d02ad4c8990f663dfc17295a6aa8321fc44088a10e261c3c44e8ea32a8253bca9c8f350f4221c433e8dd32a52147c7f491cf1bde119c22c91091dda1e142f78f829bdf37bca778fa71bd23fa422c912b09661ddc7af4e399bbe14249c555398f4254e29f8c89928ee4a345588e3b144e3bcc8ae95ad113a2c4c990918f161a2c8493e8ee722e24cd471182512abe336c9e4889f19464fc40e68e390eda315cad494d301da0b146e18b3f2b5e45d4ac4835729ca42343898f3b178e46048488f3329024f2c60b917d209e225cae48f910c7236ec5848c2d2a16460cae98ed717ba4e3457f8bcf298a411c76a95032c0e313a79dc89d10e21a7c79d948b27025412ac4c8a10d4e3a8a79ac89d10e2122498c86150c2253e4292873b21014fc6a3b93f106aa0d5c1a293c9113e4cd4aaf8e23109a341c6518899251a2ac471d8a271de64574ad6889d16264c848c78b0d164249f4773917104a2336c84881bf29ca543c79980ed1e6a52f4acd8b3f2b5e45d4ac48251037e539444c95d30c721c34a408896ab132bfc4438c572902225cae486391b76456476b93cd22fa42344ae870f0e2621c476e888110fe30b4a858bdd17d22ffca539183271a56241c9825111321dec3628815298e4f1caa684ad095e52e4743871f2592564c3fa921eab132f1c8c0904f179e305c8a995b72a0656fcac4521f8bf63a02a63c89901da0e4c86981f9006648bca638f68a7e34f2444f93352abe388c128889d113222849f895a92a1e0e4c07687b3058e0b1438787131d4621c433e94cd1dba37aca94921f2152119cafb53bfa1521744afb560da2864ff2afbd5f727f9439620084db095d4e262449388a98f056ca6353f18e1a388aa63cd7b02c954167ef8896a0bf120cae94edb8e261c3c7868deb912e) (ReplayFast.packedGroup 6 0x22840df961c9b6336c46b68e62a7634ec444d54c388ae530ab39cd95251e55dc99752bd865a4af2b38c87310d6448ab37c29b007246dab36c32d069e0caab35c32d2abe0caab34c4052185581626c87532c09599e439886f224559966f28de11bce21c47da56638e221c54a8e4f2b8b5e1ec4795534187264d02718ce3123b9598644b914308de4faa78ec55511364fc42a58898aca30b24b284e1f9c3e38942e355c79cca39649c84d73872235ccae38f4701d2399aae3c1a52b8d38360728d5b2b3e0e4c9b84e95912e1e3c74a51b3a3662262a14cd651ace22840e08f0503560d24a14511da23a38348404f8b9f163c7488b4f4b81de03b47a55233857248cc16f565fa11e2272789c89b082a162c789532da4623c5c9968e689f9f3f3c45050e38f5e438a6d5c8a11136063c6d54fcd88de21c47e6565d91424de47e09656aa3f4a3ca8f932eacb7221c44f4dab91360d5c02682ad1f7a3c146d58da521b5596613d91431b81595e417900310213e4e19d833d1f262262b2ad2231e41594619a9650aca7227444d8f5b08ce21c4293927b24ba39a48e786750fbd59460e092d8ac9f0724a63564d85a63c62b25c89d0a4a508c2e0911ca4d322843789268a5d74bac7335649913620c475f564787ea104c74456459b9e4fc444c526f9cb249bab21c1bf1e3d3fb61e081d51fd93b3e3518ece9ef322947bc9014ab230ae47338fff2b214be63bd8405104a4be2b20d41d2a2558fe33286c6ac7b18dc7d8563b90e22272a09d12b1c22504ab1ccdcf11313fb61218fec9e5b226c21088371e59435e0e490d69c6352ac25a549582164af2a9ecef32a794bbe977949511315416a2d88fb2a095476a8e88a49c7b38f47188ed09fd749cc44e4fab890611643bd84d929c3101431384b6ac67225c242878b1ef53a7674e8ad7231e4c845588aaf11e22b626ddc89b113205342d24ec7a9563b1aaccd599113143362a290ccac5316acb144d779aee3eea867cdd3219d415e82b88989e6b3cd444c5107a20e228a6c0cd81112d410e76e90429dc73b8c6dd529d9c464a72aaccee32ab1468e8d188a0a8d751ac4524e299c52227ab0ad615114938e66f38e38a3e347c444b530d8da24c32774ce991dd154a66ea95289d4f376c75354a18f1252829bccdd126f147ce6e891f29be70afc3d98831295d42ae31390aa9b7b20bc6de4e959d2a225a9c8c55327214a5694a889ea7e307049f852278e26489a7b8cf7111494cee99d88a4abfb57f445150f5a1ea2282b1bc887113d438e38790e2a6eb4dd444e547f913a51fc88e55ef9d4a57ba79dd1431e7549460eb9250a98317e4a6053ff8e264ffa89dd2af22753a867508c40a52f4a5caf25377a6ee22829b9c3c103924f02b17cd611aba4cba949cd671ac64cba6f5cdeb1cc944862a1902ca36700e48d94d7b9af6360cac94f6fa39e39a433a8f6ea0db03b48365553806e554a836c33b20d93ea67d488a29e3b52e478e884b22414a9643892a4aaa708b48ee514d9cee42b2ad0c85710b622c2a9ed53d2b41587678290c191423cfc46690c0ac572294acf920c9b030a946c052f1857e482a84ed09d2415584644c8821080a3dda8f3cedd1cca522ca0291e6a25b44b4b088ec89d4f2264753882125e13a7e6f28e9eac4316848055155851a0a14a0054a1a2861e3c80094a0ab230694aeb4ea198864df4750542b9bca3784418942a9d3f225c8038e6908ca3a7a808c897083612448084f6b82162262a65c8a3034e46e27d4c19d221d500e45081d528054ca644c862d2651500e1a79402a5e313fc9784d89912e0a940268d88a667228c1cc8265266547ce34f8edd23e54de6450882f26f148d645183970486443a82fd05f113d465e44d8ea51d262264a3b9609a3b248b647690daab471ecc15f882f25c13ebe438846727f94e6e31184af0962100422b91cea1df22841aa804d21de509a8c0d1812bc94c1e44c86270a7e4c1a785d451113d39b6782904f00f2564ab0fd12b096a12bc74392af221d5686561889b11322abc84f95a09f471ec44188fa29ff71d147fd8742a5373e1494d91529e63399c0d18f309da7469c76955599b763b5a9decc4d26393f363c58f289af335e47e64d9980f23664ac94d919b2236626c5c32f1e0140166c99004a19f148c92d54ff825e04b485f4dbd91424f2475990bf21df2404864534f91464d3c8774d99914636649a78dbca30345ac44d8ac5159a4602945cb07113a2c8c93e5311906e4c426decd991b2243ba8cfc58f029e226a9cfce9904ed4ea68a1878b04f9360644b8e632152011c6c44d7d9afa360413b5043a006410a6ddcef322d62b34ad68dba9fdb0a3c98f5617914a0e4c15c90b6a27f44fc73455439cb2550aa0fce6f263135de8a48d76aa6b2c54a9a5513aa26332272fc073267151ce15482a128014a7673191ad28cd4cbe56b8ad9265e226484f889b253a51caaf7cf39098642e29dbc623073e01e49e38627276d42ae44c93c701da42aa86bc28b21ad57de4508697105e487a71fce3f113153a633e94e8a43f228433e878f2211413619c904ca29707549294fbb9de645ac56695ad22be3eec6dd8aff1626452aaa6cd5d1abe3584837520fa2860a9490754c7a3de0cd419552499c364922a82c0eb06160b6a99cc0ed2671581e202900aa08f4abca7155c98782)) (q (ReplayFast.packedGroup 6 0x45ac8c095e52d8a14fc31095c7090e56d444e55c7a3f62f1c450869720be22944439391106a5bf4ae38e6f2b9a3f04a5755c7a0be229444391fb178e1a5c9c888352b8e19dc9b38fc1295d579e31184832bce18f4ae888a10b6216bc72c95c70cee5342af3c8a1114a3bc451d95e720b257dc2d885af0c26521c33b888710424d9cb2e55f78906188c7788a3b2bee57429b3c80b26e64d9c93788a2abef1314afb56fd967e3a6404b889714763bc48b5918f113a2c4cb7e85a90c7251bcad7927d23024f0caf24fc7835259aaa73c77b1132584420294e6ab9b07241e095cca6cf09440e483c126ce53b2b84c483112d417e442889ead8745c4b615705ab5e51bab61d6c328dd409e41a9026a3f722748fd8b3f1df147ee8fd8ab12642463cb8295e51de228f4af386431dce45c4585905f15fd47ee8fd9709231e3a748b58ac51de228f444f8fc70a7e120c31e862720ca22742da85b72d8e129482151338d4e44ca9d8d3b111355c2e778916aa26710748995709967e5bf477c5495859252528fdc8a1113e2cfc77c8fc71dce5c1444e917116162bfc44288a523f6227c31c905ea3f7225c51e94b51de257948fd91809f8f227c8c78e9d264245ac5628ab11de228f451d8fc7114a221ca5a5707913a2c4c847969aa89311bc4389448a0f7068c83d57059dce2c348b8527d961a2c8493e536da6da4ba29f4c41527d15c0e754827aae03227cb7fc63920bd5bf6589889d1dce45cc8b8908f15fe2c2ab7dc8a30486532a7b5cdcf1ed554460d4901c9e5b226c2a7889b0c7a3cb289cc0f5227145268a49510adf33ce44399584adef1deca095447a88e2262b7ac1d5293d5bce3a98e0b2b094f7618692baa1ef22847a788b1105643da7d1d4792cd54cf6351933caa2b37d4a8a50cfa19e03bc7d14eb39d664f2444d90db11da4f72b04c89b1d4a3a4cb0455dd837e5772b78c32f23de0caab77d1430ed65b9e14981c904f55ab60868d6f2d5958e69059638a49b5a2c92650059146069c1219004aa6b0b1c99b5511aa2254d27d1c52310623e8c3ef82b92dcd5bb60e48f1aadd7378c6ee94329cbf35646a8959f1cbd421e6ca95d9210e412ab74cd8f1b0e426ab73c30d05bd426644d88371d61362e15f88992282362c78a94c69da73b4c84c53eda7da226a96ec897280a4b727dbc70f1f6d520e80e9483255e0a02b72c4932d455b8e49d9064ad175a2c884510588b6179c3a99104adc3101470856dfa51a226a746d5b71d1a5692b6ece9301ea548c44e537ba6f6227280cc88110fe406277bc71b1149539e311845d29cd5786ad295e129923bda98fc293263d5b6eb1794552af1532e451829b29953ea64518fa92b3d5b667d08f60a52f356494b56d782b6567c94bc19f1ed140b63d0902cabb7576c94b4fc5914601d47e256d584c20974a0056d383920f0419550f38d661aec879511585a6549a74dce9b082a1612a1ed43d127e4452b68ca5314a2365427492dead9f17d444e56cd84a21c4485b522da45a3ad2930c2f124c15b2e5ee88a1212245fab00c1a31ccd498617990bea823131c2648fda9f530a6c7d456c9ad922ac4313889ead935b24311889ead934a5cb6495e728223bcc513849f094e2284b63889ca0872284821900324c1504694b8ef3144e5044452889f1de228ecb00890d110e3e1ab00c89f28a24a5c7788a3b054a3bcc5139411114a227cb0092971de228ec1528ef3144e075c443907eac035804acf81d1110e41fab00d2971de6289ca0888a52d9222649e396012c295b26313889ead8f108432196b89f0f0a4c0df949ead1f2284152968ea86b030ca1a4db59142500c0ea82a5009a36d47c356c591362b0c84f96aaad874a2cad756c183ea07c416c555589165552851c89d28fe18ec851553daa7a4562b5fce9320e63f6a8a6d14d1d414c2644c83f926114d2e33e934aa387228c12591c2a3c70b3c8f155b1828a039cad8557f851e55fa8bec3930572448a8bcd17922fa53245f456bd8a4256a2b3fc6970cfa438cb3f56bba7fe57fa9f6c83727d9457e779915ea2c3458488156b988de1e3c26b56b78c46117442f8e38a2c306a48b055f1a9aa57c2923c8a10d2e491ab5ac2431f015ace57f8b07167e22745898b1d1dae55e459956b18cfe4cd2b57cfe927355ab68d6907eab673654aec95b320955aae56695acad534bf4149957ead4f2cfcad756a585aa33227a4c8a10f1e3d2495f56a3913e18f47d856a1910a2292b4fc7d712c61f52b4ec89f0c7257427c5c64308de3e2ab4dcb21166d581e4109606ad335764abc56978f4220c43ed52258a7e48929d8c83527615a5628e882d0b221612a8fd4552a3d5a4e22e84b6a8ef06a4a3b5675958a226c44c8ab12ce94fde41893f6ad23473c99a4d719e2e35c473454c38c46530ab47c8a1035a509ab34d66911315a3644288a4ad1737ec87b4e8f912e18e42378e8ead1339a491884670bc13fd625184a11fe9386e44e863908de386ab43c51f0fce1e843eb5685913603d41aa8eb4ad0715dc2b9947aa5d722843c79236a9672284782835529664baab40cf0503563ab2b3fc8712cfb4ffca7c560588b25812b3dd3c92a813ea6451807b072e3ea285ac89709be1e1c85a56798c7a54b29d0c5592741485690a8896acef52acb0f53dda7924f72b3ad28d1f7535b641894daac3b) (q (ReplayFast.packedGroup 6 0x228c0d3839121d6364cb6a57299f921d02a62d58f2bf547a644c91e929895c666fb9718a18f37e46fa90c6ae4f28f42628a3aa35715649ff8f0d235546b673b9016a61722642858f36a7e74fcc98591acae4b221445257238e0a205441387eb1cfd5c8642f87a10a1620742e385e71f3146766f4919caa075794a8156938ef65a4aa8bcfc32a2d53866648ccb2c6a53843fa92a29b37366c75a54e1aa263e7422b84e729c1545ea8b9334ae3f174c2e8944caa2f41dc9e486d710564764a8b87d6a1932f3c76a95e52191543e0ee950eae3b37dc6fa9692a98713a4a61519d9bea4672b8dc2c71e015c666fa84b4ae2f1724b8b50eb9146069c1c890eaa33b467476357178b9648c4339944ca21f228c0d38391221d5c5617e830324595c4e31d86312ae55c467ff941aa08b374c6ea9044ae1f39a478b961aabf3228c60b908d184257e2a0ed41d1f3a13b4a89570da12253ea821d0cf11615b1e57f9416a7870e9c1d288aea4fb069c1034ea39d46228a937c27518ad57de6ca932ea6cf5c1c57f928aad27188cb49559d914a09dc8e0959d2a393f6e83b8fdaa8cb2294acf8f70acdb0afcb3653759cca3b74a114e0b8956382c9ba51b9a372228a897c53f225d4016451839105164012952c78f254938de4508e3722624932879c51f0ff21f7a9bbcbd120b935ce15f832f029235ca6d0c1cf02264af271bce371141534e19794d29b47368c6d090d0a81718e4a0552699b9e494444c52b5a2b2561c6ca9088a9330d5402682a529313ec67d8889ea23744649ba960922355bbe0e494ecab9b0cd4b69550daa1a424445050ed9c125324a535401914650048aa825f21d94c8e04d9322ad8b3bccb628ab0adcb0a4cb7256c995865b227a4d51f2b0d43266278c392a0753eca8194c9a9922f92756cead120a432283dc22720f54e6644b80a1273153468358e80a95b03bc285839129595a3e4508d5b1ab249b4b47541b856e52daa80c7b305725332779cef32b5a5404a0d915ea263450c898890d04f548b6916889aadab5b548dd4e378f12493272cc5550a963962a57c7e7239e3c5c22d91009cb34c0c44d4f999cd2473c7cc56e5806a47727e7c8971142226c6c48fcea82f57ec9048ed6a3730a3c8dc4e3f912e28ec97b9150ae1356b482a8ef0a0b3561c82a9158a203228c42f91009fb701347ed4fb18c4e3ec2af9c89b0aa657ca822d3190c4e4112867ce810eb61d5c7344e238782388ca3c809f04ed571e8af9586aa0f541c91852099626561a840c89d0c6e4202b51c2df11f60b6a995d4a91b524caa82fc1cd05261a94a715543aa863992b7ec8872df93bc677895ad2a02506c80f56fdadfa417c45294b5112e5a8c5628ac324122274ae385a90b7a5122904d6a3158a417c45296fd296a225c44c853f113a16a494a56a3a0be2294b7e94b514765c2c56696a3241256b4a80928d219d4826b519209167e417c45296fd296a28ecb85915b22e251bcad7935f20b2417c45296fd296a225c44e86390b521884b8495d0a0b322645589058a19f2abc80f5059a51a407cac755c7a0be2294b7e94b5112e227431c85a928a206fc8fd8bc724a257447748491091e571c78d8e6f2bfd5a8e82f88a52dfa52d444b889b113a16a42aa9294ad935c2c56695012d8a2ac480f5209a0be2294b7e94b514765c2c6bb920920be2294b7e94b514765c2c6bb889723f62f1c5628ac32d92120cb7d930321c65a8c98b9486a4132b34ad69501203e2abc558928d2d895b7e8ae958f1562427cb6f8aaea91f19a442f948f24115b0eb7f8a3ca2df45bcb615705a2b635dc8b897072e095bf644382932dfa22848fd8bc720be2294a289059113200e444e85a92b8e4ffc86781c9066a09e46b78e3ea19f21c433e88992896438c19d93030726226c84c87b1219d571e14988a300f63b0c0ee9234a0b3227482c8617110e5bf445091fb178e417c45295c70922123c41788210d2e3f04a0b8810ab8f571c59f8a3d2e16456c6bb917128de5c1cad754178392542ca0b5059ab8e2cfc82c86210a7e56d444e5059958a3b9c8c0917128de5c1cad75417a82e228a829d70b20a5540e6009502ab9f3004ae754a79802529a8bccbff2b9d4f369e69178abcb4f345f553cba79645e2a38cb3528e13b5e59a8ed69d3b3a7458551819d3a2c32773ce9d1dcd463e8c78b0a9aef463c586515ba31e3b9a977d2ef22b545669779158a2bb4bbc5844ef39de645728b5cef322d53bc6778915c9d373a6c44b566d838259b295ec2b725793ac62db85b51d613b8e7718d769ff756147fd533d8f5e4cf2759c8311d6550f6a1e889aa63f06fc98f5115821a4452b5fc0f52d7d579e443889ea2fb45f44525661854a59827c9c32d1f2554a66e995289d4f22144525139820e44e2882c46722094a5e6aa92969c1b354c70650e38d36438a9bccdd326f147ce6ea91f29baf375c75356258e1e58929c8c6992721489e2d69226ab8f571cb7e88a120be47ec5e395e72302579482c96e50b6216bca438e591142416421088a5110e20d4a578e3729a152bea5781c9282e3d2445156e5abce4604af2853f11424164310863d114a3ec4b72848f0d2e20d4ae688a1106a1a5c210863d0526514440581c92dde505c13c92b524d24ddc87988a304a219c435b8f4928ca480aae6cfc1295d571e44b8a3d1de2) (ReplayFast.packedGroup 6 0x364e0d383911b2541d683a88a3113a18e444b888727820a2c12181cd037e0714875972920ea228c443889d0c72225c9e081cb038a2214b1557299142090c3d982c70572548c854851f0ba2250c13e882f0cfa450cb4597289b3f0c34b515629a0a25c3283ac57520ea58a444e86391b3e225c9ff88a1020e0424af381bf1e32562498f8e711bd24e548ce4d9f913a18e444b9629114242445ee908d1946520c66d8bc7185a15d45628ee72e4e5c2c5669709230245c444c8aaf203e22144438d0718ae3e1c0df8a272782305c59f8ef922fe3e448c1938d2ce64d7cad7949129f630e46278ed526a2424c655931d189630d4610936f2add58a683a8887113a18e444b9629020e367c3d982c50572548c85485d1128657c433e960c9b3f41d4b148109020e3c6444294a8ac53227431c889727fe18ec318888720ea520c44c854b2c521ecc6cf82c505725404854887f2b0958a62ba8ac52e4e2abc80f88990a96227431c889727fe18ec318888718ae423422e8ca32906336c5e38c2d1dce5c2c5669709230245c4311962904a2090c60b8b3f1df22214683882f0cfa4b54801887f0c225c1cad793cb1f22460c9c68fd10d9e1b647c38fad2e321d443a6906b1e2e48fc3f68e7e9fa319f443892fb105e22645ed94911fa249347d685050ea21d34835923f1d5d58a644c854b113a18e444b93ff0c7618c4443907508ba520c442887f25aa58a46d5946b1cd635ac7e095849cff165c73f56299ce207149ca94ed29c64abc8224eaf8b2e3abaa29cbcf2a0541d683a9453114242445ee889d0c72225c846845d1946520c66d8bc7185a15d45628ee72e4e5c2c5669709230245c43119077110a341c4438c571f0e0a941219629182e5c1c65b917722fe55747c8971923064e349bd5075a8a6228444e8639112e4ffc83a8575263e37a48ce93952d8239c4163888720114dee4428d070c7642346518c2d10fe4dec59f925724754c7e44b845d0c4606fc98f94e52aaa411e82384aca8a7227431c889727fe41d42ba907729aa19f4a298251049e3c6495993932a4e038c752907322723ad41b982e72d45549e071867d105e21c4b6b83932a4e5a8c74996dd2a6653acab08fc0a8a719f444e8871110e18e444b94530f660b1416382b9277e548aa29c89d110a41d431c889729aa52a6b6b951c9f033e0417694a8a6635b5cb0b565f982e30b4a4894fb187257e4ad28be5179e597ca3a558b83525caa83ad4831132152c83a87b3058a0b1c15c889d0c7218c431d93ff25aa225c443887f0c2242a4ac288a1037e0a947c395892a8a562aac2c8712a4619f480185d127fa40e48a1906b20e20944ac2558ba8ce52ac90250758aea2b14b938aaf203e2264846845d1946520c66d8bc7185a5c2c566970923023b9c311889d211e18e431d889720ea227431c889727fe18ec3188575158a5c9c557901f1132152c22e948319b62f1cb858acd2e123a94311888718ae562c1288243182e221443f86111a0e2cfc33e92d52566400c99886d91f0e514c7d697191cd21d443a6906b0a0a48fc86253318cfa4acc438882f194630b48468ac51dce46048b8970722ee56bc9e58f9123064e34847889920ee2f6ca488fd12d163eb499891fd113249347d69287102e41aa8fecf9d0ea2563c79291fd200941d64508bdd21225b04443888510fe184462b8f871a0e5c6459f8243049a093c5138c1720ea32dc9bd8eb72ce7563cb39915ca6f73e747f39104a0eb18e444b88a1054a06fc752907526ca03cc9bd5629914218e444b9075060643ba9bdcd8129655b0631c889727fe117444388852d81401665b8eb69fa321c48468c2d0d961e145f994fb1872313c76a9351212632ac98e8c4b186a3084ad28be5179e4dbcac7928f28aa42847e88e6910b217a43f88e80ab17226444e88870c72225c9ff845d110a5b061c991c12a3a056c0b092fd29c653b495796c1208a519c9ca8e7128d536ae1c996171efe058417696a2a06340bc91b555d914206fc8488bdd18ae328c5e38ea51d32120c92988971b122cfc60b955d054a56bc7c88ebb04f652448c1829129f64e3461c8c4f1daa4d4491d8cc9199640c4acb8dab0626562a95fc41d257d520e1e08887128e20040e49483200a4dec08588990a16188c22e8f6b11423b3c44e962927fe47a29bdc8a327824dea802d483021622644439479064e044c0e48885200a117444e863927fe225cb7794e3255e41149ca8e7128d5545e6fc8df52015520e44381c91016201c406887f110241dca419517066a525444e8639274221c444b937311465adc9ff96251cca500c2098f54a8072284a01834f0cfe47643e94f55a9de54e47f4932caa2f520c44381c9128e2264a8b86232746227431c889726e6228c22e8ecf2c523d52a8bc8a11b9e228c9e088970c7222727aad3ff1cc9520e0e4880b100e21fc44085751d4a41dc802966d057e4af4b3588a10352068c33e972b2906227431893ff299a4cd4a9188711cca387474985d108263d549fe91bb0f0a39d4a8b8e68a90759b4450900503924af415f966b03525cac33e81a708ba20044058807128e22042ba8ea50c4641dc44c889d0c624ffc99a952310e24e5470e8e930ba237a42098f171eaa4ff480587430b46450c3c287152ae6520a802c2bf065a4012b95c70f267940160e49004adab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51c1648243292a538c19982852786518488f5067a0ce4c2ca878885114a519ca9b857520ee4e6c44e946720ce543c4429537110e5abc0ec81db2c555abe4528639112e090c41794e3255e0a3c31d94ef10fe1844b57539b8f6620bc192831d110e220443f86112c1251ec7f4939aa0cf4c2ca87810b110a229412185751d4a41dc7c482bf065e3e7c44e8639112e419c1a593f31e4a54241d3922d1b0635fc8aa82eb21723d1ca3981172099419e98588852a1e579c45282bf28ce20bc33e832f20ce227431c88970c7618c4a9b869704860e4496985751d4a188c83b887f0c22202c9518ec5266a3a4c28f9619260a39d46b9506783aa419aa87d53728ce512ca3395370d2e221445282430aea41dca8787b32b460ae416282c7110e491c44e86392a46225c8cb8211299d465e44e8639112e20841628243034e0a2c8cb972921cd491e2ba930b28ce229415c87b320ee5824a91889caa1f2214452889d110e18e444b95372616543c9e05619905e39a4b0c9246a54737dc200968b034e450ca46961ea7371f843f1824305a20b4cabf939b255e4a8ca71958c9ab7356c6ac92fd1e114c2e44c854b2a6e2264311930b1042545a985d30b2a6e3fc4b088dd7220d3fc6985953711463fc444c8405240e5a4cb088f171d4a12ec83b8897012e032c75d91431f363ce498588a31eda229415f946729d23c9c38a8f7ea20f1224451877b26323c3433091069fe3228c3bd845d1132101431188530e223fc43308e1f1d4637e4b8e944709fe4c6270fc8990a0a387c8884eb5ab4a573a985d30b282a2292985c2431eda54dca33857520ee3cdc98580ef057e22147cf889d0c72225c443880b0516538c4398ea506420ca418d8eb523b23d1c1758ec49edb3db444c94672a6e188cb08854b1042545c6cd92bf0c22090ca9b839128ce2264410854b2b46188cab595172c221a5c2028ea520ee5c9c3bd92072d263c5c25d889729e6025c06591431f363ce4442911f10e65be49fe871d0d921b1ab93c2432a6e0e44a3388991042152cad186232ad65844a8b90ad1eda30b42ba8ac52e4e5c2c5669709282a341c88f930b1946315c60c908317b62b148c097071dce45c4b53917522fe3e448c1938d113a18ec1218391113220842a595a30c4610148058e2b1e6e03bc66d8aaf203e21fca708b3f2ce653ec61c8c4f1daa4d4491d8cb705da5a8a95fc8851149366e451877b1b362294b0886231132152c410951711461dec43f845d080a402c7158dd70d2e3a9483b92bf04a2510c9088f97220e539c42c866126325a4cb79877b0c4e3eac80096e0ade75bcc2748e611d763d3c8a19236a57f2264410854b2b465844311951711461dec6cd956b080a18449039693052612ec44b94e303960714a354d9b91461c447514f6d9eda22144524f6da8ce54dc44c85751eda373c4518899295a3cda7b6c6d30db622646eb854b10423db440888870c221ebcad1889920ee366c95f936f240d366e45182430516366c10a82110501366e752824329760a2c917889d1b0618e444b94e324da36746cd536f9f0e225ab39d0512ce64dbaa33d4670c722272a33d451110a229445095370aea3a9444b82a528ce07546be810b1f9e027c050909c9afb228444c8f371b9e52b445154679142221c44b82a5167e315c308887f110251444428d0717ba54dc6168575158a3b9cb93970b159a5c248c091711d4a41dc66d9467012e027c5138d7d251a523c44293d0a91f228c60b877b211a5c74a479207214e3b246518ab11c5a3f9c217901f225a4664ac78dbb26be39bc79195af24da3c5c8ba96cb2e2a530c7c88cb714a2460caac938d20a25c349a94dbba7125aea9e8c887114a090ca2888a1112e0a949e84d7d910e025c45082a50c22514444288a52a6e226490388a304864f42a33c887114254dc44288a528a2184444b82a520ee57bc7528ebb2172519c0df8d7ca98718c4451877b2986481c8538e691b7613cca5f97232e2535f66be8f4504ee3e5413d949b049a228c055921d221a4e2482454679d4a41dc4508897054a3aec44c81bf1f2a09ec45180ab240d5c56b8a9426a093228c22e86232bfe39bc7918f19209252aca335537aa6e22144525075854a5772a65cf3929d154dea289536ace759cca658a26aa6f2274a9b88a327fe41d4b5b845d0c72225c31d88870aea3a943119077274222149eb94d529063b3c41793191cca37a4209887f1eaa478c78c9047038a471aa41d075113a54dc45193d7110a341cb5b885f08ba18e444b908f110e520c66d862311423e1c8ce97210c225c628cec639112e22847c38a27037e535462b97270aea2b14558919d206a093c1268f19228a44349b25145985a228c8468c1717ba22848488ee72e162b34b84918122e22f1c946901f2b1e4d7c8bb917f1f22460c38a93db20964514a2e949129f630e46278ed51d2257e4ab78b1322ad471eacf91c7245a0bd41808f7ea08f53b48235035a9ca411a8abd1572c454f5eb5b845d0c4622642a593d72e4154de443889d0c72225c9e081bf1142072c0e281cd0c7618c483a94830c461e84417959b110a519440c88a10cfa20bc43887a12a6e53bc89e87b91f061ed481a8785206159de8f18f18acdf090c14581a7072259bcb3b91b69d0b0e9c1548e84a63f21c47c1867b0fba3aceb4f8e931d65) (ReplayFast.packedGroup 6 0x3e8cb2c97030cf65012811c1cd0cfa0a4c80192a928ad3e663d08813104e566a9c5c8a10cfa20bc7458fa329e644226f6cf91230949f619d927cad875b0c80f4e39910e38e46f68e8b11322074310850b0a9649043d0885f0a16188444e85a910e24e2c7cc8e1b296a225a71cce8b07863a2c4518243051e37b444c8621245e4a7c44e4ded91325bd4450854b281220bc96d902d1bda1a8c71c88a10c423a2c811929f113938e6451889d10be1e8444c881d0c42142c2a59241272a4e2c22a8e391f3153ce8a1878929e54aa63c49130adff51f473256f5913a5bd4b7f8896adeb227444383c50b525bd495494a103aa48e49348dcf049e427444c54a1878a2274b7a8887114219f42d492a91f46025c14981c923623c6c8988e6f28ae20bc8019108acab227443891f72ca95bd67458887078a228c14796f51142025c12192431f46528478f538b9bca4e2ab01c89d0b52580ab5cc41709b65ae29d4c28b04863b0c9d49642a86f07841124fa9ab4a5b448ac531da8a2221cafa541dac82139ca0e50939946341c4528c231876313c76a9351212632ac98e8fa918953fce8ac9622a6b315249ac4f499e92454a6e5c8971b963fca947d28f28aa50da888c1bf2b2e50647df9552a9934bb48ee4f0390623c0a8bcd1792992573a780ca5309de2942849c3c321253cc6b688f84a533071494c545b8726516c7984df59ab65192815cbdb11424144815529980720cec0cf9298a18f2f445f28e8ca8b70e4ca2d55199eba5462aebcb2b2d9e2ca26d5cd671aca405a6efcddd1bbe54326f3cde51bce5432a87cd5d1abe405a815d4fb1eba514a745c885114950dea1b932e9f5330b461a4f07914605647838fa8abdf47dcaf78e8aa4ff3b54683927eae3b4c54acd525382524252a05d40b112d488e1a582c92b994c2e9858b1ca53f16a477454ef905e53ba73dc61b0c62178c73d55cd82165732b69c2b928f20d2c19696d29f473e8c44e929f2446494cb8e902aa4a722747d1848709162284929950ea44754dc15c8fa3113a2214243848b253e52eca87971d113a3e8c4388ebb0b52488c8fb9537057222142448487253e188c6d5825122fa0ae47e082ed06e25a8c07793750d465cac84281a91cd2575c170833d218d40ae7d195370572227443885a90912121c2418897253e3aec31191f7244640ac12883731bea535419d8f191cde3c04ac593189beb3f0444c854b25aa4e54801972b210a06a47348df91bea4444a8b502b913a3e8c4388ebb0b52488c8fb867d105e54dc15c8489090e3f042418897110a122c74c929f08ba188c8389143054a40aca198f171cd23c342ac92d52c96149444c87df067639247268f81274d4446888833d2889494e0df9252ae3b4e847679318acbf535478c53a7a03a4e9c91b4fa39f4616a444e4fa39d76188cae8529fa53e122c4428e99114654dc76181c50396519294fcebb113a16a431195d09bf7473c9fb50bd914a21ac85e5537aa6e227424384891f8216a475d8dfb1bb614949ba889d0b52170ca3f4dfbaa6e37ec94f889d09125aeaa9bcebb113a16a4a9b54cba286532ab87d11d1cd14a7ea28929ea8cf57846105709959a5c228fbc89d10e247da94fd29f0b522272b01d25928fd386670c9602a53f221c6fd8ebb253e519cb87889d10e247dc9118f210d2e48dc8a188a3048654dc74c9070aa6f188cae8570f9d76228c0df970ea8cf2214452529f9146228475d81bf2e1d565665b90ad1f3a5652b87c62324a657426fdcdfb110a22926fdc6231bf616c475d84872ba137eea2888871bf62274a87882f11462214683845d182e315c5e38623185a542c438908d0cfa225c51e970b22b65c3c9f187af0d463b3c387972b158a387494f8ca3256606a4566950d1cd25c246fc8d7715b245c4a338e992a6e2f6c926914320e23e8c66d959b167e0cf477c917f1f22460c9c68b132e0e56bcb2f8b1d2b1e407ca9a95f1155d519e75d95d2ae1f221c6fd889d2a1e19f4438882f1d7653e46e98e28aa6f06fca5a82a52a8a5452a87c8a1037e16a4451845d1d76188c438950f0cf61c3c95995371d32120c44b94b5054a5514a8a91f72e1d54de75d95d2aa1f543c74c848309124c6444b93951cde0a94af88898aa1f3aecae94fa383920afc7d1502bad16073481595572a29387633e882f0fba3874762530ba2ba4154ac753a7839a555ab72c1bf045a5b92b36cf6b2cd937ee3118dfb0b62121c75d95d09bf737eca2893a69bf7221445253a7848622742d4828b110e3aec9d38e9909123b0c91790711f82073445091430cfa21c491b9523105e4cd46fd851f1c9a488c73453a7913a3aecae9532bada25692978c1d507824bc275dc60d28a23aeab6ac8a305165b526d4c8a307220cec0d3828b21d6364c0df8da91e0a4cac01b82069d77183c75d93a705724c2c128950f113a54dca338639112e228c9ff877b08ba3a9431190770cfa21c495986112e3a48447918e8b2bfe36ec79c8de91dd25a4c7cd53a7910a2292b49c0cb2d254c2e75d930b110a15d475290771efe0c0417d922c9d77519ca8788a32a6e184444e882f0cfa3a9483b863910e259fc44b8de92712025cb4980cb1d763e6c8a193a6aa1f4c2c2ba8ea520ee2214452950f0216419c1648f25113a18e444b95e7292a07640ed962aa92b0d2c4528e850296)) (q (ReplayFast.packedGroup 6 0x53ec8c19255271a3b548118f8d186a3084ad28be51dc62f3a9d8c83510e219f47e093f727624b826f0c89b2aa237147e05565a41251c2b1ad63521f1431e8638c20a1f33e74a0e951308b21ddc2585635ac6a5074a89906b0eee1bec3c290f8a0db41b4ab2571187260ae46cf56999e025a62b00c32d1b2a5764b009710a8b73654aec945aac7f3c84b1f8e68a5374a6c6f09148aacb2b0cab2889a9f973f2ca6853b1861a4a0277dcefb1142226c9d8931111394ec644d889f0aaa4ec444f888711463fcca288df4a763225c241863d1142225c9d8889b0a4640826fac8a51bea4f027f9c885113d3da65138f692b0d422657f8a272d8a2c1c58e90891bc637947f58ff2a1132bfcb628b07163a2b0c8af889b21124ad47714ff3a0963fca771cee32d32588a7b4d26522b24ad46f2904aaacb524cab29152a46b2bfc561889b2c465594771506d9fd6454a7c7ccad2031377e86395a522a6377c6f39356aa332f6c45095191d71595682591589df7228c450889b1df65954452889f1f1e069c836833b2a6a15541458fc5246a3da497e8e87237e568c36286c30c1618542564f8f913e595477d888729722264a2888a3113622847c781a705163f144528243106a14fc313839f216e584cb0a82c7058a3a648548db11ad2225c14091dd084218f48a190f51b96406a7c7c8a5073e090c7c48f8f0d2e37cc85b51c3883e4d62b2ac885113d39ee0d482e09df73bec44f8e7b114a228c1cf889b034e1554b2a889920da0cec94b971b051642a48e1889727263bd46b591d2acab3a64313963d113939ee442889ea3a735a48554efb9df622941e188a31df6229444f961302b6056444391d2ac27221c45288a3034e3b0c145824303963f14b094e0783923b0a77dc885113d4ef67c693bd26fa3bec77e4fc5914609147e24e43913a226c31b85551016390a702c4f31f854626a0b947522a24ee6aec952ea2932bfc8a9969922914b965898b1d113a51d49729416a15b42b493f56c5a2d65b128f2c2bd06aa479493693b8a5433b54a5891851f1a4e346559195197a335495056fd99b65bf2acad45324fd5b663d894cc9da7418c76996d8a0ab4154779516399b6458a954c293245d3f3638b8fccac270e44b095169a0c645a2afbd5872bee4162a79cac522a145a68b494f2a48b541c92256ab98423b5461a96aaa9db0714a7656ab9f1a408e6519022adeb221cb7a52a58cfa4a9282ad0552d554c6e6518c3522e63b5498d94b1195646547c6916518863d843af92e7a2ce50649734fa3a4aa3e4476a91852962462c9a896fca543459495054f3a2ce3d82829cef120aa414a811ccab263549fe8c19255271a49fab7ed16519a64a867b0916322cd4c6e651931b2542458c8b38f611f424db68ca93511ece32da8c9ccab263544de5ed88a122fe3d749e5516da2da44da8d3d1a719a1498e9319192a033498c6615351a6a2464a98dd351198545ce61d8c50a30f30e48c3515ba2b645ca8b8d15b22e145966839164a2d3341c8b451679a0e459a7c7cf8f263542ce74390b2a63f1ea498f54a9a95222929bacfc126e952bea5788a2a55b35449565407a80e2292991cd5726455b0eb61889e9d9b221444f563dac7a227ab5ad6b51149364e6c988a29d0b0efc7425499837e52629acc48926b144be897889aadc75b8c44f52efa2ba4bba88ac159222954a63539528a7f34b6c9fc5629ac5240aa8aecef322b9581eb038898adeb5bd444288a4a6d320bc97056f5913a16a4b7a846f0c725bec9b48e991d994da61e1889d2a1622842d4889d10e23f7c2378639052606fc917965904f61c5433d940526d15ae631c84832d715bd644b8293012e5bd480c803929aa0604a1a936d1aae093c0398ff9078602b405995f0a6db4a5c7b4910d26d9406644e8897203252d45ed88a12dfa0a4c5e38a3d2e16025cb7d908d18ae5bd46518899155e3bc46bb970727fe2214683882f0cfa21c496a9023078653cc7d18c1727664424616839322861e343c292a920e25b9c0e581c50e2a093c66d887f2b3e3c6497d93932246039459f96a32b5e0bb49e59491196e54cc7c8950d230653ec9c68c392b2a46247028e071cf6544a6fac1cb1be957be44e88712bdd4066440888510fe251c96d889d112e025cb7d96f5052652d4450867d2032450c3c292a904fa077438a92b32caa228433e882f0d2e21c419d95f101c60b1cb8d94bd06e644e48ef95331d263c84a75969f24d639a43f787f51bee37e473d88b0acab225ca5a88a10526227443880971132188441095a32caa1c5412793371c6d4066450867d0d2e2274438888110fe16a480c4e3791322084450867d105e1a5c9548e37246e1af47ba533783ba077c99b92fcacab53b40e581c528d5406691b93fd1f5e4064b2a86ed0dde3c842e890a30c625c4ca3490f6a9e72284121828f29e63e8c78f94e29fa7310462190ad0eba3f4ab7ac8872dea38e49d48623113a16a47748deb1d1606fca504deb913a5adc9ff93a10f423a2c450882f0cfa3b3c801959b1cca3b7440c9529078637ac4408f551f46478c88491432be14ea69d48e8b1146090c147862325b6221c917929f11394ea674588a304860a3c9d480a5221d4ea674592db1f46221c121828f27f24ea49c58896a94352d4a508896a0a7414cad654a185264e8474583c30c72) (ReplayFast.packedGroup 6 0x5414b0095ab0a8607045898f670692427c51e8ca30a4e20c4438941b1fb650a485f82ff05de45f47bf92711e1e09445579502a23b227c443889d22f64224a9f889b2b56227c29f863710e25754451908d185a149c589911d155e225c15281d518ae2cfc65b909f147a22941c98c17194620c49f1925f1bc23f6ca6895fb178e41f4729511da11256ac44f889b0a7e54fc4518831113a18dc29391130abe22742938637114a20c4938862710e253ac9f18e0f08ce447488b85b51c264c6489555aba11254fc8bd88992b562294938832f057e075496c8d6f05da3dfaad5d5ab110e227aad5cb3f11362264a9f88a522f620c444b82a518ae305c513916b15fe463cb62928b2b5e45bc5838ac31562457c97293cd1f2232dc44f85550726228c651889d0c6e149c92f8fdb185a42349ff91831bc24e345ee94d12c52464492a8ed52962334c8b48ccf197a32ac7c68c35184256acabe5503985a305c513916b15fe463cb62928b2b5e45bc5838ac322be505c9e68f91267e2f44a819185271a56dc6108dc91daa4d445ee917b2122228c5e395bf229e3e34655901919a63bf48a391a9199e418c7d08f6122da575c97f952f201e39ccab455fb944e45ac57f918f2d8a4a2c8b88ac322be2c1cafd956522ea4f2c7c89183271a46445ee949122f6505cb86929b2346556c92a8c21229e3bf476a8f8d228e52c465591a9234e334c769555b95fe289caad90171bce39dc77795caa3472f3c8d151eba83a47ac82051a397ba2f948d15267a62e57fa844d089113d4b9eab792e6a12756fc849537d996e31049be908d24ce4c6a844c89d211245ec96b8eb121014b5e44e889b0c6e228c96b8897090654b4a1d4f0fa9720e4c78788991e6e189c0778ed9235a09ea787c39301da5b5c8d68f0ea5af45ec152889d1146226c31b85551062149c7ed92d7113622749ff9235211222941c9917b05724e4415c90e31136155431b925f10e2149c41893ff072652e40ad815924f644749368e69272e3c5c7fb86652ac6442c94087c92b361a7c9ba80ef2d454e468be82fb05fe4e440df90bea5af221c5899089114a227444d85550c6e48d445193ff1bc22f7465b8c570a4e45ec4188fdb21c6497c43882a5211a305c1c98cdb1946289c8b58aff231e5b149459171212206fc83e8c2d287653447298a3d25ae3fccb14905122ea5b2c704927ea72315549c893b09ca7226c29386370aaa20c488988710ef6208420286272c9238447a59413251253ac3d996a2a0fb3a64244827b29f207b483e5235913a422491a9081246a45ec8448eb0a1032294121889708de22941c9889b0a4e21c4aea90811ca652e47bc4eb1914a06fc44393c0a46b48d44438eb0a46b2274451889b0c6e225c241952d287711bc44d86370aaa20c429388711cba444c88b95a91c4a3c5c7db4eb1967e227444d8637106215548bd85271fb6497c91e887118ae0a940df88a327fe305c513916b15fe463cb62928b22e22f1c8bb9089114a0e4c66d95af27963e4475882b92876328c60b8a2722d62bfc8c796c5251645c45e391772b5e4f2c7c888a3211a226c8448c2d23064e342aa889d0c6e497c438852710622c1c5898b1d27fe229466d8ac32972480493d911d147a4e5c7348e79246a226c440887f0572155431b925f22f642441c98a272d8a5694b598aff144e5b145838b1d178e0c343f587f12d463f5c0ae953d1652588c81056b3a7ee1ebc3d890992a9a5accab75235984230d47c690231daa4954a299235213e4622a1dd17d2cc60bb417d82ff2d4642fc07686d928762262810d15326ed3ac644d8637106215542938fdb24be315c152908d21222f1c4528393194632dc6f08bdd292253ec61694d124fd394e44d88310c6e1554293911310e24f8c44b846f285a120c44090b527023f04a24957b1ca617bc2fb887f116153460df85271f3a41041168f3f0cfe53643d994d09d731ecc3e9501795fe556c6d5950f202e54bc75c4e979d2e50b28d6c1f303ee0b6293ec03724f9468e57f8a272b4a468c6f3953d209636548d64eb99b2a3ae2844c885113d38fe5138e3ea3970e7c8e552e79946228c60b96291842461c61a938d22e63b5481194b11f1a46546208c4326fa45943b292e71ec148d657f96c5160e2b0c44d88991562457c9724f69a122382294dcaff144e457cac3929aa5af226c57f8a3d11322c4c5618a271562457c96b88972d8a2c1c58e889d2c463da49398f01246945ee8bd889eaa97552c7344f6991362bfc55888991586289c8af8f692d8a2c1c58e962325fe422277dd2b3239d4b5eac392d71ed145ee44d88a1113a45ec77d88350aaa3b3c44d86370f423ac4b294ff395fe289cb628b07163a45ac8c7928b28ba51c4b4c953cae1f49e4b87517b913615548bd54d190e2229495996cd297244728a4d43d24953b8ea7d927ea2f7228477d9421114a45ec44e93ff057e0e4ca0dcde1113620d4196852710e219f46e28fc127ee0c34a0d96a3035203bcb958eb124b545eea28942111423bec443889b113a3d5c9ff8de11bea305c57f8a272d8a2c1c5898b1d114a0e4c15c9505185a18dc62b883519b642346518bdb22d6463c94591711586149c438867d27da49746e28ec1147a3f049fb830d1c4e5a8c98080ef01da22645578f37213e457c5e395872aca45dc8bd94911f22))) (q (q (ReplayFast.packedGroup 6 0x35d4ad795792d3549fe8468c2d18ae32dc651927f16262274450909117ba45ac57f914b178e3be48bf8c2d252e0cec0df8c57231e3da4589889d114206fc8488bdd2782535460b958929f60b1ca4896632b5e59949ab969a9ed328ec8298b0725162c74ad794911ed253eca3a8c171aea55e2a0ecab11de6439c583928b283a444458e95af2cde4bfca4894751c124b9a8f3c1bf29aa56226f7d1eb1aba44428ebcfc50ef630b4ad588a121760f0c44f90f91fa64a34076966d19b6221c62b84832c3e0e4c44e8b1310e211bc8eb889d08de227c9ff887121c61dec24186271efa37bcb4e85b523ce12f46e08675200e147c72151d79562475c44e8639090656ac9e3860b294649d486991191d0e00dc90994c0a3af475c88e88a121222f74513916b15fe463c59f8ef322de45fc94595af160e227c9ff90e32176120cb4e85b52702499c1fd91f3158a44ac25f8e3f2926505cabe8bd120a243b4a1d4fd3adae00cc19d84832dae3f4c08490aaa1f32284ad583c3113e221c7e2966d19b6251c440887f2176120c59f961f07262bfc44c8aaf0c4e371c7e98c2d21f2120c44c86271b8e1dec7d584051042584479b8f7d28be581c82b959901de137c26e86750cca3f0ca18910b1cb64b244328fb50e3e510287cd08d25ee289c44e8b1321ce3e7487c85ef2c09439e7798b07163a22848488bdd22d6463c8b7917f251656bc5e394911c1206fc62b8cb719463da493f8ed729f6456460b93c114753faea3a92ff1fd53f16ad588a10726228c0d3889f263a0a8c482828b04863f1487390e501da0cec94b8f331b525b54886803305ae081c0938dcd25d9439660c88a121222f74513916b15fe463c59f95ab21764bdc1e1889f110e228c98e82a51476414c8b7917f1f224a2cad78b0704860a2c6c98c57128e220443f8483185a587c1c98cb711322abc313949725de3f4c7f58f89297658a466d937d2ade58448729606a5db05f4976537d9946461c9c68cb726f93fae57f941728ea3fac947561f910a227ab20d3811fbd5a96ad28e8d1b56379ca8f933ea6fb30849be4fd3a9725a7444e50e58c4e10142418ca321ca1de47e9927f2d4a5904b0f50e58c4e120c6518f7d21ca50748564f4d9e9a3ed422992b8a77345ac57f918f25165a6c9dc90529f63561c7d8545d95fe28f47788b0716262c7444e8a2722d6463c945889728ba51c4b4c91589cf32bfc51e8ef1160e2c7444b8a272caa51d476b8e792a5e57648ac51b5914a027c050959f2c2936a64518da9034e0a2c7e29392a33f467c86d50bb913e228444b82a5217622941c995ab009a0f0c0df8887236a42ec45288a1112e0a94ad5889f263a228c44381bf07860e4c026951b155e03b419d94d5252e5b5cac48107058e49dca9a96712d9a0b7c74981a92a8a546c557833b2176229445081bf2b56227c443889707864a5ca6a95892a6a068c1638b13185a470459f8fd5178e189c152931d114659b466d908d182e315c440887f196e328c5138e9904d2554c8f5952f1b6d551613d954503c257f4b7851b591322ac4076833b29aa4a5cb6b9589020e0b1c93b91c12a6a30b48da82df1b4a5bdc0f393271f7a04d46c3551b9faa227cad588a1217622941e18897054a4c74451966d19b642344438c57212228f457f8b13185a2cfc60b8bdd178e289c8b5914b231e3bc4945917722fe3e4465b8ca32b5e546ca488cc91dc55bde85d88a5049e2c4cad588a10786227c44b82a5263a228cb368cdb211a221c62b9091072628f457f8f1927260394b518b3f2a37305c5ee8bc7144e45ac8a5918f1de24a2c8bb917f1f2232dc65195af292253ec93f8ccb0fee59549734fd5913e189c85d88a51142225c15295ab263a228c44381bf07860e4c026877b21c63f54076833b29aa4a5cb6b95891cde041c16392772a6a4c64b3896a31d26079cb7096f09fab42ec45295ab104210144508897054a227c98e88a30c4e0f0c4438947110221fc1c996111e6e581cacc80ef113a1dec7ea90e3114206fc152804d10e2546c43881bf1d32027c05096f7272619d433291ad2d46538c3fb956304a25a7c95885cf0ba23b62a8dc27704f6093c8d681ed27263ef48608e6b2792546ab78cfbd21824f2409a867f0faa361cadd4db7a2d62bfc8a58ef917ba22848c7969b2b5e5b2ca488f912e1a49fa7b4cbc717ba22848288f692ade2f3ca1d56559de22c1c5138b1d28ea3b5caeb9654a64f399c99388a11e0a399c6db90c0a177221444f4d879b0e363c85d4fb1947a225c51396232d323eeaad5d5ab28a2227a8a5d18f22e138165298a51209613c47024e43ad9e4e7288ed4191f3a4dc49e390e4a4fb08b493e52a185163f129becc3526fa3724950508988ca3deaad5d5ab211245ec44d911d1c86227c44e8637114a0adc1a4914b03aa3dc495b94b902b63ec4b7888989c87221444f511da11256ac88e8e42a87732dc6519179230e49fc9c6937c9c87229444f889b04863e247cf94b910e620c4721511d910a227aad5d53f2b564474844917b1146227ca1d832f114a0afc0ea92d9021e35bca54543b913a120c44c86271b8e50ea9a4d4b9269156ae44d8831223a227c44e8e5d0a4e4f8c43895a8ac033de4a728e3aa23b227c443917b112e0a9462b88a32a7e447444e889b113e4ffc31b8b3f211a42244528393057e) (ReplayFast.packedGroup 6 0xbfcb5180ef01da039479b8aaf25fa3c648548bc728ba01148bb93cb1f22460c9c68b3f1cf22f3ca2992551daa408c7c68c3518423ea4152827b044a07a40f082e09f532f6c5f28fa8a977229415c88a3078652eab70ce65200642127c4cf891139581e202877b2c0e44acb708e032c7d4da64109368ab87093c97e824d04a22034a3c929d2cd640ecae14f899bbe22941e18f8923ae542c44f8ddf114a221c7c4854b0c4e475c4178393112e4ebc128824f049a19f443893ff25665ba43d987af0f623f0498c8e6b2a52398c07296a32a6639a478b94eb0e8617442e79064add33e246ef88a523ae56ac44f8887112e4ebc128867d25664ffc4388243182e30b4126824f167e28f462b887f1102152c4178a2722d62bfc8c79551299a387499a8ac5200654347029055251645bcad7903b2dd20afc163939319b6595c85495f11cd620845578feb2cfa2f1c9e69085179e514c7c8948526fa4cfcaf156e9a3ae377c45295ab105e225c44f8f89110e4ebc128867d10e238749ff94cd200640ec59f8a2722d62bfc8c79551158a415494595af22de21fc44093351c0a4acca8695231d2642341218c17185a093451e8c570a96189c1c996e9113e377c45295ab110e315c43f88811f12152c3138cb70726475c6518a271d3242a407290cb23c25a8c0888feb2b76336cb2b93cd1aba20847c891eb2b295ba6b7480ef01da039479b8aaf1fd63c645e393cd1cd62f3ca298f912cfa4214589948526fe3e14400905d19b65692b74d6a32dd256eaae1c1f104f5584e44393aeab4b56949be503ba2860a949265595978e56529d7c8a5072642dc16291b527fe21c433e882f114a42dc9d7903b20e13e268eb8ddf113e227445283c311463e24452824305164a842a58627105e0e4cb0995c3275e3a646b48e6b039602847f7889710225a743519380a0771f74a808e1d22860a948018faf246e5a2c81d5579944e28ec71f9058ac5f07d40f894b69b8f120c3138dc6a903067c160966aad4b0c54a5e4ddf910a227a947cd95251d4f7629293dd21993ea67d48ddea6572abc44c8a3d26565a92950c8a3034e4a82b33c89d2cc6599c39f9481249142c624190b0a12f136c84b50b18c7242c27d8caaf144e457c57f8ef3160e2c7444c8a3d1f6258bca2a928f2af23594afb96229f63289c8af8aff1de62c1c58e8fb0ad3728f444b8a2722d62bfc8c7928b2d364ee482995d72aed475ead591d7256e55f444f8fc525b622941c982b901da5a8c8f19297067622847e9961722fa093c78c82e9221a012c956826f23c93f16abe95ab23ae3f1495b889f113a18e458988a1037e120c45282b9167e4bdc1c9909117ba328c513916b15fe463c44c8aaf1b9e189c2a58ef319b6371c71d8f592b3a221c583928b22de449cb008c2d182e315c58e95af22fe21cc128908d08de3e448c1938d2176450c1528e411c2a28ec9ab96552c224564b14956f22a6424a85dcca3113e229415c88a1113a120c44c888718ae0e4c616908d23064e3431c81bf0a96189c7ac960104a238ec89388731b8e373c66d8b3f17ba42ecabc94752c52495498e8f4d2add55f68eb92b7114a0e4c15c9505114256ac44b957d01da0cec94b91e320d2535415290a920de5b5cb74557da3ae4adc45282b92b563f14450889f167e225c8468c2d147a0e4ca82909117ba328c513916b15fe463c44c8aaf1b9e3bcc66d928b22de56bc8bf81bf2a9a52641528b13296654bc73c8d9520a245647049153230655f45e8917924aa463498ec8a525b6221c98e8c57182e5aaa8f2c8a1037e0d5485f91e5009647fc16c52b7910a227a85dcd5d1abe52cab20c89d21c65904b5d519f81e6467a7e2d5ab11423f1402188a3073e475c1aa90bb114a0ae495b9591113203b48f18d6102124434acf940700ea449c1dd83bf28b236bc08a8f4724660ba411a8eac9ac356ac7e28d5d1ac2564444c91bb01da475c45188a1256e42ec45282b925b65674b1593c7005a4362ac8d0bb1146227c313959da3ae229444f889d25b656747b8848329725a7285dc885113d5a0645096811ccd3f167e288a323ae2284ad5889f217656449db90f923ad5646ad591d711463f1444f90bb114a0e7c7ff90f92b2203ccad8889d0c7211bca288f10a76f228c44e8639114a090c95b82b909060d5496d89472c56585cb5a804b297238ec439846f276e05e488d4f11914a090cb0b96b529723c4287cc8a5090622643138243113a18e42a58f591c76585a85dc885113d3f167e288a5110a227a7e2c8a32b3b475c44b95ab07865674442889eab3b227c44382b911425a3c15282432c560284ace51d7a3ae2294442889e9fd72bfc5578ef3160e22649778eeb1fd54fa6293864327d13d3644c877b1dca438c2028dc71e99475e8eb8fc5211a30b4ad588a121760f0c44f90f91fa603b4b368cdb110e2cfcb0f839325ee2bfc5138b13283a4f1c313937121a62ac401b959721cd507658988a121222f74513916b15fe452c59f91d7178e3be48bf8fc5211a30b487c95ab0786227c44381bf2cda336c62b888110fe42ec241961f25ee32dc8c7941d23ae56ac45090bb0786227c87c8fd31f8a59b466d8887110221fc2418b3f2c3e4bdc5138dc71bde45ac57f918f17ba228484881bf0676452c5e38ef922fe49fc589889d178e3e447048c172922)) (q (ReplayFast.packedGroup 6 0x3d84a58918722cd35666aa8d592b814c8e6a89322a0ab45ac82a96c4ad935b24b859708a2c733548b1518799a6458aaf2cbd12bc9459666d9164a94f529c8c34e099c12460a8c2ce09230945768ae935eab1f563c9af55e1abc2573a82dd05b2a314a6e94d9492a6bb16a49ae56e19f825b82b6fd6df2d8d4b969728898a33f467c44d5375a7024dd2ad3c885113d50de31b889ea03b155444f50b1a162225a6adcd551ab53a161a98e84adbf414cb6f4fa5a2ea44da967d5af22de44da9edc887113d502615295f4a3df47bcb285157944e3bcc8af958f163a53ecb1496d122ad46ae2ad91aaa65322642a588a32d6e4ca4a0483ff0e1e4f6aa98c8a310be54c29d1c2c92c89552eaa588a2a9530ae4a6a965f2951377e6ef8e64a81316a4451845d0c4e217c28585c72d6e20749ff854b28124e8c967900d1cca48c478b8fa50cce40742e4849b2ba54eae15281bf23ce4eaca7151338c4e120c89993812d394eae1aa804d275606b4a1b5037857251ac7bf819f206e0ba4ad353db91463c5c42f93db1fea4cb2a88cf17074654426ffcdff20f1475e27590faac4322641ff9620a04f58a4a298bdd204e2f1a986caff1136289c8b58ac520aa2c1c51d8e3f2d8d40a67679028a40b0fe490253ad8d461a9c31b93ad261a45ea829d0532d893e46abc91529e6f221445251598a3e21c43f3882f0f424aeaae3c89b158a571a836d06d144e225c51d92f722b155e6562889b112e4bdcabc56c7ad8e4a347f555c7a51a571a6efc5211f493ace7599334a12f425c44b5573914641acab9535d90e2149c31b9688a1fb3c8cb5d4dd79bae57faab9d57321f94a0e9d093189c17227422b85e71c15550ea3e9542a85f1e84417942ead9f5b3c94155218fce5482960d2c126b94b96558915d15fe4b94b3a55abab56377c4528f3711320cec94b8f91113e120c8eb94b902b65b5c44e910d006642acb4e51d7a3ae2272b52c1a32d49475ead591d71bbe3cdc7c8889f29d611bc3c793eb09ba18e424188a5078621fc4409613216a22941c990b7202a585c3d988731c3a20bc33e8fb91f864cd2b09c251254953ae452889f11320f0c45294eb2c253e466ef88a51e6e2264ad588971f22377c45283c31bbe229479b88992b56225ca7595ab1bbe3cdc8eb8899112e227cb09889ca9d7597cb0b561381da20bc33e88a529aa0e4c4389613048609441278f1911464acc9c991e127fe5a8c74996dd2a6653ac7e095291cd1584eb0a961325413cde79b889f0c4e2274a5c95051bbe22941e18ddf114a3cdc702889702b2227c44e88871bea228c9ff969b2c5e3c647358fc0aa0b120cb4e4f91a9aa5b5ab17cddf114a0ae47bf82b905fe3f0481b8e6b2b3d5a6e6518c571bbe225c7028df511464234ad591d7114a3cdc15c8c2d182e2cfc589969b2b5e289c8b58aff229645d4b17965f155e39e49e68f9123064e340ac8f191cd65b4c66d889d113e4ffc1c99505147a152ca5c867d10e220bc9b48bc7179e514c92a8ed520463e3461a8c212656516c41788710d46400c9ba852501de367c95d545b90220cf4a2d915921e606a4b9593dd263143ce16c94b702ba43cc5949301281d4cae6ef88a51e6e2cfc58995ab112e597c5578e79179e093451e889f0c4e22740ad81592972475c513963d2ba22b14752932b17ca41745ed929b29323604997562f9bbe229479b889d113e225c7028df511464ffcad591d70572056c0ac92fd29c63dfc15c889f0a9622740ad815929720e4c17682ff2d4658bc81b80ef253a567ca1196571cd60cf4732958b05c138166ef88a52b56475c79b882f113a21c433e8b132d36289c8b58aff22962cfcad79175147a225c0ad815925fa227c4438c572782228c60b93ff1c0a094412683771e3230b495990a91cd65354b3e8fc12cfe2abc35193e3210a38745e38e79158a5214ae193cb179e514c94d8cdb1f224174746937c9c0b377c4528f37113a227c44b815b02b2475c97e88872782228c9ff882f10e219f470287b3058a54049c98e1d236a400c7358f8920e1381644b8ddf114a3cdc0ad81592b56475c97e889f110e538c957889d2782228c9ff908d182e315c65b8b132d36289c8b58aff22962cfcad791750a96189c6518e0510161ec43d788090ff63f0466d93191cd654a41fc93d52dae3ddc7088ac52c0e3e747d88bc7279a3e8a702c8971bbe229479b815b02b2475c97e889f110e538c44e93c111464ffc41788710cfa533470e90031c0a20bc2a5862721c620840f9931925c2534cb034e059c0a12247c4939e9c0b328c6ef88a51e6e227cad591d7110e315c44b815b02b24bf49e08c17167e2c4cb4d95af144e45ac57f914b22ea28f444e88711c3a220443f882f0cfa1f747029551158a454482c9055160e2c7476b93cd1f22228c8468bc728a646149c68bcf196e189ca5c95d10c6244f4b1a8b2b2322454c82e8e8d1842372476a94b119a645a46678cbd19563e346168c349f47514c6168fa29f133c3481d4f37913a3cdc6ef88a51f1252ec1e191d70f1e377c45283931f120ae42379133113e18e4b5c96669e6f377c45283c31f12377c7b88c17114a585c15c8393224e227c79b94baacbf478cb2f4f379bbe2294ad5888718ae5b4c66d824d049e4234589969b185a28f444b82b90726475c6518a2722d62bfc8a582ed05f6) (ReplayFast.packedGroup 6 0x227c4a3889f277a184445193310efa1ddc44f889d114222044178ed92e02225c9de8e9927424ffc7e08871110a0f0caab81cd2b36537c29292bb1caa580aaabd4d52aae53c4a5454df852a19f47e08f0d1cca5cac0d4872129be5c6a998c89f113a3b649d093bd2e02225ca2888a10cfa20bca6a8e9911464ffc7e08871110a4cc4450867d105e0cec43885a9114611743118e6f1e461494a1194cd2a0257c495d80ef22860c34a7a96a32a2252da998cf0d1cca400ca54972b120606a4b8d914304da4cc4942571b86765c6c13e54a9914219f44178fc110e23c3473290032e5606a4b6e914329524a12b6ec33b273e5c6eaf882c701c65c6cb6e837323bd4ef644f889d1db24e8465188a327fe3f04b808a3d112e21c4442908d182e2cfc62b8a2722d6574c31b86310c763aec56290551aee45c49de9091037e0a94723889d113e574c307889f113a3b64b80889729aa4e8419d93bd054a06fc513916b2ba618dc56290551aee18ec3188ea51946228c9ff8fc1147a21c48478885211a305c59f8c57078621fc58997072e0a56bc9a282950ef61ddcb1394e3178e544c04f8c2d049a3c649e5910d1b8639bc0719365271a399465b91910cf645947598f612d4a3f0c8b395b3230e454498590c8a68b227c44e862310fe0f0c76c9701112e53549d0833b277a013415281bf2ba618ec31886371d4a228c9ff845d268a37f48b0889f113a0f0cb8088971db24ef402695d30c6e3a9445193ff1f8221c4417867d1c3a5334a91967d2cae5824b95856128ed4586b8a9161104e41ac8818e6f252e479a881c8a31e1a39941c991031ce206a4b8d9588a2c3535419d81bf1f8221c4451845d22c2376c73794f923ce3c6489d516190e2228c7868e651ce219ecac487d3058e038c28f91609c8f22645578dd725aa4e54b618bc728a221fc7868e710cf63be472387772c4e544c8548c2d25f64a3c96a889f0a964ffcb2b972b067a06a4a9a528f97ba45fc6e1938d251e2214a13936505fe36748be528f996e46448b28f6122ce461ca588ed524aa53eca4895af2b1e4a3c8ae4e478cf64b5444f854b112e228c9ff8871110a117431190a71bfa0e4c81c8e470572509c17782ff2d4605848934e479c8e209c83595731c9e1d22723c8a308ba586c33d8871113e1f4c28f8e471cd2480c42c84e71c6648fcacd5039905e400c81c95731ca2393c37450c9a96251d4864513b8cfe356270ed4d5009a0d5491696dd24b33c649d553bd913a227cae9863b0c623b649d088a327fe3f0443885a908ba188c45093bd0eee1df492c889f113a3b64b80889729aa228c9de82952ba63aec9ff8fc1110a0f0c70e94e3038a3c7c8da913aa4b322642a592d5272a400cb2b972b20720cf491f81a90e4a1c8492c85c71d0203bc3fa94bc9c3b2284127824d1e324e4c88696dd24ed4ef6450882f113e227476c95d31d7618ec31888a327fe3f0422e90a7277a228c22e889f0c4637f485388a10cfa20bc44e8ed92ba63aec31d863127424ffc7e09701112e21c444283c310fe52a470e53bd9132152c96a887f1e1a400c9d990392779387645088a3299a4cd470e8f0d2766391c42c8e56a7435c0444b88a327fe11749d0952b26523c3473281cd200654c473888a10eee1df4152804d2c4e3a6404f90a92ba6443475286370c6218ecb42931e9db35c0444b88a327fe16a422e8623113620c42aa86370a4e56d476c925f247a0f0c88984891d96228c9ff84891f8211749d092831e1a4402765ce2711423b2c0df82a5085e589ca4d8ee12342125c70584891146117424b855f1d8e441487e92109c17441444c93952c36383a8d0c89b0aaa18dc92f97010c4656d4244923d1d9646843cc85a9078622840df88971db20a94a4d9627110221c422e84ab1c1648649ec8e4f2349389e45193ff1f8221c42d48ec525760ae41868e272d123924b95937501de0e4cb51561b91461d3cb0d51019146217cb1286630ffe4404a578e831e2d53d6a8a94f49ee73b3c7b993189f674acc7345531a74254c4732552ba742589473254db90621e84a6d51259bfe545489254dba9b650aca9555518a4e20c443895511f664aea89bcbdb1142289c8b58ef31aee44dc8bf95af2da245727aecbdb1142560c7ae4f8f88de21c46e087412d0e3f248754ebf85fe3562942ce1d2499422644b84d921113d9e9bb9466a77b3944ab94f31944e457c5ed9055226a51d494888a1144e431c7989580a5eb4bd49ec51619146391c78b9160a3af2f6ca4888a1144e457c8ab913524aa51d476a929122c63e3461a95811e62519a700c3ff2a2a38048eb5147986a3b548a354a5a94a378c9de51479f1a458a863cbdb218d458e6519162a94b305c4518f8d294a4ef277ecefd228d4ef65ed93bd1141458e8c9936d22ca3d848b3918722c63d9c65b9284a07b40f44938ebea28f451c7c791869ebb3ad47ae95e0a32b3a448ca530ba0a64c2aa8fd51f2142089c7fd54a7985a529aae7c887113d4d7e443889eab8330b4ae04ddfa702377ab7ec507103a4ffc313947d287215ba772c1bf1dca483cb7e53f5a2ce4a448c3958127e95bf614a8280a32b4654b7e55e5abca53ec92a8ed51d22560cac08c351f1a57148ca916526be3d82b84c89b158a5c229afd1671fca461a8c1c887113d5c26946933eab83464492a91651daa)))) (q (q (q (ReplayFast.packedGroup 6 0x461cae28f8d186a56049488bc7262e5902836c89d112e221c62b92c1114242445ee83c31146423460b8a271562525c44c916b1db22bfc8c78a3b25ee414c94595ab22962cfcad7946f25ca5b2c6e195e5162641b2adcd6752b7251c48ba96cb1b86579459f9708a583221444f4e97913620c474b5313912e227476c95ab0f4220c4293864326264b027bec89d1db256acb188a2722d62bfc8c78a3b112e4bdc829928b2b5e1e847f296292bca495476a8e91232245947b09167230e57147c68c352b024a445e38f7d204a137c413883126c63e428b9cc17218e30d48b994a5232b3b54ae291949dfb221445254a5982e529282dd05b1df93a7e6ee8e9e9db33b64443889e9db3227c76c888511493b6644f8ed904862274b8088972ba612242438e99110a3f0483a88a1105e51b476c889d2e02225c44f95d31d3241d44508489090e3f041219451278241c419d91432c86554444f95d30912121c7e08ed9113a5c0444b8e9920ea2284417824305164fe4a289071228619f4b4593c12c8622148ac91cb10e24fdc3f2935ca397226c6fa9536aaa3069caa891cb2a6e226aa36c8990a964b548019657205a514419e93c120e2069c8a195512c86226ca9b946d05da5ad2ae9c89d2e02225c76c8243113e574c31b889b1d765054a2893c11ab6502478f9143236a41c286ac22d006e435276cc89f0c46228c44e970110e2225c76c96e11ba63754735855b09124e2471483c32b6a3a94318863b1d764ca444e9701112e227c76c96e11ba637547148ea5276601340df82a50912188c2ad95b52e2a227c45196e127122f1c59f8a2722d6122444e86230ab656d456290551aee45c477c8ed9251a374c6ea8e291d761a9c9ac8ab12d86563cad793cb1d125c041e196b7194628f48478885211a305c62b90a71626128c89a8a5328ea30b47c29376a14f227cb709529113a374c6ea8e290c76188c244855b10fe228c8538fe72d6e5c0444b8ed91cd60f0cada8ea51d764ecc417922d196e4e245e38b3f144e45ac56290551aee45c477c928d0d4e4d6455896c32b1e56bc9e58ca3211e22148468c1718ae2c4c89a947528a637b49c6919122ca3d848b3918729623b546169254ae2b5c5465b909111464e245e38b3f144e45ac56290551aee45c477c8bdd22fe5adc651928d10fe18ec31883c3110a423460b8c572e0e56bca4894fb1bda4e3482287772a265702822d08d113e4e245e38b3f144e45ac24486230ab656d456290551aee45c477c917f2e0e56bca4894fb1bda4e34589887f1ba63754714863b211e221422e9045214e37f45588fe72d86464489a916528ea4fd47b0532991324ca490283f926b20a543bb912b039a1a9c40487ff100a538c80592f31eee09441278e0301de3c5c97a9393234a1e5c7b2919b258a380c44b88a1009a21c41aa94992a9a3b7c8cf8e6725f64e1c27a52c587261714b5192c51da238f48195377a8a6370c92a937728ce4e348a355f19aae027caf8522d809a0d5491696bf24b15ade44e9701112e227c76c93b3009a0a940df9091251a228cb709389178e2cfc513916b0912188c2ad95b5158a41546bb91711df221fc6e98dd51c5218ec3188ea50b520f0c51e8871211e2214846845d182e315c3d096b710be577cb5b87a10c763a941e1845d105e19f4a948e1d2e2e54e4a77971f1fd23bb2aefcbdd2e2a45fc65b95df1d6619fc33a8dbd209651ec8a885c92b1e2c4c2e395af226a142ca4894752e1a2ac46f68f85185a5792aefcfe92bbe3e0a9d9c89f113a3b649468a2722d65b8424486230ab656d456290551aee21fc6e98dd51c523aec31d863111464e245e383c32e0228f49ff908f110a423460b8b3f114220bc33e86a72a524ecc9ac91092a0e2ac43c296c32b1e56bc89b8871113e5adc42f8f991f06410a89bcb1319462f6ca488a2722d641546bb91711df244dc4508c571e62455c6e48ded231a30b48eb56e1913e5144b7090911146227c44e93ff2662375c5e38b3f144e45ac5578ef31aee45c477c8fc11db24e849de889925aa3c349ca867b1d325c0444b82a5037e589c22e961b290a4b5444f854b11464ffc438845d0c46220443f86112d764bec7348e452a2a37fc1ff8e01207243eaa42cbdd22fe01346518a3d10e222148468c1718ae09ec61692fb1b8652149c6936d0572509c7a082ef03c207a4a5b536d996e4f8c56296c32b1e56bca4894fb24aa3b548b194b11f1a4db461a91652b023d8494891672ab2461c7808f9cadc3227c451889d27fe4cc444c93950cf64b54786854b277a3a6476c93a11f825c0444b887108ba188c450882f2006595cb70972b067a06a4a28861125f65aec81d95ef2c4e41c40e595351e3157be450882f1cd23914a8a93b2ad7716a48fb5331913e4ef474c9331113a5c0444b82a51db25aec73794512be15aee44f93bd1d32228c99881bf113a5c0444b82a52c4e3b6402693ff0b521174b5d8f0d1cca2f1cb0d95ef2096456c44f88a3113a4ffc7329701112e4cc415281bf277a3a6476c93a11f825cac0d494512db9456e5ee9451113e227476c93a11946315c60b88a3211a2cfc513916b211e5c0444b933129aa39c4589915b1df228f48298d772e0e56bc9e59091292253ec6f6938d110a479c61692551daa458c7c68c352b024a44acf947522724c2c9f194f2a663) (ReplayFast.packedGroup 6 0x3f86a6c8fe125114eb644e889b0a4e20c445188711db256ac3d08ecf2576227c9ff8dc5275a4dd43dc959aa603228c8468c17144e45ac76c8aff231e2ac4779928b113241b44528c572b9e2274ad58fe511422f6c8bd915929aa421c980889f167e512cad792cf178e5244a7d9185078630b4a859255147a3b5477592e51d224a44ac08c351f1a498c8b28f6122ce461cae28cb72cbe40da7f0c67f1cea3f82904d2091dad41b6442889eab9f573c753889eab9f4d7c76c95ab2b9e225c44e846f10e241b465b889f0a96189c31c84832c6222147ac8e3b1ee2228c6e393ff1f9251bc8a1920f1b8219d433d87d11cd25bf4712939ca8df3b64ad588972b9e227c2a58483113a18e43138e3b1eb241b465b88851ee2228cb1893ff1f92371cb248355211a305c6169091144e45ac57f918f14764bdc829928b167e56bc8a5946f20522f748bf8dc308de21c47f294b31cea4bfcb4a8ac5261a0e4c15c961722fa5b3417f96652a3e42fc99f804b2cee2aba99fd16b15fe463c829928b2b5e315c82d933f2b05573eae78ea7113d3f2645093791d9e3992ae7d5cf1f92226444b889d08de21c48368cb71db24fac7618fc9112e2274237887120da32dc76c95ab0f42227c31c848311024ffc85a952d22865984754920f2816370426e91cf0cea19ec3e7900728fa39946f8959b1f32206498a95a11f9554b644c8fc927d63b6457f8a27112e4bdc51d8ab125de525c8b5918f20a64a2c44f952d251a55948a591752d9641b465b835529ee42346168bdd18ae4244ad58fe5296639d497f8b3f25ca41447049695158a5c24ac1905b182e0f0cafa552d913a4ffc44b84830c7221c48368cb71db256ac3d0889b10621554a968e5d247a41dc9cb8f41045e3c1473a91cf2bda5bfc9fb4ec391460e5c1218ec3110a227a761c89f0c72120c761835526c2450cb3090af09c24354b40959300f21f449a782670e814d868368cb706aa228c145824326c23b641cb93eb1e66225c44e846f10e252ccaee95f52b2601e46cc8d91266635ec1df8e930a4e567ca00910d00964382ac9c079072e4d24ac981792739416eb1492551daa3a44ac08c351f1a0f0c93191651ec22c4c82d9166ad2b227444b863908de120c85a888110e23b64ad587a10aaa54b48e793f70cfe19d485f8e6920ee42bcb4a921527be1cd4ad08e8128c54e5e44e889b106239742aa93ff090618e476c95ab2286483c6e093972dff19ecb7f54f7910a227a740c5f31d014fae44b889d08de21c476c95ab0f4220bc8ac867d0f1e1d0444f86390906220474a93eb29ee42d436984dd0eae5c727e4c89711421e3c33e889d1db256ac8ac846f10e2542c95287411146091c44f828b2d723f2487551339db256ac40e889d0f42227c2a5963122663764b2b52c3912e120c961550f9b56543ca97506da0da3a9c44f506da0da225c44e846f1db256ac3d0889f0a96189c31c8483110a221c71d8f592cba0a2c1218ec31ee20a04a1791431142502c857960f2792364c44f889d20da189c44b86390906152c76c95ab110e3d64b2e95050b6e38ec4428f71285e2284121828b0502450cb18881d08de21c48c1943927f9364e6c98f8f1e0a5502b2ec89d112e227c31c906d0c4e120c2a58ed92b563d6471d9631103a228c60b93ff1b8e597459f887f185a59247df8ee504a2225c6e3889d2cca4d5c76c95ab27fe289c8b58aff231e28ec97b9053251656bc8a5946f2c6240a4b65908d185a370c5ee854b103a5974848888718ae221443891cf1f6a55e42a5889d10e23b64ad587a127ee383c33d96fcaaf34c34af29153162655e2772ca2722d63b6457f918f1476225c97b9053251656bc8a5946f113a56acb1893ff20525b2c8468dc317ba152c40e965d2122371c4438c57110a220424186391fca3b94b0b91cf1efa225c241889d0c7221c476c95ab0f425a0ca6d4f7da61a58a492a8ed51d2246448b28f6122ce461cae28f8d186a56049488bc70ef62c4c7be4fbf8906189c73a8fab09b211647df8f051c61592631c854b10e21e8444d9649247a3c5c20d8fb71bbd50e633a867b2872415a836d06d1d4e227a836c3c3144e45ac76c8aff231e28ec44b92f720a64a2c8a58ab125de525c44c92c120da227c761928d2aca45d4adc96cb11422f7414595ab167e4b94b199709185a460c60c927d110e315a93ed0512122560c75a94a72bca49f475051839d86225c241889d0c72090c76c8f3305160e5c23788712b561e848c1828122860a8c90792cb215e4ff433a8e690a3e4d247bc8e6d2cf6583ab19c89d10e2225c29393492c653b0e44e889710e2226c2939349078658ce12183971ef2090c1458897113a11bc4388ed92b561e847818d6d200e58cc1408ec322863a64989506d910a227ab58d4b32d625872adcd2c11db2225c44e846f10e256ac8ac867d0f1e56e444f96b904860a2c3a08fc921d556e644e950b112d4b069609725113d4b0644b88a3211a305c51392f714763b6457f8ab125de226444e916b231e414c945914b2b560f0c616950b11422f7484892c1113e221c62b95b9110e315c4518947258222848488bdd0786225c8468c17144e4bdc51d8ed915fe2ac49779497113245ac8c79053251656ac3d08fe5229641b4946956522ea5b2c6e18b3f25ca409c92a8ed51d2246448b28f6122ce)) (q (ReplayFast.packedGroup 6 0x370c562915f241257948a98b132b8d448676c889d27fe56ac3d091ab299a53bc3dd96569fc73b64ad5889d1146227c3d0889b1062155431b925d247a21c49ff8fe32c6244846f88ddf1e1a38d494d4fe3913a21c445195cf1cee226c418889f0aaa18dc92e8fe32266149cb248fdb144e45ac76c8aff231e5b149458ac32b5622141528c1721223bbc94987a11fca452c558915f298a55948ba8c2d275a2f74b658dc3167e4824aa38ed915fe289cb6295cf25262b0c558915f2c924eb459f9209182e228c73b889b1062227444f85550c6e49747f18c2d22d6463c94594c52aca452c8ba96cb1b862f7478b88712266149c7ed95ab110a0a948488eef1fca3d0411795ed1bca412c99f8a3d285a3edcad45547aa8e50aca3d94d927c6412c33f933f1e7e28f41179411285a220473e93811ebe5412b24cc171146573c73b889d1db256ac44b889f110a120c31c964910e24ffc61695390a96189cb188dc710fe3d6471d8f171f6e39941fc912b200e599438a9617167e32dc7725539913a573c73b91331146225c44f960b185a4234b248ed92b562214a9c8bdd144e45ac57f918f25ee28ec829928b182e424477792931fca226455892c1292e4bbc59f8cb72dbe55948b793cd2b9e03cc1aa889d112e18e42419695258e581483b95b105de42fa9e6d3cd158a370c99f560ba2865984b058dc0ac93227444b889f0c72228c76c95ab113620c42aa925d27fe5924ae79133112e28ec451953917ba227c44d8ac31c7e227431c855510624974513916b1db22bfc8c792f720a64a2c8a59293298a55948ba96cb1cee3f8cad58885182e42447778fe515623eecb148ded185a2cfc99f5539912e542c44e53ed913615549f65133913e44cca9c9451278154e64508ed92b56227c44e87a1114654e440e854b2c624ffcb2b55399db256ac44e889f1146221460b88a128962f1c4178bdb18ae573c73b8fe5144e45ac57f918f11322ac47798b3f251656bc9679491185a542c8468a3d28a2370ca9c8ed922f6227ca28913311325354442965f206d54e665b95392622412cb8496751eba45ca799d65f29c60a1c8f180f31d0a3ccca6a80e71ac6359c8dd82772be242a48de8f7f074a0bb417d82ff21be43fc0b681ef03c24372899c8a1112e44ccae78e77113a227c45090b12a1a2f6c76c95ab28962f1c513916b15fe452c8c7889725ee28ec829928b22ee45fc62b8eef2526357c7f28ab1292e4bbc59f92092aca41449488eb5294e2214616950b1eae5ae460c8ac5229a416aae7c89f110e573a904d4c52411573eae7906d114a4c049e09451113d4c0676c95ab26022074ae7889d0f42228c7f082a52116013444f854b0c4e58c49ff96571df23a449e488051f7a58941178f052632399473a8f3507f23ddcaf64e91985a305c451908d1fc2424476c95ab0f424c0440e889d2b9e41b4452889f2c62152c9ff965717ba2cfc513916b15fe463c77c8aaf1de645bc8bf8dc3251656bc1e18c571fca40945e3949129f6495476a8e912ada4c0476c95cf20da22947f0908b113e152cad587a1113a58c445193ff204a3be444083c3103a595c43f8627009a0a9474283552d1e52cc8778f4124c20bbc17f8edf1cea08ac11791ed09063a6413d8d89052207ac0f0818d209e4e141c4933b1e7a567c6c68d97273147b644e88711db256ac3d091ed1e6a58b43ef556d996e55b48c8908722ca3d848b391872b8a3e3461a958125223fac51e8dc728723efcb484ef9a0da22941e18ed92b561e84980881d113a573c7f0908b113e58c42a588a327fe595c3138871009a0a949d58ef92792201476f8fbd2c4a5a1c1178f052632399473a83f926b257b46fb912a9df32cfc513916b1db22bfc8c793011146573c7f082a52116013483688a5113e22041e193ab278a2b1482a928b2b5e32dc9468c2d2b561e8440e889d2c62152c9ff965717ba21fc313908d2122305c62b8fe5229640945e38ef922fe370ca4894fb24aa3b547488b13232248ac8b28f6122ce461cae28f8d186a560494894752412575c93992ff210e5ac48a891ed090628f29e2c89d27fe3b64ad5887f2c62189c2a588710f42149c9f193c52632377c7f494fca117228c980889b10623b64ad587a12242150c44e8871113e58c49ff863724be48f46f88ddf1e1a19ec94dd2b31bf53f864518ed92b564c0440e889d0f42228444f854b2c624ffcb2b5301ab9e41b44529301113e51449e05301944e45ac76c8aff231e2ac4779928b113241b44528c572b9e2274ad587a11146305c846930121220a946168fe1009a4a3444f8b3f22de56bc1e1887f128e22049d58cb72a9a2f74b658dc321822b148af94c52412579458995c72536454c51e908b25fe3c14b0e8fbd0cfe4f2499a8edb1b81430676c889d2b561e84a6c867f1dbe4304a7f81332a9e538c128914103ca078c894554d9db222749ff95ab0f4253bca6687bb2cad4eaeb2f91e327553f86ae79301054a227476c95ab0f42226c4188527275a227c31b85551fb63f846168c171146423498090912b9e41b445293ad17ba289c5588ef322d63b6457f918f167e45bc8bf8dc3113a226c44f85550c6e497c41885271fb64ffc561915f054a21c4ad587a11fca3d04aa6822f044e3c14a978e751b2a57b48e7947d24ca4fdca6292090cf64cfc7328e5d1479) (ReplayFast.packedGroup 6 0xa048a1960e9c0f3bf474c848b1c0d3cde79b88a3261e227cb809537295a228479b88a311363dcc713889caa6f221477e8f0b2a6e0b24b698da11efe3afca3555379e6e228c9879701295a228444f84872a6e378444e5537ae02227c2448487295a228433e95371f8220bcae891432212400ca66889caba33bf415f95d11d9a3cdc45197011d320724a5688a1273e09eca3c824d049e59ac0d481f12e56507c94e4ecdae02225c241889e9e6f227c79b97011d32574477e83c11c0d5c0644f97011d9a2292b80c89d2e02226c31185552b695c0644e9701295a22844178efd2ba242f4911889926ba228c1e081c90cfa489c2d492d520064af475d910926b2450c9ca8e711c455c0644b9701113942f685e94ad11423bf4ae881c9078220bc19682bf2a6e4d74451867d02165734b35948103525cacaf494d5113a21c4913967d1dba1a9c74493e107f244248a195f11cc6038c868812924ed57a6a9b95e9112d42f6a5688a11dfa57440e483c1105e0afca9b935d114619f444c889d244e42f496a900322124d648a193951ce25cac7118fc6abd352b4450882f2bd2487a9aecefd2ba24dcc44b9701113957a64068efcaba3221c44f4ebb913e188c75d95d0a95b227ca568de51bba378caf4889b26ba2272af4cefd2bd24bc4af554ad913e57aca56920b1dfa203c40388a308ba070431194d7113659e415292191d321844b139124a433535c44d86231dfa203cada889ca9af57acaf492f11df9482e77e95e91e1657ac0e082bf2416227ca6b92191135535e77e81c11e1652b445195e92bd6227c443880d101639a4a6b94e5090609441268897210a507cac454d79dfa070478595e92bd60afc905889f0c46226c40795b51139562677e81c1299e56246b794d6acf3225c2419678a95b227c77e95eb110e4dcc44b9701113957a6af494ad2bd23bf478595eb2bea221c44f55f5a6e6381cafa8e992286483c8448e9f11363aec44f54ad9bca377444f8de31146226477e8dcf11364d7444e55e99dfa203c406880b100222643168f0b2bd657a477e880f1002226431695eb295a430cb3494ab21ad57a6451845d2bd23af444c862d28fe226c7609567252a4d5444f8e690b5e48c4a434ebd912e227c6e7889b1d7a559c7958e69206a421498c95b5113940d677e81c104a23c341fc9034a8ff3bf46e7889eabd3221c44f55eb9d9a229274fcde31d3d47d644c8181007247d29f6c89f1e6e4fb444f96f5113657ac443889eabd752d4af58896a7db227c9f6888511494fb644f96f51136228441a855527da227431b925d1b8a227429386370b52094412188a3110219f4af495d5243221c4a3f92211f824d749fb85e30f0a21fc7e14dfb8f4237ea9f6c89f2dea4fb414996e3037e527444d95eb112d4fb6443889eadc75b8c78588a1113a227cb7a93ed112e025c44d86370aaa497c2d4905f20e2450c8fb8f6326b95b8e44e889f2dea22842d4889b0aaa18dc92f86a52dc618944508837113a149c31b85a928fe220c9224f619e163d82726d143054a225c23792dc9ec721c4450867d106a44247b18e4b083e39342368fc127ed5b9e8a187892dcd48c67869084a5a34b4445052459142491491852d18ce24b42aa4c7892a9150f6a1e94329e2b3c546dc550f8b1e444a760c89b0a8620c481e54b7835252da85ed5371d294c3e45287ad261e42f2713c89b0a4e20c42aa8dc50c6e49747138ec09bcf488c44c4dab9b56379ca878f48a903520477e56dba8ea5b6c90455259136149c77e88a103825494abd501d9136407492f4efd9dfa221c44f4efd9dfa4b6c8d54efd9dfa227a8d5d1ab1db259240df95ab0f42228441781cd25d6227cacd92c3113a37d43dd94eea3573b64b2481bf2b56228444f889d114646acaa68ed92b5659240e681bf22f6228441792eb038a072cacf889f1146514444e950b147a30b457f8a2722d6463c3d0959b103a2ac47798899167e4a2c9678c17211a370c94692c3103222047cc867d22b221c45ed8fe523c6597c97e8f792be20e8c8a18b132d1648dc9fe8faf1cf2473ca86902f27ee4aec9b18ac50b9a4cfc8678fd6a587221444f52eb913a59240df88a11db256ac8ac8897039a1e3c975846f10e2392c961889eac935924b92889eac935924443889eac93592444f95cf28a24f02ae7c89f28a2573c44f8897113a11bc43891332c92090c1458e772bea450cb30960b200e19d43a0875921d5592644f94512266228cb2482a51fc6013444f889d27fe4a4c2a58ed92b5658c48128bc70f422074b2b8bdd211a221460b909118ae573c7f28a2722d62bfc8c7914b185a4eac65b93c5158a4154945917722fe370c7c6916b15fe463c82a928b167e56ba7c6d49129f649548ca8f8d186a56049488b3f144e41547778aff28ea2c4c91550259db256ac3d0881d2cae4094a4593c92ae24be29e2c88127894eae76c95ab0f424a4c40e889f114622749ff854b2c62595c31388712c9244cc7f1804d110a0a94ae78e7706aa4eac8778e8501e63d049308edf05de0bfc115822f1efe094497d95ed260e3cd4b10924121b63a64077818d04f6437c0b993d2a527227ca288c2d1db23f8cae78b3f144e45ac57f918f15623bcc94595af22de592444c88a3211a56ac44f888522660a9460b909118ae3bbc9498f33196e44845ee96cb2182))) (q (q (ReplayFast.packedGroup 6 0x4fc645182432d4135466a893f1113650dc01c833503920604076953f113e093478c824f1ade1554a639343279244526a8d637052607246a88d55259a0274a63821304f53a76562889b2dea2bfc74e53eda7da3cda8b3d1e322cd425e8f188a50782425aabfd1e32afd48368f190969e8722144524f07a3c63c1a8cad1e3232945968f19164a2c7478c8b15465a3c651928bed1e322f958ae8f1962aaa3b478ca8e546ba3c651aab0ad1e32c294cee8f1933aaa7f54fc4525489a3c652229ddd1e327754c968f193249f3f478c7cf5123a3c6448a85bd1e3216d55fe44e88a5078255fcb1b8d571e86060401c88a10526483444b809726e65bbca1a88a31ade48a48d9520d914a0f04a8592a5114609449068d531ff955fe44e8899114222941e081c9113e48a4451920d0486221c16882d32afd48a633e88a50782400444f854b03920a4c914950b28ae355c44b80972dde09ec128912f04a221c4417867d23623ff478c8e6f200640ec8ac8393065a5b4c072953305bd44be897943ca453221c44f5097a12e2292a1ec89b106e21c4a1e55dba642463c44e928b254a576a7a1c8a51e8622841e090012452226441082431146094441788a10cfa226444f8697246e152c35e86ef0dda58ec3a4924d0ea23dd4440943e9e8722941e091291aae07241498279013a5852914c8a52452226c4508335021620bc0c08039078244a46ab90010cfa3d0c83b91cd1ffa5734a8e8f1924a64782914c8a524520e4c8935229857e2292893c8a1114a0f0489390b7200220d444f8555114a090c451825110e6228444f869724524b44942889d0c6e492c6f185b708da49226f1c51b1bc6229444f863723ea375420f93ef244a379a8fac8a50486228c44f91f5201a550a8fac8a50486228c127824d04a20f0444f91f51d8a4aaa942c8a10d2e21cc33e880b250940063c790012dcd3f6645086970d6e221c91b8f0b1fb1429645086970d7648dc8a18f0b2149478e442889eaaeb30b484695749cbf397c8f18e62a81b225ca06889c9d1f225c2498e8ea3eb0e4cad591f51b15354e6a98d5503b655fa6abcf151aa2355c04d96eca22b226c88a90951d26543a783c8a511463c1c9065129910e227a747c89d112e386c7474ec5ada63f0476252cd821e02749664f15878250827e4d4b91f9145fe128870d245d5af644e8ddb2d7956a614995bd8f1e56f49f24f2f913a21c479795a8a293225c44e846f202256a2b1cc2bf03aa58e444f56cfad9e2272a9ad2fd03be0774a9a52ab913645f444e88730c6e4aac8a453e99bba4fa2a19c8970c86149c74d9432a59f4a2c96756f5adea3cda8fdcbc7212247ec8bf51b9914606848dc4da7812e50d28d9c899030200e419a91b31b4e3c548944e5f8726397aad5cf372b555bd6b7a889ea843508477e960f0392227c79b95ab26be20c47b888a31efe0944126824f26b645ec1a491ef11324c1c31393e7113a21c4293863728663d4483b8f3b256637ea7bfcf7111464d7c418889f1dfa0724b0782c90aaa3cdc7bf82fb06020bfc44e85270c6e4c64911911522f648f4889907727b63d5c15294e3299e4ed41124f57913a149c77e81c9112e3d5c7c590bf1c4a582a98ccf371dfa227431b88310aaa56ac3d08899263222849d18db52c2d4d6eb698efca76b07849da53199e6e56ac44e96312baa3b3c8018ddf26324d6a7b8cefd2c1e0b240e482431ee2381c7bf815b11320bec17f91c92c9d381e44f862726be583c7038f7129723f26b1e889ca6bf3bf4b07889b2da63cdcad58efd2c1e0b240e4889b2446226444f854b0c4e1e847bf8873113a4d7cb188fc91dfa152c3138e0726e63dc444b86391c753f2645193a310fe4ffc4508fc90cfa400c4178ecf1102456444b93191cca538c1fc930926b24abc708912b28264e0c71787df2c8e3cdcad595ed1ca21bdc3658e4b2b4222c42e690ceac1f227c442960f1136227c6b6889d0c6e40726b6cf372b561e84b07889b1ada227c2aa8831271e090c451824d04a245ec9a682a526223bf40e4889d10e24ffca6c852727c63c0c31b94331ede5a5c33f954b1b6a3f6c79d84592c4e3cfca92831d06320c8caaf8e992152079406f8e6f21e239946d188811fd14e3e79b960f22f64d34152931111363bf40e4889f2b564e3c45187a11062155444e887129b2149c31b867f2af6497c7ed8de5217e3cfca7181e12abd3796451870d0ee63cdcad58de31bca552a9c7cf372c1e45ec77e81c9269a226cad5828b271e028404f8ffd264a58ac439819d249e2274293883128994d36b07889b113e225c418889d24024f8c9a64db59e6e56aca5c9652a12f0afca8e53119e6e583cad5889b26222272b07c89f2c1e425c6da95a7299936d677e81c9114236d41528dcf2c8a3dac9a3889905a20b4ca6a959f2152398c78c92e3235e46ecaa754cdac1e227c44e93ff10e23cdcad587a11dfa072433e882f1d9e548ca6694ef110253e474993191cd654a4b4884591fd2226408591151e320afca40946a9fd33cdcad5862707f221fc7f484b4a12f583c44f8efd212e228415f9644a12f583c44f889d112e1e3c2418f372b5621c49ff90971d2a42c420e91d52a423e9c36695ecac1f227c4518e0704860a2c77e81c92c1e227c4518efd110e4dcab07c89d113e225c31c8f372b561e8477e935f100e) (ReplayFast.packedGroup 6 0x52d4aea889b1dfa4c0c45093691f8239ac1fe88a12d1a512c41095a307261a5c41788871dfa025c44096fb052619f4a768ef7049e3c64b50953501ca448c8528d511fb25a8c43986c7249a1d2417687f90dda1bbc70c87512d3e50fc70b856ea9db53b4a3555ffabfe374c79755ffabaa226caff93031df957fea028edd113a5becaff948b2436598cb46888726f239ac77e951d058e0b1478c91f9052648baa8ec8710c72221cb4696fb1dfa5474aea889b2dea0e4c23788712df63bf477b8f192d4259940728fb32d9e3f72a8ed51d28d64d240e887cd24bd5b3eb679116acc72084408889d0c725a34aea889b2dea0e4c3d98e6b2df63bf4438846f2cc621c49bc8e6b110e5a34b7d8efd2d42567c9a481d10f96497ab31d51d2cc63c64b3295f301ca4acc7ee87cb2739497e92f907eabab2274aea9725113d48061529201112d575644f8887113e18dc2aa95d52386228429388312df63bf4a5a8293037e225c785846f1b8a3a6c44b846f10e23bf414986370aaa20c4b7d8ef7259a5964ade867b286639949ba93811c424a9a74dc2812a7609e492f867b0cea39949ba9381254e3a6c74c8f531ef53aa67549703259a41fa6e2c89708de18dc248841b20225c0c966953aa4bf450c6e055d5abaa227a8e1d1c324be4c0c77e525f913e18dc2aa925f1b8a21c4b7d91c31132149c41895d51f82378495d965327023b3c387933d03524f3ab29d6532e1e1fdc15c839301da5a8a8e1d1c30d463bf414986a7039a46c444f852710625beca8588710cfa225c04b913128ae3f049ba8ddf29f24aec0779710a387227c2aa852710625bec9dd91c31bb637646ea87af2cae0cf41c9887127c64aec786933d05720c3473d51c3913e470c418889f0aaa548c40895d51f81548e19e87fb2a46470c44f5523913e4e041c98527106221c4a9192bb05720c34aea90cd1cc946c6443889eadf75becb46889ea77720bc816532387823c5499193ba9ff33fe478a53bb87823c5412183971aa64eea7fcc09b1ff144a678a9129078207241498d572362225ca6a8279013a3ff4783950b1139407e80f96daa9ab44a48d88897293e4a9444e51b187823c548d896ef296a5a84abf55abab565bd4a6a92971cbd58e61e096389ba337546e88e96a2cb45948b34ddf8a7e377a8bfd17f27495af66e996bcaa0b541444f503da07a226aabfd57f1e293fb67f68f149ab309346ac56fbadf63c528f1c2c723c6470278acf151df93bde1288ef6abb7542c51e8aaf158a407c44d8c2d0486305c8468b3f293e2bfcaed95af2642463c778916f2796370c41795ab112e19f49598871113e243465192cd196e2264589922b2db6514c92a918d22c63b544438c56a2c7458ca58919119923e74a0c953328aa030c97f903b2b0e426c8a98f391ece4d2c62b95749aef4fb4651889f110e315c6168243182e42345579321293e4a9451e8ef11aee45c459f93672b5e56ac44b890d1f0e3e946e1938d17b60a4c58988990cfa4acc12792cd15fe48ac815949f121a19f49598ac5284a227caea82b9072620bc33e88711132189c7e488990c4e149c2a595ab0c2a122424e8fc127ee0c3490b96a301de3d2c92d903f0ffe3bfa7e4cfc92c7a4f54891906127023f0417690032e563e4ca5b502ba03e5b6c81592551daa458caba90c71b5656049488bc72a6a208434b877b080a58447908fd90d8d4b36966824d2c994b3696682431d4e227a966d64d11464b341398e9924de09a41388d8504de527c44f9421012e02748fc88971cde4a94b3288a1237a527c1399421012e225c23788a32cca21c444f91f91cde4b3474c90e328925bd49e390b30d3e156c73488a31cde599487194491f56377474982c723c137766ee887108de0604a514fab91463eac44c4e69a43639a47ba8e690a3e0604a514f7591320ff4410860b1ee946f68de8ffd27e2591444c8f1d289146f6a108097112e4a9445088a32cca21c444f863923f239bc04e8b3f1d3246f444b92a511425c2c88693ed030200e49c9833b29ba4ba48ee8e0d20f635e2b85ca3b2e164fb457f918f185a305c451908d112e4a945ee88a123f6370c8488bc72cca22645578ef1251656bca4894fb24aa462caba958125222c4c91594752db64d5c80f93e9158946f644d94490a4e155441893e30f5e19ec3ef925f237a3becb72518b9daa462c8b18fe5232a32dc8de933b22f957ce734851f01ca0e4c7ee96cf222d528eb7a94a3273b5b3c9ce54499136512429388312be64e029e3ce6f113e5bd487195ff27024f1cb4e4f1d913e18e495288a12c8a3c7478988711f6e4dac78b50b3a1c6227c23796650c7239bcb4e93c72bfe522c76e921b01ca0e4c7ee96cf23a13ece28f87cd1f654f1e9e3846f21664d02a24c6391136512429388310aaa3974889925f1cca389489f517da7da03941c9917d1fba0e9ca648165014647748278337289d5326053817f030e5322b72d3ed26765084072839322fa5b94b518fdd074e3ffc6df83051c1a363c0b7818721d146468c89165230e459e8b38f60a59b09cc966824d284205648fc52cd9d4e227ab26d68d113d5a860ac8f18a93f094477b4db390e23ca29b5c80726d535468a1876904f54fc644f93f11aa236cc0e482932c6e527c44b86392d420b4cb2691f9259a4944b2c95a920ee226c33d91f12479)) (q (ReplayFast.packedGroup 5 0x5beca858897012e227c14987a10cfa20bc443854b103a40b4b1881cd2cae44c4a2b557faafe226cb1c9129114158e6abf889b2c720f0444f8f151146090c79688871aa53cb645182431e2a3cb48dc959e9e5b227c4518f2d114207544439322aaff2274438957f2c6e594444b94b51e29594644f96512026227423793e31eb55946abf83c11e2a594444f83c10aaa3fb4809889d0c6e3c546ab96bd293e4b34b3295a91e2637043e7903c9aaf3c54abf8897296a221c44f5651913258dcb288d571ade4804b5656bd913e5af444e846f2afe07541e08fed0c6e3c54a9d9011078252e49065011a02255fc78a96372b9140468088f0d1d1e503474c92a89fdb0f0445182431fda21cc7cf4fed914655fc0ea82431e2a0f047f688972a76227444f8527264a3f348a45013aafe075444e83c1113e3c5480996392afd404e45182431fda225c237953b202615cc99288711f9a4522992c2430782227c78a8d5326464c944399348a027227c31b8f1520263aa4921557f91424f04451889f113a18dc1e08f15225220dcabf94b90aaa19f444e887120024ff4a85889724ba49e49109549293e5bba754ce9911ae3aa27adc89b0c7a22747ad8dd12701480690094b9212d3c4e7898d70a783227c9e081c50396567ca7188872df6090c78a8f0b291a5224a658ff8a783227c44394e31e164f02a71c8972df6542c44e4f2dac6e0f041218f15051e354c79694e303b20afcb154f2d912e0f041218f151aa64c944399129113620dc44f8f2d113a149c75590991ce219e4b1594651d713f7e44b889d08de18e46e08fdf10e2474433d86751c36501496e91da9eb3438c44e968d110e3d6444b8f0b1dfa025c14993ed23c62f1ca5a8e5911425bec9ff88990a965becb6c95051aed5b66aea88992df65b6480193bb2bb5478e8f1827925fa056c9fd5505903a1e84b1896569eb35bec44e8f59037e542c4504f59913a396444c8f59297254127accf59113a3bf41498e5911323c2ca288ef708de56a46d98f431cd64e04a824f43adf63d0c77e829327da22747ac8f0b28a23bdcad4846f1b664a94450966510e218e473a8f191cde57cc4438e4d04f5514644382789eb3227431c8efd1cb222642a58e99013a026c966965b2c2a189c7ac565b9dfa3d0c04e92cd2df6567cb2d94511ab2369c83f4ff987263fe485b91e3058a5aa26d3c67f2286370272cce591b4e225aa82c6272a093966871968d07263bf41498efd27da060403b80391cb24a640769339238a2274a5c80ad0c723ba43138dac9b4f3bf401c81810526369a871d6fb21c65becaff93ff113957fe785968d110e57fc44b8efd1dba) (q (ReplayFast.packedGroup 3 0x27444395d5296a225c0df92cd2cb658529f6cf0b1e2a57540df889f110e52d49f6889705265bec9f2917f04f6227431c846f10e259947ef8f292dd652e42da93811c9a39acaf98f1aabab55fcaea908d1e2a4c0c44d508da11a227481688a0a11b228433e96fb211a227c78a8293113a221ca858897012e4f047d792b32286527c785827ca783328c44f957f110e315c45093c1182e30b4aea8e9d27da2bfc59f8ac5113a5beca858a3d2d924b3c6e1938d17b6438c5e393672b5e5244589922b112e3c5444d93031eb2506496f94fb24aa3b549a89165230e52c48c98cb72aea56acac08aaf203e4a42816cf152afe) (ReplayFast.packedGroup 0 0x113e5a349f68f0b113a227c78a957f0136)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088000800000000000002000000000000020084020000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088000800000000000002000000000000020084020000460000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088000800000000000002000000000000020084020000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 77, 86, 91, 101, 157, 215, 231, 235, 251] 0x800088000800000000000002000000000000020084020000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
