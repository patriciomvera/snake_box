import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x20238440861)) (.fork (leaf 0x1d22a452889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023c4688b1)) (.fork (leaf 0x19e27c4788b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdbdb024a)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1d42a835) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbdd742e6)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x5702e)) (.fork (leaf 0x17a2744a81d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf4de2258)) (leaf 0x1a233c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c678c7)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe65c5388)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14622c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x121892)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1422741081d)) (.fork (leaf 0x1822844f891) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe619431823) (leaf 0x101dfc260)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1b42682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16625c49883) (leaf 0x146685286))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe0dba24c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11f80e)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1322240c809)) (.fork (leaf 0x17e27c4d897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb4d62234)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13e2744d893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xed5d3254)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15a2744688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd45a1246)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x107607262)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c23646b8c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15e2b45582b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63dc798b3)) (.fork (leaf 0x14224446889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12681c)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23a4728a9)) (.fork (leaf 0xee1cc33857) (leaf 0x13c848))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x11e80c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf8dea25a)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021c436869) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb0d5a2b2)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722644b889) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe95cb252)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15226444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x620bc1682b)) (.fork (leaf 0x15629c51883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x103e003fe)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1fa3746689d)) (.fork (leaf 0xde1ac3382f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1622b45288d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe3dc024e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x120810)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xea1541a815)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfedf63ea)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce31c53867)) (.fork (leaf 0xea1cc32835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb8d6a236)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17627c4d81b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf0dda256)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15a2744680d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd7da8248)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xba16c2684b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x10a60d264)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b435865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c440871)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f63d479873)) (.fork (leaf 0x12223c46889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xdcdb224a)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf21dc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbfd782ee)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x79072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12d8aa)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x2023846c8a1)) (.fork (leaf 0x108a0f) (leaf 0x13783e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x110197) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe7dc8250)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18628c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xced96242)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x15a29416825)) (.fork (leaf 0x1822844e891) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x102dfe3fa)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de39c578a7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13a2644a893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc758723e)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xda1341680d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1762744d893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xeedd63aa)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15a2744888d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd5da4346)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xba15426845)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x151872))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1a228448889) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdfdb824c)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de3b47586b)) (.fork (leaf 0xfe1dc33857) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc357f2fc)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x12620c09803)) (.fork (leaf 0x1be2844f897) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x10615d) (leaf 0xfadee25c)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61cc31833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb2d5e2ba)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722844c889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xeb5cf252)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13623445883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xd259d338)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x105e04262)) (leaf 0x1ea35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba354668c5)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x128820)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043f879) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xcad8e240)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xffdf83ee)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21d432835) (leaf 0x125643274))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbbd702de)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x85)) (.fork (leaf 0x17a2744d81d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12c828)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de39c678af)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd9dac248)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xba16c2a853)) (.fork (leaf 0x15229c52889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x133836)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xea1cc32863)) (.fork (leaf 0x1d22c454889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdc5b124a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21dc39857) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11d88a)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x6a054)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf5de4258)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023846f8d1)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1a233c668cb)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe75c7250)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14624c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xcdd94242)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844e899) (leaf 0x168eca592))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1025fd3f8)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c23746a89d)) (.fork (leaf 0xe21bc3584f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a626c49883) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12781e)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1021e434839) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc658523e)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x19222424809)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfcdf225c)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17627c4e89b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xee5d5254)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a2344580d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd55a3246)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1328b4)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b43584d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3345688d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1a224446889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdf5b724c)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239464869)) (.fork (leaf 0xee1cc2b837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc2d7e23c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4b88f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12e82c)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca31452865)) (.fork (leaf 0x1e61dc39863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb1d5c2b6)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422644a889) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xea5cd252)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1922a444809) (leaf 0x140850))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xd1d9c244)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1662ac51883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1318b2)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2c45682d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2744c895) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe45c124e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc9d8c240)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xee15c1b817)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431843) (leaf 0xff5f73ec)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ea1d439835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xb9d6c236)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2744d895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2b44680d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd8daa248)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10ae0e264)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21b43582d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2b45588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16224447889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdd5b324a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1dc39857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc0d7a2f2)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x610a212422843084)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf7de825a)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021c43786d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13225c4a889) (leaf 0x14685c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x129822)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x7e0dc17827)) (.fork (leaf 0x14e29451883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1035ff3fc)) (leaf 0x1e635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1bc35867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2b4558a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148689510))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe35bf24e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63ac658ab)) (.fork (leaf 0x104a07) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc7d8830e)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0d40e815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xfe5f525e)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239c638a7)) (.fork (leaf 0xfa1d439835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12b8a6)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2b44888d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xae15429813) (leaf 0x124818)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2b452825) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x109e0c264)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b43282d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762bc558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f63cc59873)) (.fork (leaf 0x340580a012223846010) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe05b924c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f63b4758ab)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc4581300)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x18620c21803)) (.fork (leaf 0x1be2fc5089f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11a804)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1b22e44c889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12a8a4)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da394668ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x123816)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x106605262)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde19c2782f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3946a8c5)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2744a815) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe5dc4250)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2022043f841) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xcbd9031e)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1c22844f89d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x130830)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfa1d432855) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xbcd722e2)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x87)) (.fork (leaf 0x1ba2f45089d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4768b1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12589a)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d22a453889) (leaf 0x153876))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10c611266)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xda1ac32863)) (.fork (leaf 0x1722c454889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdbdb035e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d239c728c9)) (.fork (leaf 0xea1942a835) (leaf 0x13b846))) (.fork (.fork (leaf 0xae12423843) (leaf 0x11d80a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x5b036)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf55e3258)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x116a2b)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee39c6b8c7)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe6dc6250)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x18622c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xcd593242)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844f891) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1025fd260)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc35867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a625c49883) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe0dba372)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x106a0b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11f88e)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x15222414809)) (.fork (leaf 0x1be27c4d897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfc5f13e0)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb5563234)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x13e2744d88b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xeddd4254)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e23bc758af)) (.fork (leaf 0x19a2744688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd4da2246)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10760740c)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23646b899)) (.fork (leaf 0xda1ac3282d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63dc79873)) (.fork (leaf 0x16224446889) (leaf 0x144681286))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdedb624c)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23a4728a9)) (.fork (leaf 0xee1cc33837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x11e88c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4d897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf95eb25a)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239462865)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb155b2b4)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe9dcc252)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19226444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16629c51883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x131832)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe3dc037e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021fc3783f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x120890)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xff5f725e)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xea1cc2a835) (leaf 0x13a844))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb956b236)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023fc778df)) (.fork (leaf 0x1422744d895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf15db256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de3ac678af)) (.fork (leaf 0x19a2744680d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd85a9248)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x10a60d418)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21b43584d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc568ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x14224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdcdb2362)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf21dc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc05792f0)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf75e725a)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10a16f) (leaf 0x1378be))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23dc798e7)) (.fork (leaf 0x115197) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe7dc838e)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xcf597242)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xea1941a825)) (.fork (leaf 0x1c22844e891) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1035ff260)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21bc2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2644a893) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe2dbe37a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x102a03) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc758730c)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12f8ae)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfa1d439855) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11b806)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x110a1f)) (.fork (leaf 0x1762744d88b) (leaf 0x148860))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x12b826)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de3ac738af)) (.fork (leaf 0x19a2744888d) (leaf 0x141852))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd65a5348)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x10960b414)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1b43284d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62b45588b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1a22c448889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdfdb836e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63b4758cb)) (.fork (leaf 0xfe1dc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc3d802fe)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x14620c11803)) (.fork (leaf 0x1be2844f88f) (leaf 0x14b866))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xfb5ef25c)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb355f2bc)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22844c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12a824)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19623c45883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x105e04406)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 5 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da394668c5)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1458da))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1288a0)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043f861) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xcb58f240)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822844f89d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1005f93f0)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21d42a835) (leaf 0x125643484))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbc5712e0)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7)) (.fork (leaf 0x17a2844e895) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e27c4888f) (leaf 0x142854))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12581a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1338b6)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xee1cc33863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x19e27c4780f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdc5b1360)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d239c72869)) (.fork (leaf 0xf21dc39837) (leaf 0x128649276))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbf57723a)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x6d05a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12d82a)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2023846c8d1)) (.fork (leaf 0x10116f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3ac668cb)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe75c738c)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x18624c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xce595242)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xda19416825)) (.fork (leaf 0x1c22844e899) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x102dfe260)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c23746689d)) (.fork (leaf 0xe21bc3582f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe25bd24e)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1021e42c839) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc6d8623e)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfcdf23e2)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf21d439855) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6565234)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e2744d81b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xee5d53a8)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19a2b44688b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd5da4246)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b43582d) (leaf 0x110619430))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762b45588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16228448889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdf5b736c)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239454869)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc357f23c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x11620c05803)) (.fork (leaf 0x17e2844f897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x12e8ac)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61cc31853) (leaf 0x138840))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb255d2b8)) (leaf 0x17e2bc558a7))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xeadce252)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x11e23445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xde1ac1782b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x105603262)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1da2c45688d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe45c1380)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2022043f87d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xca58d240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xce19431823) (leaf 0xffdf825e)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba56d236)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x5)) (.fork (leaf 0x1ba2744d88d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf25dd256)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19e2444788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd95ab248)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb215c2a853)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x10ae0e41a)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b435865) (leaf 0x134838))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1a224447889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdd5b3364)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1dc39837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc157b2f4)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2402803004003004)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf85e925a)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021c437831) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1422644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1298a2)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19224444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x122894)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xee19c1b827)) (.fork (leaf 0x16629451883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x103e00260)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa3746a89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x114621440))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2744a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe35bf37c)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1021f43685d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc8589310)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xfedf625e)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee39c638a7)) (.fork (leaf 0xea1cc32855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb8569236)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x17627c4d88b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf05d9256)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb615429843) (leaf 0x124898)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2a4538a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x109e0c416)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646a899)) (.fork (leaf 0xda1942682d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e634c59873)) (.fork (leaf 0x16625449883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe05b9370)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f63b47586b)) (.fork (leaf 0xee19c2b837) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc4d82302)) (leaf 0x1161b3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x12222408809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x160eba572))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb4561234)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xecdd2254)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13a2444688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x123896)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150870))) (.fork (.fork (leaf 0xda19422825) (leaf 0x106e06262)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be35c678c7)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2644b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe65c5250)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x12622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xda17426845) (leaf 0x121812)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4e821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1308b0)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfa1d432835) (leaf 0x126645274))) (.fork (.fork (leaf 0x105145) (leaf 0xbd5732e4)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x5602c)) (.fork (leaf 0x17a2744a88d) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf45e1258)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023c4748b1)) (.fork (leaf 0x15e27c4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdb5af24a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x10ce12266)) (leaf 0x1be35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 12 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ecc6354ff79f6631a27cbcf9717093fd67cb8b829fe73e5c5c04ff19f2e2dfa7f7cf9716f93e1e7c38b769fdb3e1c5ba4feb9f0e2dca7f4cf8716e13f9e7c38b6e9f0b3e145ac4fe59f0a2d5a7f1cf8516a93f867c28b529fbf3e145a84fdd9f4e2d227edcf9315ed3f667c98af49faf3e4c5794fd59f262bc27e9cf9f15a93e667cc8ac49fa33e645614f9b9f362ada7c7cf9b15693b8e5538ee31f1e2a627e7cee315293f364be85469f9725dc03b4fc98716261a7e3c9511f8b1c8c4394fc38f9a261c1d1836e9f830e041b84fbf85f63d827dec5f30cd13eee33785e50c893ee62e085c313293ede38588830e753a0e7418f609f6b320c3928c849f6731947b78c669f6305744c04faf92fe191450886429f5b23a443d4fab959a2b3c772c53d00ea26127c5c08713053e165a68f6d169d3e1e5b58b6d1f2b17dc4c0810313053e465ad89c916b93e365c38b891f13049c099897f0c2226027cbcb791eea2dea7d2cb3b167227045884fa981862c927d3cfa7166a2c947ce8fa71f423e4c59a8fa915ce2bdc5848fa71f263e7c59a8fa9166e2c7458f8b11160a2bd47d28ae49f3b2bec4df8afc9f532c9456e89b315bd3e9e7d38fa91f262be47d08aeb1f3a2b6c7cc8acb1f2e3e247c68f911f2a3e1c7c28e351c66296a7c2cf8514d13e1e7c38a769f2b3e545404f919f222a3a7c6cf8d153d3e267c48aae9f2f3e5c55e4fa99f263e847cf8f991f362c345878afd15ee2b9c5748adf15ae2b1455b8fa91f1e3e2c54b8a9915262a1c7728a849f532a9c2cf8aa29f4f3e4c7d08f9f16422c8c5888fa316122bdc5748fa595aa2b344d78ace9f472c4457d89b915f93b8e7718a831ed22a12771cf8b150d3e4e5768f7315dd3e867cf8f9d15b13e7e7cf8fa11f263e3c7c58aa915562a8c54b8a9915262a1c7718a849f433e6c55c4f9f9f322b1a7cecf9d1f363e5c55d4f9d9f322b227cdcab11ee22aca7cccabf1ed62b027cbcf891f262ab27c4cf8d1f122a727c6cf911f1a2a327c8cf951f2229fa7cacf951f2e38cc7188a589f2f3e145334f959f0e29d27c9cf891f1e2a6a7c4cf8d1f122a2a7c6cf911f1a29f27c8cf911f2638c47178a569f273e145324f919f0e29ca7c7cf891f162a227c4cf8d1f1229ea7c6cf8d1f1e38bc7168a549f1f3e145314f8d9f0e29c27c5cf8914f23e2c7c68e2b1c5229427c6cf8514bd3e2e7c38a6c9f133e247c58e2d1c56294a7c5cf8514c13e265378f8792f629aa7c2c97714b93e0e0048a0f00153e060048a0d00153dfe0048a0b00153df60048a0900153dee0048a0100153de600489e700153dde00289a5000d3dd600289a3000d3dce00289a1000d3dc6002899f000d3dbe000899d00053db6000899b00053dae000899900053da6000899700053d9e4be897913213d964bd8977131d3d8e4bc897d13193d864bb897b13153d7e4b9800a9ebb25c40054f5b92de002a7acc95900153d5e4ab800a9eab24040054f5391fe002a7a8c8fd00153d3e424800a9e9b211c0054f4b908a002a7a4c739000d3d1e39b80069e8b1cd40034f438e66001a7a0c731000d3cfe39780069e7b1cb40034f3b8e56001a79cc729000d3cde39380069e6b1bf40014f338df2002a798c6f700153cbe37a800a9e5b18140034f2b8c06001a794c601000d3c9e2ff80069e4b17f40034f238bf6001a790c5f9000d3c7e2ea80029e3b174c0014f1b8ba2000a78cc5cf00053c5e2e680029e2b15740034f138ab6001a788c559000d3c3e2ab80069e1b15540034f0b8aa6001a784c551000d3c1e2a780069e0b15340034f038a4a000a780c52300053bfe29080029dfb147c0014efb8a36001a77cc519000d3bde28b80069deb14540034ef38a26001a778c511000d3bbe28780069ddb14340034eeb8a16001a774c509000d3b9e26d80029dcb13640014ee389ae000a770c00709aa001276fc00709a6001276ec00709a2001276dc007099e001276cc007099a001276bc0070996001276ac00309920002769c003098e0002768c003098a0002767c00309860002766c00309820002765c003097e0002764c009097a002a763c0090976002a762c0090972002a761c009096e002a760c4b300113afe25780089d7b129c0044ebb894a002275cc45100113ade22780089d6b11340044eb3875e0022758c3ad00113abe14f80049d5b0a740024eab85360012754c29900093a9e14b80049d4b09940004ea384c60002750c26100013a7e12f80009d3b09740004e9b84b6000274cc25900013a5e12b80089d2b044c0024e9382220012748c10f00093a3e08680049d1b042c0024e8b82120012744c10700093a1e08280049d0b035c0004e8381aa0002740c0d3000139fe06880009cfb033c0004e7b819a000273cc097000939de04a80049ceb024c0024e7381220012738c08f000939be04680049cdb022c0024e6b81120012734c0650001399e03180009ccb01840004e6380be0012730c05d0009397e02d80049cbb00c40004e5b805e000272cc02d0001395e01580009cab00a40004e53804e0002728c0250001393e0028023000d39360028021000d392e002801f000d3926002801d000d391e002801b000d39160028019000d390e0008017000539060008015000538fe0008013000538f60008011000538ee000800f000538e6000800d0005) (ReplayFast.packedGroup 6 0x457e320897ea2bb0c244c3515b93023c847938662a2b324f423a8988a2af16b478391558b723d9a8a9c98701620e9c1b951518332066c7b0514f927224a28a6c6d9047a25fa8a5c40b082a264a7e4c3891f9216328a4c9b103b9451e0fe80e703bd45160d581370492086a8a1c47b0402076a8a0c0ff03d944fe0cd8066a27b1d243a58f62a2770f3c1e68f60a273103420b8992a26f26143f18a3d0fc93c1e2d68f070b5144d63ef8984a26711bc1dc84649d1707b40f98e8b226307fc7b2512f8b92172c4ca512d910a220443f88831ece17142e38994a25736b44438daea253407419e9127903a208c7b3512591921d1445b512383b226b40ee51218cc2260284bc495212d447e2988586a23b3a247b2511ba1a621ea88cc88f1116265288bcdfd094237fa88ac5f51ec5441e2179106a22719a450b8666a2231bb486f510f89060c9a886c9cd02c5412e444888d1329395683a8920a0cb14dc4c250dd8e8a1dca729c9831ca6437272bcbc317b1394660782031821394e01a803b1ca6394472b803920ca395401b897f21f6419c7b88f6911a2412c8798984a217182481d50dd806e25fc46890dca21316ec2de90d2a1bb00dc72a8e53006a00ec7b48e571ee200e472890dd1305441e14a82daa20b16642d1858ca1bb41944c0897f21f6419c86e90f31309437686e8247219142ce50c85b2a0ff1f9c4c24efd9dfa3c647b150538772414a830c72311f2415a728ce51130540c623c81dca0ef21d452088789e373c6c83b50bd8bc2175a881c5f510e543f63df90fca187377c7be8de0a10317cc7b34e519ca6395401b897f21f6394401c803b1cae42044bf90c312fe23444bf8841130e141437685652206182c85a89fd215242f2861c8d112fe417c2f3898713fa42a486190bca10300dc4bf8e551ca6420481886e721f24182818ce53006a00ec72b9067215227f44c350fb8daa1b9c87c9060a187210478290c301964322881cf051e1a16d287cc9e30439420601b897f006a00ec72b8e53130e27f484050599e164162728c037007200d4730803b1caa395c7288e5321f2260488189811ee2091c4bf90fb20e640c47ca907f218e3c344689095216642ec7b35103848e432287cce531caa00d401b897f130243e401d8e5720ce42a44fe8986a203091c83d50ff9a4a0d4469350fd8b7a212a87dc9810202091c83950f98daa091c83050b78be616ec2de90b6a0e31b5483850f585d6117a825d09512fe14dc298904b0e1243d47b38f630cde182432150f5a12a14dc87a50f7924a28dc49450f58a62412c3848f630bb23d9a879c98706e627e41b750f18c1e22e2877ccf91a1943b630788f30e7e22e2875cd6b1ef635b2874c8f3117d436670090d8a1cf261c17c836ea1cb27ec23050e38772117286ec97f0daa425482587090a6e14c486e50e1a15a423c43b50df8daa15944b4861921121b3286ecf631ece184c85a50bf8fa641aa860c5750af6430485f50dba18a432c43b5091a122382a86cd0911c11427684e8984a1af220443f8994a1ab18242fa9042a1a7253c4a58994a1a31bb4379907b1305433e23189e108b5433686085aea1973d0c7a38770a193087c4ef821aa18f1b542b28588a18b3cdc79c8770a187422c85886f31306065c10d50c1942e16c285dc97f0daa42ea85fc5750af616ba85ed02b0e7e1dd285dc619216942e64b2894f0dde25d285bc87710e6223c4a78994a16b25fc3208f270c7d42b6856897ea1671c647a18876a11f423c4bf50b19082141484250af8ac2149a856cf2d1e5218f2855c5e71ecd42a641990a786e2261a840d081130e20cc1b850a588e6428e0ce845ea1431a2c2eb509f88e6117a84ec32b13da0cb284dc6710cea265284ccdad07e236ba84bc19d08c942563b98a450ee1424e40a8994a12338147bf8e06a11f3c84791863ca11b19543299084a117141484150898d321a5c7b150758fa241d2843c96312e942162d48a210b55420e37685650b51420636a85650b0d41fe4c3883320fb27f41b8507b835e086a83cc60f117d41de78b863ea0eb1f3c7b1507382ce2602838c6e720df068c10e506d8cc228ac331506b86de261a834c7ad0f5e2652833c58714421612832c83320c70dcc4c350618dce40da82fc97f0c7e28ac31e505393120674829505d930e20ac419898505e20dc282dcf1320b33d247b350578f3e29143ce50558e1e24e442c501fa03e2612829c47108c141467bf84a8a09f093c112504d92fe1b5430c9046a0971cf4824c7030ee5411e4bf84ef11a218fa822c981020210c47d850439eda1a4c2ef85d6a0832624349903f927e248a81ec22f0346088281dc9810bea198281ccf6d0bbe18542eb5037832e089281ac34f06963d92819c609203540c647c88fb205f05844c0502d8f4229043d2502b8f621eac7b350298e9a23a43ce502792a22622812c49308b5408e24b8982a03b202480e5021860a0c1c7b0501f9e821f8c80ec80d1ecd406e2fa85d6a03326043358a290cc9405e1dc8949201d40564c18495010607b2809c9e50d5d404624a845aa01f1c34441885aa01b1f043e28f62a017116c804c30105fe3d82803c98303ee273c0f94f41930a1f7c7a087e2a00b0bcc1778f60a007261c1538fc0a0030b7416f8f649fff389c71b4fb39f6631c27fecfb318dd3fee7d98c6c9ff3)) (q (ReplayFast.packedGroup 6 0x3dac0348066a593261c1c091e6a58f21041ba51a99ede46a2962cf6d076e038406c52c3871241928d3c97f0ce6469a960cf6b013601fc03352bf92fe232c2f68644a3233dac8c852bd9ed615848c8514983fa039c8a49146a5773da48c950bd9eda42f295ccf6b0106019a896cf6b227d453e8a78988a25f21fc440912f22594ade7b6812b01fa0362843cf83210d442e8858980a56b210487352b39ed642ba85ccf8321713eb614782911f593eee7dd897ea56326241819010a06f08bc81b4fb79eee3eda80dcf6d203540ce7b69032a55f2cec2df8b38a36302ac7b5808105da06848d852ad88663e0c1d284b4a557162450e858ea55308744ea8220a54f0e1c7c0841509614a964bf8147138a0522951c5391ee61ad440f855ea54311844c44f1b9e3625fa94fcf7301314a763328980a53711844c4529988b626227bccf790df54a5e3338980a52b19a44c052938c8e25fa948c32713094a3e7b786fea51b3dfc4ad528b9eee1cea944cf8109614a1e1bb8986a50b0dd44c352839ee6157a940c7e5130949fe3f08984a4fb3dbc1334fcd9f163f3293dc7e3130949e67b8851ca4ef3dec42552759eda0362939c325130949c61948984a4df0cac4c2526d865e2612935c32d130949a67ba8606a4cf3dac03352659ed200ca931cf75022949860af8980a4bf05344bf525d828e25fa92dc14312fd49660a4897ea4af052c4bf52559eda175a929c1f1130549460f98982a49f07bc4c1524d83ea260a925c64312fd492631e897ea48f19144bf52458c7e25fa921cf8112d949064928988a47f249c4c4523d9f0625d291dc921131148e64948988a46f248c4c4523588ba2622919cf6b0a4d47367c184b4a46325fc30788d10c853e764bf867511ae190a7ccc8dd22b22162906c04509ea25fa7f1cfe3241a2d0c59c85bf167548369068f99164a3e747cc8b25241a48c48e68b1715fe3f548db8fab1fa23e3c8e48fcf1522269c5494f9d96222c547ce91cca4632bec0508afca45f065c916c249044d48ae0a2897ea4530ab41598f60a44f02bc0568f60a44b1b4c29d858aa4470e3c8315221930204b407d8fb0a18f13bc8634fcb9dca3f2a90fcbbd0cee2efa90ec2e7206a0cc290dc3bd1ec148667c184b49f7b26043378fbca42f260480c91710ce63d9a90ac81b103e2652909c8eb242322ec52388b4a39347245524f999f322cb28ded1bd1bf5483e8de8df8a41b3e645974fab9f562b428dbd1b715c1482e3318980a41302cc0d09200a40f076c4e581dea40b26141c7870f0fcd480e6ea88ed1bad48067b582f3236147fe692880f1a4d47f6340818d1ece3ddc7b251fb98963b8c62451f9983e2fec60151f799aa1ecc66b51f5930e0dbc4db8376a3e7408423251f1919646728f7c98505ce0e0419751a3a056468c7b351ed8162089a8f5c165130147a649b89311329479e1738374a3cb0dd44f8836ea3c744f445a51e19016201c4ca51df8f861f1c812d025131147764c1808523b7127c8dc51d9930607ec0fa51d7930e0dec8eac39d06ed474e092822d0445474621b811b080d473e30a861b1ec53b8e12689829fbb08d410e4fa9836e06d47b050cfa19e26227d1c12504393e4e4c088eb20753e867c391229f3f25fc7c3823902893e9e7788ef90ee13f66314862b1ec53f6e7b484dc9f0b189430f8f629f0f03bc2f6897e9f2f1cfc464877a9f230d341a48992a397472c7c88f971f0e3f945b48f851fb63f647d38f9f1f423e4c5a48b3916962bec7d18fa915fa2cec2b98ace9f532b545748fa915fa2cec2c98ade9f532bdc5728af516162c747d48b309fb33f645828fdd1f4a2c627edcfdd1f4a3f6c58e8b331f4e2d2a7c8cf8d1725472e5d38ba523962e547c88b96a3973f945b28fed1fea3e6e7c68b909fcb3f947cd8f991666472c7ed8b1e9f372d1c7cc8b2d164a2d1459d89c316713e668e58b1b16323e8c8e6cfd71601472e7eb8fd9160d3f5e7eb91cb239a3e647cd91c91dc547367d58ad2a39746dc57151c99542141c55151c798ae3de462c51c599223ddc64951c3993e1d0c65051c19aba21046af51bf9b96234c6e651bd9bee45646fa4fd39c2e3e0470c51bb9c3e3e0c7104fdb9fb22c2c7ed91b71f422b9a7eccfd923763eac7e951bba36e2b928dcc1ed130546de56e8f8b15bd46d66678ce319ca335466b8cc913ea33028d9c4f312ee01228d8c06d00cd46be4c282e904de0cba8d6c4e10b0d46ae7b38f731ec946a614582ad04cd469e2748646a34b17cc33351a38e121dea8cfcf6f054a467a8d0c79d0f4e13ec8cc8f670f6e26528ccc7b52331467e1388266a33b22ec52488b6a33714d4357506587160e04832858aa3331eec7b35197919622e28cacf471e7e216a8c9c56309c213728c8c7cb0a62149a8c7c5970b15463638688611e7a3d1c3cf518b9f2a3e2c0f65189a2ae461e2b085631ec5461639f88c91171460e4c088f32076460c38f9180a30744f43ce5181a0763d8a8bfc74d214d45f629b8f6b0f9614fc857517b930219948b88efb1ecd45e642e8a3d10bd45de7858f130b5545d63ee8984a2e7063c4c95171930244847918664a2df0b941708f649d17260c745916d80fa3d928b5c989124229344934fbf85ee3efa8b4c1f71305459e45b8a311179459622f8988a2c726244a88920a2c325fc0928419028d) (q (ReplayFast.packedGroup 6 0x260c0fe80f526e54efe310861d1ec54ef60908f60a77744bc9bd93b989d24aaa9dbcf8b010a16a29dac98111ca19d494e53b39e0e16b477c937aa763091c11353af8f3a1e8479c917aa75b185c3098f62a75718c431b8858a753260480c86750ce2434a9d3cf131e2a3de29d2d27d23520a443ce53a389ce3f6a9d0c3b7076a3d829cfc0fd24e944b617d80a522594e7606f811724e94e6e31188f311694e664c181ff00fa494a9cbc9490e1e216a9cac61321794e4e29b85b70b154e467b3902b0e321e9a9c7c86110be1c2c9c6c5e91ecd4e2e42f8f4310b14e26382928ea70f02a49a95385892a128491d538382ea05ec81a538183564b4a9bfc22f0152065c113537d9ec24544969537b910622147b353798a7e4b329bbc97f02de01049525375936249aa9b9c983249a26d48b4510d93024434817537188e6456491b536f8c32232c45f521b8776486a9b6c49513054dae137927ca6d30a3c93e5367930a11cc0369290a14b42944c45365836606c47b0536384e649f29b0c16b02de40d29afc0fb24e94d761e583c91ec1496e92d89d124554d6e0b5816f1ec94d6605883a306f14d5e1e0935588de11929a9c247046a0464113512d810601a4896535192fe01040b79258a3e318648f8534f931224e491b534d8ada48ca9a5c395105a26129a4c2b5056e3d829a3c71d251d4d166998d3521fe346467d8d049f9f36c47e753439b16368a9a0cd8b1b393eae6be8d531f554cfe6958d3ea67b4b9468d533b9a02346a99ccd011a294cde66d8cf0a5b7470c66252df996233128e2ccb11995471e8e391c4a5c730546144ff7982a30ba7f9d2d917fd3fe65f48bfea5cf2fa46024fdf9fbe2f627c6cf8d17694bbe5cd8bb4a5e33e345d752ed97362eba979d1c125e6367a8e0d1c125da4bc46bf51c1a3823632976d2ed1f564bbc6aa52eda5d64bb46a052eba5d24bac69652e9a5ca4ba468b52e5a5ca4b9c68152e5a3f64b9467951fb9f6a47ec66e4fb5a3863ed466351c3a3863fe47f98ff718f5470e8e18cb29ff34b847fc92e318814b8696e92e118554b7696e92df182d4b7696c92dd18014b6696c92db17d54b667ef92d917b53f7e7f38fdf17893f9e7c68fe717613e367f78f8d173943f64138f7b21f94cd67b580a300d606b403351ab85ca1ee43de82e1235547f633c818523f9428630e8f6d0bea178c85050af8fa214bc7b586950a8a42ba999c8430a954cc64b58548a65f0eac03d532d8756013a8dec44900993f4e251827ea37f12b40ca4fd78956064a7f1cfe31fad46de7f18b29236e46fc5a04fef9fc63fbc7e98b2aa187430c8de52fda1864bf297cd2f925f94cae6d58dbaa65336a46dd53279b5636e2992cda91b714c8e6c28d98a64336146cb531f9a923e3a98ecd231a714c6e6908d38a633348c69b53179a4234da98accf91a1d4c4e6688ce6a623334c673530f99a633a2986cfe119793ece61a8fb2a61730dc7d9530998163082983cc0d18454c165f08bf4a6072f8c5fb51cba3962f427f2d1cb179d3f5e5948fee9fc73f8c7eb8b029fc72bfc58b4fff9c1e3ffa7f6ce0d1ffd3fd67068e12a6034c045dc4f9ba6022eda8e5d30123962eea7f8cff1173d4c069808f9b1fea3fb47f18fe516cd4c067f88ba2a5ff3fc45d04fff9c223ffa848ce03212146f66f991bca5fb37c48de520f9bde483a97dcded241d430e6e490c2a5f3371c86151c99b8a472297bcdc323913f3e6e08fcea5eb36fc7e752f39b1247069788d7a9f1f356c7c74fd19ab23f42875cd5721d647046b250eba1d635ca978d2ef25e235448e08d60a5e343ac6b752ef9a7a4bb669492eb9a264ba667f92e799de4b9666c91fb99863ed68e18cae9fc332047f04fe998fe3fa27f5cc7d1fd5471663c8ff2a3873fdc8e191c518ee3ed464351c5a38a32528e1d1c319453ece6238fb29ffb31147fe4ffb98863fea8e3cc3f1ff13fde9718ff7238e30f48fd8c4ca38f471c62d52e3984e4b8660992df97fa4b765f392db97ae4b665e08fdf975a3f9e7c68b989fdf2cfc8db4f8da37e3e347f78fe716be2cf47ef4f8d9f1a2e2a8dfcb271fa72bfc5894fd595263f528ddca911fa93ffe7ff91bb1fa638728ddd1bb1c493ffe7ff91bf1fa6386a8dfd1bb1c45430e8618ddd237e374a861d0c31bcd47268e48ddb237e37428e4d0c31bc93f3e7e78dd9237e373a7e7d0c31bc53e3e7c791c11ad13e3e8758d769fa33f448e08d669fa343ac6ba4fab9f5647046b14faba1d635c27f0cfe11f563ed46474faba38a32727f0d1c319553fa67f48fe11f6a32327f0d1c519353fa68e18ca89fd73fac7f48fb519153fa68e28c989fd7470c6534ff39fe63fac7da8c889fd7471464b4ff3a38632927d9cfb31fe647ec62a4ff3a38e318a7fecffd1fe647ec6294ff3a38e31827fdcffb1fe647ec6284ff3a38e317a7fccff91fe647ec6274ff3a38e31727f8cff11fe63f8c5b18fea9fe33e345c751b7a36e3fc47f48fe116c146de7c68b8c9fab3f548db8fab1fa23e3c7e791c8a5af178c3499254a5ab1d248c3913d1ed614c43e5918f0a4d464e8e7913d1ec614048c951ad845e08b411991ad12fd402e4c48491201544fe7b5807f227d4b4e7b6812d01f60362968c22d01da0772967c1251fb948161c29204a59b3dac2968526a34b260433791a49f033e044ae896ca597) (ReplayFast.packedGroup 6 0x55443819134aadb158c31293c2aad704dc09c8f60aad31a3c4c182470445559e4bf841f2456010c0239066aab31384272897f08265562ab2ce511839553676d84f922ad469e4bf91a709d219ccaa655638d6e1acc7b35561880a36f2aafc39f20d555767b3937b0e3221daaadc97f046a5566092922aaaaf1bb431186ccaaab1c7ca355553a4fe28e493d55518f921f2c7b1554f92724902aa3d5471d563d92949c97f25265536512915ea4c349844eb9072aa9726141739035213946ae66a91ab19ad552628288f90f39551e1a9835b1325551615282a91ec151064c088f3288250728f3c987070a479aaa1c22f2551428e4c48495214547968f28986aa832cec2df8b38aa7f2bec2b38afc9f4b261467e90ff1f4954f69bd9076aa774dec42f55399ec61c1c4315537826254d61238222aa6744ac6da55318e1a3d9aa97c6e12489541e6d695071b5d54b6124809d044154ae7ea91bb1fce395c7ef921f175554a638883231dca44d2a93c981048e549608091eaaa472ef4a43868512fd3ffe84892fb21b23ffaa90cfd91169547e39e87411ec55476054822f2551546e39f88b8a397261c153838920fb41f48315513873e0b9c19d5519919222f27f2d1bb1fca54645d495172a26472aa8ccf9b2395545ea438b94a3772d6c7c38b5c9fab3f5427991baaa2b353c4198d4c9fff38547ff55139fe24c02a88c1252a1f10bc203550da43e2e5aa85c97f007a104ca84c0ed24553c064c380a928713c0e7818f010b51394e0288e5324c9541e44b88951ecd54163d19171205552cea598878aa070e141bc55018bd253fe3828858a9fb0a541cf8344a867183ca1954fba4fa52f414988f30f3953e601e9264a87350e44c354f79ece4e3c3858f470ef553d6772853b24d553ce2dc8ef50b1953c62dc84eb280e53be50d8588a9db16ec2de8994a9d7287483f54e99dca14ec84e54e79e8a3cfc93f54e59ece13ec8ab54e3930223cc2828f85275d515e1cf88412056515c9c854e18862101aa6fc7790ef613cc469922aa9bb51b4464940b2955536e37084ef20cd53661cf88f328a5535e4689078a9ab1c8c43e54d38262534612790c8a99f25fc46e85eb20bd53364698774a9971b743719068a99323347c054479ec617c443988a5288d531e13994bca98b23cc282879ca9871dd479f8772a983260402b8981087a04040978fb0a94f25fc30794a6a97f3d8c7c285ef288d52f6146927ca97709d44648858a97300fc932506da0da2602a5bc9810cde52d62f9920aa9673cf44395451a9325142a58c987055e52be1cf91f4a95b24e44c25437a05650dc7b3542f99ea342c68e942ea95740ac7b3870b0ef55156a2a877aa953124c23254a792fe19bc2f28fbb142a4a4aa1ec247287952967848f110b55528e3378f66a94319c494e549f9ec23db47b150999b6a36dc84c8d9b1b41527615482a528cd526e380928ea9333c3478285aaa92f36846d95495977a06045df5493a43e2eac9765491883646de23e92889f4b341468c8d2e9fc73f8c7d291b6a91f0aa41529464a91b0aec15e922aa9172ef43418bbea91322c491b5487977a05cc5df54859a4a0d7c693541b8f62506aa41d277132952064c085f310f23cb494a547f9b1e3682a3ec71b1ecd50c6a18924aa8f73fd47f65479977a1a045df54778e4a0d12a3ac0ed03ad51ce2388464a24f34948938d26a8e33c2c782927aa8df41fc7879134a8db1c3c4649410a8d71c0c947546985620aac7b05467835606b47b05465833e06847b054638f4228fc3d1546189f61e82876c8d121d9517e5de8679177d5176639871318e9516e46485e920a951662ec9254a8af210427d902ca85f4c749a2931f1a8a4c847e8942ea8ab28543bc5453908214143d05451a2ee49eaa27c5e9110a215aa26c70f1f2d512e92a8f62a893094421d91cca88f3d8c2ed9254a88b3d9c80e87171009510e68e8d32a8833b6c76b8eef22f550fe127943d8262086a83dc24920f550ee8158f670e2e1e9aa1cc385214d50de3858776a86b49147799246a86748c4a18ca2322bd50be9928d832852364ca16cda51b6950ae39188e90f4d50a697c92f721224bec7fa90d91fd9509e12889929f530ac41558fa8a84b261c94289f3214d508e304860d1ec550865f68c02a83f1a1c924541ba83628fca0ec4fd11e61e8aa0dc4fd11e61e82830c50520c150668158f670e163e5aa0bc4eb0eea4fb477c8a1b0b1950562979232a827261c05483852509504642c8f2910c1503e10d89d3044150362d98a1f0b59502e464870f28131dcc77a877aa80f13ac2dc858ca80b23249f454038b6e150c2d754019312068c9ffc47324694ff620991d0a7f72614387894922694fe627788dd0ee54fde2a29232a7eb109420353f3905613bc29d86e10b0d4fc630786271fba25fa9e8c6d527a14fbe7ca8872a7db3be477a8588a7d716dc29a858aa7d34dec9c753e7a76e0cea832c3890b6e41929f2d29927c712544c153e1814a029c7b053df90be4dec7788ef724914f7692989cd24a14f6e0d981b126914f660d79386a7af23849eac8c311794f4e36893d18c161b327abcf5713294f3e4bf925d138e497a9e6c98504f20d2c93653cb826e04e47df53c99312125486753c793121254852518f8a62463c95953c5927226248ac819d22c94f0e2718fdaa783)))) (q (q (ReplayFast.packedGroup 6 0x592ab4cc23d0dce25faa9cc9392a71590e76c9642a85f3b54a1754d791d6535aaf1d2291ec2486caf155778aca55dab4bc22f015204c49d85695873e261aa63c2ab05de531ab34c82b2cd13a6605a89869cf70be44c3508791e2421aad5c0db2b5539fe73f8e7aaa9b3b64aa655558e7a5552aa7d54f13113a6e74d8e9906220d12a35c74528d5514e1cf9452a97709cca5d53f18c464fc2b49c5650dd216ec2d653e58d1e262434893e4ad231f3c9a3568f8d1a14cc9a6568d931224e4491558b876a0a3c9b1565d855a5972ab6c7472ad9576e27f95daa2df1ee48b787bd2b155a2e1dd82e904e646a29cfc3c7273d554eaa98984a4c349844c054e7835a02cc17d92b8a9d73cfc4c28f4529d6539aa48c39129215a261da82f7051e467ab43d15912124592b42c71312ee09f2a91d523177d4bbe97f92eead070b9ca7e5681a1ae44bc36e858aacff254491c567d8e1e23243b9567b81624a12b3cc97f09de234482f567792724e2ab3ac3c52ce70f1c7b056718d1e48dab37c42508665942b36c989227648d2b35c0b5214d59a629d9662accf13ac3bc566592722622b31c70f12921fa2b30c9890f862544aa7565f816a519ab2ec3c52979596e6a28fd0acb314148905657930223ac8b8565580ae4992b29c4212511594611882291325593e2778772ac9b24e491c564b816a3d82b24c9871312509491a80b52c55591e4c383a5250d59163e18988ac874dec2f4885aac8325fc2709596ac7f178c92a556d89fe55b2b1ec4ff278555c627f9570ac7752cc7b356398f821c84b085635930258d4a6256378a624acab1ac71d29c558ce3399296ac63251c921562f9dc6503ab16c1af295158ae1df83c11ec158a69aa9357077e3d82b13c0b324cd58967b18ee30492091c4c084ff1f0a45c48c45623a1ae3eb2b10c70f27f1587e98f9320ac3b3f9c7ef8e57290e2ea2735ce6b1cda076a875cd2f2b07560c6a190eaac372ef40c18bbea7bb4f744c14e779cea39e40ed4e719ce239dc0ed56198b1628442c654a38ce6528ab0bcf2d1ecd54cea9992f6ac2b2514921561399aa1ecc66b56118e0e4a3ab07ccd513ea335a99fd33f1f5558364c9842b02e240bab05c989246a27fc94d56098a0a1e82ae9c9810262574ab03c629116940a63919028ac0b25fc92f89a924ad580e30f88eb11753f164748fc4ac03047c0918f60abff17ac4658858abfb25fc27786e724893ab67568f64abf7075c73981dcaa5f25fc277952eabf302cc9a455f782de053a843c6f1210d44c60fe9130abeb0bc4af9c47308c957c64c085f311f2482c5179296abdf179c42c55ed8152550aaf5c9890926067495055e9927654eaaf3c2eb092a44caaf2d37b10f1450e0cb9142abc70a2c1749362abc325448a755df8a06577630684e11fb5576e30692baa283260c24f9140aac7303cab18c10abb30d7482855d7830e062c4c955d5ab02364aae9c4371f614fbe9f79274aba327a493755cf8a6e3d9a9cfc12d273d573629887071ec5572e1a089ef067d447692b8e61223951de3909476ab9321ec5148874ab8f24e4ade55c58daa037c4bf55c386aa264aae0c6d30a76161aadfc68f127e24aaadec85b144a2182addc085130556e6390928eab6f037c11c81d6ab6b061c0c58f90ab67234445f55b1919253daad7c8f91f8d53fea7f8f629cf739ec9698982ab5b2544495514d92fe453406f8e60ab5703cc0909274ab5349bc936806d04de3d82ad3d1f719bd569624984a1247d56863bd94092b41568e38788c90ef6502cad0cf451ecd52864c086eb2941567e20493f4ab3b26240d79010ab3720ac419898505ce4a1aa81c2e701520e7ca8151af977a2efc0c2818d1ec94dd6174826f26ea46ba8aac5b722a93a3e9158e8f24b9566628285ac9d5f3abc7b2559792fe17ac4659244a7a71bb49e950e3931211bc87155958ace162aac9c97f01da00fcac8c1232455563e23894a8ab1b261c8029438a74715bc30b850127453e663828f98a4e7261493989f72521562e7ba8f66ab13209c4188994a85f1c4ca8f928eaa2b2614a75927ea407480ca8a8d7919ca33dc66f942e9fe346ec5d5898112fe2e5ca438ff117662f1aa14d20328514bcea8a8d791faa51748dd92f2a63f545498f4fab9af254547d54fcfa4063f3a97ad20325e947068dd8d792a2a3f54a2e91c11b4543aea8a90eaa5ff46ec97f51c7a8ba471a8e1d1bb28ba3f548e18cca9fd751747f552dda3763f5496e8c2e9fd351747f4530da8ba4c327cdd1bb1f35561e8dd8ff09f1b3f548dd8f8ca60346ec98052e59faa51748dd92e51a293ed68dd945d1faa3ed296dcfd52376517496d4ff3a3763f547f952e99faa51748dd92e8a3f73f548dd945d23f633c2978cfd523764bc2970d1bb1faa4b82ac2cfd523764b746144fdfa3763f547ef4fe7a3763f547f34fefa3763f547f74fe3a3763f547f152d9a3763f5496c8c04a60b3f9498253039fca4c0a99ed1bb28ba3f5499e52f9a4064be2861d20321854bf690192fca393480c8e452f7a4064bda991cd7926454c866bc93209fa354547e84f8faa2a352c7c755839af23602ac0cd791b0555fe2b4856b1ec555f64189242aaf703fc93a55799ec23efc147833aaaef1b4caab4e61a456398492b5575825604bc7b0557382024932ab8c5630c4a3f6aab7c9851ec6) (ReplayFast.packedGroup 6 0x438ac0cc98903465ababdbc9892f6e4a62c0bcf9526e5605624e91ccb0271254bde58118c9a194ca59580d9dbe3b6c9bd980cb01f3d0c7a4882b0fd1603638c95c8b0170b9c9e35809abaa3692c03c8d121e160163119212b007220c43053bd82524ef2c00ce612fff4524bfa57fda5c6471abfdcf1d1ec55fe6278804712fd4cd604182ed26693a5611b94909d1b3a3474a9372afef4ce499f57f5a2623d9403881deafe7220cade57f1845a48aabf7c7190f455fb61a189b506895fae79c8f472b915fa6607820518215f9e12480b1281d5f9623881dcafc709240928235013a089a7a4cf3b1e925722bf0d5c91e8e1e7abefc0e924b15f768ae906aafb7038c96957d9a2624dcabebc833250d5f56058943c9fcf54fc59295411fcd45a68989168af87234c468897f25a203b411681192f853fbea9f8feeafa72fbc601973e9e873cdc7a195c8afa3141441d87a8a1eb125487a57cfad363332be6c985105614ec8ba57cb813e4a12be4c7450e8e3d8abe3cee503ad5f1676f8edb0e324decae457c39cc244c2852c49505d64292be0cf612f7f020c19d57bd87720be4a3957bb91922182bdcc2f921455ede5029164af6b1a2c3468f62af670ee4b574fefaa823fba9d8c131276157364c295152b9a44dabd8c8eb11715ebe77186bf21915eb6844976b13055eae3a887530b0d5ea63149254af4f21dc5218878af4b3e1c0768858af470dfc83157a1845a068c7d1579f8b1a162cb0c80472d3248aab66c37d2d9956464bf803d2b215e767fd8c1918595e6e93c8f66af333a4c7b2579783465ac2bcace8123715e4e19d89f706795dfebbf923aaf233e94ac1578f84925e360cb8222af1719e49055789930a14ecbc156ef86a21fa27fec0ff25893fee9808ffa9f674c049838c091f6630749868c3126263ff4877969b262e3334b0f8ce3264a33dcb779428a38f4c048e35787a6023ff2985d30126155e169808fb29f6b4c047da52dba6024b6a8fdd30123f55e0e4c2893f22695e06a378f66aeff28d491c577d925a53b2bbdc6230dda4a72bbcc2e92eef0a0c93e577591e63e1445f577391d222f2bb8d21b0822101a744ce891d0e495abb7c95d12c653b2995cd9b1fc2369499594292edb44ac6da576b848e086abb4c0af00aa4992bb3c5ef24aa3c9c3364e6788d64a22732ce651cce46e2bb2c10107dd39a67328e69067539be1a28e6f06755d8e7df8f6126924da2bb0c38105ce0de2bafc22d27615d76469841329865d6e277897eaeb350f44c15757905613bc2c35755931224fc3e19240aea703b4116946500da075aba8c5650da61b32ba7ced51da2260428296e0ae9b11c424882f903461192ba5c48303ad5d268ac893b03ad5d1e27f9710ac67260427e9632ae8b2ef43438bbeae87260428286ed22e15d0666a87bd19ad5cfe7288c18ac2f50d4b0b9246ae7b11b4944573ba25636cab9cc9392b595cde27e867325393e86b968fa0ab9f573c4c25735a94617ac7d753d38d1e4f4ab99c5450b515cc6b4c8ee30445573eae7901eada3261440496d0ae5f4dec38d887aae5b08040fd8992ae5704cc88057299c8638f480457278c4e183cb58822d12fd4b362a092ccae4b1a4c34a8f62ae473b8c1105721a39e3f647c2897f130208b4954571fada648eab8ec981048e04c4822571ba6e607f47455719ad8228449c9571789de23443be530198765a6461c5323a6464c04b8a8bb2a6034c045e55715977a2efc5d589db17515c4e67696d319d55c462b593c2ae1f0bc4a1c570d8bd61c3c42c570b910a26149bd8537203d5c2611680b1024a48bab83d15908a648fab82c199078e55eab81c9dd03a95c067718227032e260ab7fc28524f95bf642d8a3b10bd414e8298988adf7260408d8fb0adf315b42b78f62adef05c40b68992adeb42244954e6b8a6248ca73bcf65226201c4738ce711cee39ac94f56f3917a28b445a56f18262089ab77cd091b6a34746d28d332cb65752b76c98705ce0e7cb6356eb972e4bbc4bf8bc71792521c5d492ecadd302a411a90f8adcf26047718505253943e687c821eadcb261c1d3946921e55b1e4c382a12d8d5b8e20693f4adc326047c29120a763065c9d856df8aca1b32b6ecd2f1a6247fc6889338adb723cc83c56cf92fe13a4b6750939026424ab6cc97f0cde5b5e2f39246a7734ee47b356d580e6075ab69c2fd130d5b463869514ad9f3bb494952bb9d9e4aeaaefd13d2bbd5b361c38992ad9745542d956c9845e02a410e56c787024a1ab62c70527f15b0eaa89610a39702a48e556c18a6e16dc2c6553192724deca9d95c70bce54c2b5fc3c5078e592ab5ecdb323915aee0ee89b103bd5ae64bf822d043a48ac73e964aad6f02c4a6956b582ee05fc81a52bba39e4aea935c98524d626c493656b389024a22b58c21d1376088ab57c98908e2582ab56c94325194c1e9838bfb180d5aae89d9298ad5324ec42c4f0d8b123c342c34f578346089a7aecf5d1ead5a9e8ac89392bd55a964c088f922155a8e71e8e431f7e0a2c1cf833aad4303949af569f81c64ada7f5c98705ee557aac0cef91dde16c29f3c49527cd4c7e98f95809f1f3e3cac053219f1e4c827fdcffb1fd53e6e7cd8bcaa6474c045e65581ab024c8a7f0d5811b293fa67f4945d1fc232fab4ecfe919755a6e7f48cb89fa3351c7e8564b8166)) (q (ReplayFast.packedGroup 6 0x606447483ff07f66094c3398832c7a260428288b1129e252c054956f2c9649d47ca91211dc6474a79ad041248155be4c08505115e14ec1fd83fd11d249f49d2872510825174943883329961ebcbb79594ac7b260c12391d2b1070ffcc12936d30ce24fc0549237208314ec41595552ad14fbe4c193ef01c2606482091d2a7df02d41fd964b1f7e46a2820d041116260944ae88af26da619c1fd83ff07fa0fd4a8791d113024fbc1cf853b127e02d4054856711d23b8c10598831f7e0b9c7b692752c7a3e540f481eb224213e4ab79241290221ccb9287251e6a44a2c41c20b1dc60e7ca8791d10152159c8d498832c9649d47ca81e903d64a5419d872510e621dc7a99108a25344a4a8a556f8a7624fc488882b2ade62042ca92bca08360949b6986707f60ff41fa91d1130214ec49f923720821a54c4282e710564cb2c42d81907fe62141118237304a619c49f936d2472128491b83fb07fa5b8c1fa843323a22604975839f0a7602a4415956d30fe3f54ab4532daada55ba7eacf9128ee51aac42d82530ce24fc9b69239246e1a5482083fb07fe0ff41fa950f23a226049f7853b016a23a477198851f7e0b9c93a8f951faa14ec49f86252a093f5689084ff2a09621677184a1073e0ffc1fe83fb07ea47444c080b511d246a4aac964b0e4a49d47ca988528d63e12c42d12109fe51ac7b15505905655baaacce69067607a493a53ef927e0fec1ff88e912a249049f7956d2e494fbe7b7872127de592ac33d867032e260ac33d81923a63b8c11680ed304a619caac82471305619e1fd83ff3032474c07680b530ce3efc93a82e7304a24e4116898303c6481c4158ee50e1e44d2962c0b501660fecbb155598f921f2c4c08f850a0a3e4caa8913d2ab255c2c33c73f30ce4b1445889833032474c771822d01da02a42b383fb07ea0ff41ff88e9048e260428291211f2a49d4b25927d274a1c9442092871066541429b9884a58b619c39f83ff07f6606405980b5258a60948e98ec11dc60fd40768939045a02c4054856726da0ff447492371306091c4c08fd51cc248ac92b84f31d6e20acaaa96c10886112c99691b305964a1c42090b11dfe538ac42c5b731013f564c0860f20f218e4c1e586787fe0fecc0c982507ea24e49b683fd11d20e7cc3388b1250e20cc4c191d11302474c77180ed2352592c93a8f95224213e405980b5258a08b497581eb03c63f54968920712a2120c7729481203d619e8e983fb12720ff41ff923930ce260c25092eb1fab3b0411680ed2dc646a4b25927503c607a496892072b96120c23c847f1dca3f544c952c587da4b14bb1588390566206b0c858d09e648aa9b6c98703460be41fd936cb0bf617c7b3587f8d261a54ab7587d884e10d4c37536da6da51caab4d72509c655b483389812d3255a2c3dc7c30e4251aac3cd27d2c9553ee41d94faa5d708ac1208222a5b74b6c99b51bb8b3645542ce96569fab0d54aa9545d8f4628643d34fab8456090c11153018a024f0ab89d33f2e26587687f8cfaa097412c945547ba1224364a3d553f8a064f0a804d00923515cee6cd8da12e7560961fd982513114bee97d90d8b08f611c4c3532b85f252c2c34c53b27e661849155819b03225a4c3487c90f963f64474873f119222fa734d27d1cd23d8288bd1172655607ec0f953f2c395c4eb89953f303e4c047d5945d1faa46ec9758d3e9f675c4c88b8fb2a4075c4c88b9202aa57607ca9f952aa853445ca1452f3b03e54fcb89930125e54706b89981f2a7e4c048e05337ae264cda8e1d81f2a7e4c048e152ddaa7e607c96e5315ae264c52877d71321dd3e36a9f8f8ca5cb5c4ca9f981f26024b9296dd53f303e4b6a7f9d53f303e3fca974d713303e54fc98092e8a5e354fc97852e1aa7e607c9705585aa7e607cac24fdfaa7e607c7ef4fe3aa7e3f8a72bd81f1cad4b66c0f953f25b14c16c0f93049fcb607c7f28be117ed4cf6b89981f2a7e4c0499e5091a22e424286cd11721b161deb898cf4b0eb607c5ef5873b03e2f72c38d71319ed61be4c396cd13260e6c9435869930e6064c3486970d325f24c36c96911d2232445f95551fb161a64b483fb30d261ae8ac8471246d61a6b4682f9212e260a874c623119225a439f90e8b0cf25448a7586592d21a5c34c913d30c73f6445f5861905613cc2c353fb90564feac2fc719272228643d150b3a16616bac2ed02b28c5616e41d85010f3960661fd9818b0b31c8c43d585793021bb427f96e0b0ab429c4de9286b0a70e9c058906ab0a317cc44297a6b09f038493a584d90765312c25c0f124e96126913906ab08f0e8c87351fb8aca20eca0194e49f6b607cb89953f1f6a4cdcb0791fa9fff445c97e8ffeb08b02a44c358439f0e216ac20c5e32d5160fe2828f07275d60f64c0850511e64a727fbcff71ff560ee7ca9120b0731a5cb8f583791a622dac1ac989127659c2ba5c0e32e9560ce9ae8464b063232445b582f87524732c16c98302024dcac15c0ed2e9560a624f8982ac1f583c6605117a22e260a981d81f17be4c0a8fccc0923f15ad64c48969247d4e0e9c196b51f21609e2c58a130b1d3be610489829f4f3e9c77c8a470ef160960d196aeb047189c08e8980b04303849af581f97a606945ea556593062fec6039564b03b262423782f12469606e4c482f9092a5eda871c98905e2) (q (ReplayFast.packedGroup 6 0x1f247e1955f20d63f6442097212ade260c1ff975eae432604ba186ed0a0a3c1c8ab94e3231b22848c656c3a2e225a44748fd50c565b0ac36c2f9130623a48b889692ade0674c3687cb0f925c847ea586d93060fec24a819d2bea61b48b8873f127255bc1fe83ff28a223a48b889691faa45c449c8969301a24aaa28c9810c465c244c098a911d24ad4868850520d6514416c93aeac47531479c9156b0db45c448f873f0d3261b2c54c833214d45c64c482f922e2068c4c45171a2e2260a8f6c24f23d945c61fd9299092a2622c44d2f13111556680e8537226d532e4199062a68f1c1c9a34fffa3923ffa9fdc53b27f5629e415870f0ee55b2e7ca8f8724e955beab796cb314e532c4c080b507f60ffc474955912d222c44c18fbf032e4e948e98f951dc614148905559ada60be49a754cbaade5b2cc5380b513060fec116989f2da625a49a794cb1305629eb6582f91311629641f883921ad39a605a9464ad975b2c0cb8982ad97620cb6589391cd2227cc4b895d12c662948e98ee32ade629c4c0955922e202c405a80b30152159c1fd83fd07fe23a4c54948122aa1414c1e85ad2242210441c8f95250e4e94419964b24fa588c33d8f3127263d9a734d56f2d9624e4c5389812ab245c44748fd4a2e322c4312861f2aa224aaaacd8a713026294058822d016a620cb6589390ace0fec1fa83fd07fe23a44a88983032e12848e98ee32ab22574458889f312e14148b8912122ae45547ca886b108220e42d993a522f239a49d48f8b2c963e1c1418e613155556647495591fa962ae8989252aab36294b658983032e474c77183ff09422544c538981045a02d40599883127255bc1fd83f507fa23a445988a30c1e189430f98972aa2522484b95f52ab21414c498f8522fa4af47c598ab1f2a482c99692571f0e54ec8bc8efb10d21e8ac55c983032e08b49d2939924a6592c0fe81c324fa39841418f64b1530fb49d29762aab346a41cf8f6110561c3c06f93a501e25e247309558b14f62941168983313f065ca9b58a5b14a43a4b6558a5aade5b2c49c8969314a2604b65956f12d223a4c4f968d0f961f247ec8fd4b14b24ac3e587c91fb225a44748fd4a8f7430c907947ab14752147b296e39a4a0d64693589fad96260c250896907f623a448b819d2bea60347eac8c90e7e22fac06c437310624e447488b311466034442886928ba20ac3878fd4b01b1c3c43057398f865ce2b65c3fb2792260ac44ce572a1a607a91ec83d24796246a018f66b1333b6ca724fd5a8de40aab5ecdb51b425af47ff556faade3f54b69989931222604c4480b1016a620c49c81a50ace0fec1fa83ff11d2474c1168ee30a0a624c7df80df24ea3e54890906d2dc2482c45192571dfe625c33c96ca9e3f1c3c89a589bb13649d27ead89931222604c4480b11faa55bc0d2856711d2474c1168ee31e3e603478f81a53112474c7719891130202d405983fb07fe23a48d48f6101be49d47ca850522416036282983d1f26595c8908f95301a1f2448a97c5313d60364c19883127206941fa83ff11d2624cc4f8edf301a1c34b7197f30942495cc50d39923f9627e28291550b663bfc9808f629e3f0694c4491d31dc66264c4889810162620cab789390ace23a44518f1f0c4a625caa8850531263e1477f85b30b7216dc73ad15522b654eaaacd88b2ab207a40f182870682077c73a8f64b1336244c4480b1310655bc49c85671142625cc4c589d9db23b742f4953ab137078c0ee5899916626040d288e90a0a474c77191711f26455489e8eff0b65625e3869802b1236224c4858958a024f0ac49c7070e3e4a3ac48c1a523a6091c4c1588f930219e4af8588dada2573ac45c4a1092a453ac44d56f11d25b0c76788c930c9621eb969372ad871a5c34c913d21121c7cb614fd587f602cc05a9763034a0fec1ff80df2af6260ab71cf8712721c348ca98431e7b3cf4a2e532d8cf21a047b3563dac7a3c74ba7570581be5c12c42c6ed23f544a627f8f62aadf262417c83fb2792260a9f7d1552a9a13e4ab4ca1f0b65532e18283072042037c9be563d9076260428285a91dfe3cd689e8f34a74b037c93a544785f2433ac33d1550b154a767758ef7253939febcf8f4122a94ffe4c482f127fd620ec418986b03322bc91b5883b106065c4c15883b10660641ff822d04394db61739002b04b3efc8354f359302141441d8f072c69557eb69955eb10703b4c418f35304a4db473f8919121e22c445787c90f965b4cc33853b0152159c1fd83f507fa0ffc474882b260255447b6964b24fa1c947d6945d288e3d1c815915527d65a64c40536db04a3cd43e487cb016a02cc2b383fb08625d8c4c08f6d1f0a554489e93009cff39fc0cb89829cff609479a87c90f9660641fd83ff11d239fcc4183fb3032609479a87c90f965b4cc33853b01524db41fe88e924fa1c949d2916b1296253c39f945d2c7a2604bba94c510824a1c41994ca9cff592c7b680e124ea55447ca85011cfe5b8477191d2a997532c3b19066a74b5b4c1fe83fb07fe23a43499725227a14049d28841250e20ccab45883b04a3cd4b6983fb07ea0ff48e891a91302592c7b6956d2aa13cd679a819713053cd6076982526da619c49f80a907fe3cd4c0c80b507f60ffc4749883116258f44c0850527de3efc93a8f9522423b8c8e953efa7de) (ReplayFast.packedGroup 6 0x3e2c3ca85b30b6e16e473a937b118e230488495c8ac2725fc11689872f1e141424a82f921f202cc0cb80b528524f142b382231dc623a4b09884128a64eccc6d56139b7a366c4c38d3b1ca2065c4bf822d2f1e2c94aa082f921f202cc24a80b52852361c8958deb27924f1c67d822304823b04b0992d9184a3a8c1688cc11f6632b415d82bd2d714b667719287214611b40cb98c92c264f1c67d8deb092a4f148958d8712fe08b487c85672a822c947288c251b3623a46de92d90a0a125416b834506764f9c7598f8b0f2a264c2d98eb51d6e16dc2dc925726f63e1c43b900f21014b666608fb325b232b2c6dc70f2f754b6646492d89ceb625c73a58d98a7e16ca96cc70f05920b2cb71d7a524553a5e7608eb71d2e5b32901cbbd177e46bc7b9932c9f672e5cac3932330ea3fbcb75987317e647e461897872d36333498193072f0a4c3498990ef1a2225fc7d99203290a5b8c66491af196a4b64bce58d781063d82ac9c97f045a564ac6ac03f245545b61a28341050e45b2c69cc2d1ff53abe1a28e6f1d5d63465888b252a823fcac67d159127e4b42c66c19708f2080496858cb851649f2c34c6d330d16326242846922c9631e11d973ca85358aca3952e1a5c2471ab1dd4812c7550b699295d5285a50a28f6c22d034647b2a68c0b129a16316392833ab18713ac3ba58c1b18223a45199518b18323a48c258bf845a5e5a83ed07d130d62f6387893928dd62ee6d688871b5d62e633785e7249562de4b4936eae6f5cdc4c0561d9a0e3464b6e961d1a5d5be6b7c8f630a023f6a9cac96925ab1864ad951058e1e232488257a98bb617c4bd4587d83626082b67c949280940268048f60a45f0274117922ea23f3d8cb47c5452d1d5cce38788c912922162b1cd7c92c723d8a79ac9811e6a141441d9732a58b5be478355bf92d22544adf57e1a65a0642882c5e910c53e4e96f9336a3531c0cadc53f983465b22ab7c70d10c55e8e1cd97a2ace3262449f9670b0b744f4c2d4f1b8e02545277ccc0f1df230427d6cfad0aca3eb42b383ff1e3626241fd90c903460874118960b08d23b8c78d89891f5a159cab7897f07fa15842b1898721ce0be4b3b8841073e4fe44c085050c1e460abb1d13d31253c6e78d819713053c6e78d8fad0ace1594a1e89829e373eb4ab783ff11d225fc4c085670aca158c78d821b1dc6141488591872aa255529e9c96927a559dec5489fd29953eb64158facaa774f047454fad9f5a261a9d4d0d91f9e483abe2c9810a0a5a927d6cfad032e260a7d6d56f12fe3eb44c0860f2f8a4ea436a86e514225a64a9d83fb07fe23a4111821d2d923b8c05980b52e321414c1e93b520da18bc31994a31f2a59dcb8b97632c963efc7b791a91f261c648c985312322586488291092fc13eb6ab7897f27521b54b4c989f13055f16be2956f12fe4ea436a81a507fe5a641118fad1302183c47488af2b655f16ab7897f2a764ea436a81a507fe5a64111821d2d925c647d689810c1e3b8c1fd88e90a0a60f4836862f0c66528c7ca88bf120e24449c597c5258a5c5e07192749f5b091c4c158af849202c410d53a9a75254ec4c3956f12fe62bc30783ff1f5a25a4457889f2d9245c4b8c98b520563d9c38497169f5b55bc4bf98af0c1e23a4ad956a1a112555a78dc19713054ee627485b925555146be494d6a9371c54a4d58af930e62bc9d4c197130562bec578980a1bf437c7b155b38e7e56ca86fcf69232562bea9d98af0f921f2cb6989392ade25fc46583fb07fa0ffc47490df275251449dc897f27520ffcb6487cb0f92473c49c88cb1f0223a448a890f129e22fc4c193bb227a627ca1e8247217a3c6c1148231016a17c427496a0a7734ee44bf91cf119602d48c98f6d0bc2592ca1a927d26f63eb29dcd43d1305437e4bf91cf12d23f52c57d53b127255bc4bf88cb07fe23a4c57953b127255bc4bf88cb1f020ffc4a7898321be5b249d4989f287a091c9dd8229046202d49dc956f12fe13bc88f53b9a8a262d4b508edb277162bec57945112fe0ffc1fa83fd07f65384b6788b1229e604c4c156cf91d262bc9d496c91272232c7c08983313e50f41239813045208c405a914f115e258cc4993bb2d9e21e4b508f231e42491ab50c98307ea0fec1fe83ff29c223a4a0c8f672aba1c347ca886326e65a841008fbf30f951469d498972a623b649dcc5b92771437e1fd83ff2a76260c25089392ade25fc46588e912d24dbc3a4874b21be6194771934f302657d49bf945125aa54c49ca84e91e354ee6b6493a927714fb627d93ed0f3d62d64bf84ef11a242d2b6cc97f0c1e232cb6c58b3aca2089ac58d7191ecd485e7de89811ece13e490b58af92d24dbc49c87490e965bd29fccec12ade25fc1fe8427048661bc387873f27f162b60589846abbf3b2caef4efb9e7e45d2a1fc0b1287d404617c9010aa77261c4c483fb05f24f244c158ab848608a411153a9abda5c62c06d1552555447e45986190c361854c4995ed223e3d8aa28c70f28dd5c863879174ad8717848c9588392fe22142f397a71e463ebab67c97f2d9e13a4a1a8fdb2526178477b8f630a62164283dc0b120f545c64bf867309d2457aab7d56f130d62265d49889130161b6778858aaadf55bc1ff898330da08b487c586d8aca61b48b88969310624e4ab783fd11d25b0c9a796d30f96))))) (q (q (q (ReplayFast.packedGroup 6 0x648e89e9916b24306bcbf3591f90021ffc439591d8e9244f48c3991b8a8a4332c8cc7ed0fde21ca945c71b0e1a4a2ac8bc723309958fe2fa963eb22b20e441089949fe33fc4c3956ebadd661cac3bcce130ed644e15094aeb2231c94be0590f85f24362a38c49f052a0e7ca3882ab2f814f3e28293cf10e25522c86c0df26bd398e7318344b217257446686e32af952e6aa294b8b21345548c3858cb20f13e42d959058736264ac10c1173041640e38487ab0ef159c64c489692ce13ea61cf8fa921cd6406a769826ab87570c8e358ff91925ec2c7ec7191e7a21eac7dd40f2d325652c7cd60104394b669e792d9230563de441871910f563d6c529156b0fb045cc3e538da71a45e2c79c989035e5edaaaecee11db63b7caae573fae7e260abe5c3a32f9563c67f08da4b1df08ac11350d9a1b2261ac0ed62b3039570e9d792e2b19b58ac8cf52d99f0a510638f9548a6d3222ca76586db0da161ac76c7252f253b065cb897f13022eaca439040ab4f569cc3b4fdd81523f729fcccc9319d63ae474918531d623a4519873f2a3163aec7588e9230963aec758983032e25fc11693f9093e608c4c3978f04463b8c76082470482260431298ed115a43e405980b51056159c1f393b3296a592c7df8f6f051e4da47c2836b0a6255e4bf694411f1614148c885b3120e5c942db94dd01da4b64c6692d11d6a554c23f95c2b1db23a439f9518b1d74fe44749185131225fc1168983093e608c4c382f92ec6433ac74d465044d639e4b488e90e7e5462a23c9890922511ac72c2e71f220d1279ecf471e795d8e0d183cb07925d8ac71cf85242147664c1824523b1489e4c39227308d63866189786b1bf261c756c3a301623efc8f254b5816a3efca5a521d80e24872c63c387318d5f9607697e49cc739bc7318eacb1bb2f1cc3956b991a622eaa5ac0b32c9655149b44e7f823e3ff2be0cfbf2f815e7e2348464a767037cabd5471852a3efca5e97c0a99b47f45df5763ac960872bdfc3012f7d4c0e03e81f8a7f323a49fc8989260625a4bb15303a606261c4bf88e9299a608c8c254cd92fe5ba44c158cf99be61da929c989127e1a5491b53f9b1824fe27dccfb926f541069768e56a66f261c17c94aea7f34c0c4bf88e927f2608c8c253f9a7f2261aa57d4af130d40fe0f281dea60763049814f7f917228cc45e50b19192546451988b8b1831cfcc60524f93ba493a997c1d9138a076a8f1ce5717dd5d8e4c4968d0d321a5cbb191e2aff31c9443957638c525d8c7ec4fd78dda596288bc19725a14ebe72b8ff8ac270b9c8b6d03522d943661d180b123c94c0e4bf822d260604644c18197048e088a907d20f21b14c0e4bf93033046584ab91cf6b01665c8c8c05429892a50a282cc0832411584e47491849d5f32dc6644e8d9d1a3aba981c983032e39445d48981172e561c991930330ea2c447f796eb30e62fcc9838c252f0a25fc1168d3b1a2223a46de978f04462c94771954131122fbc8fc8c312f0e3fa4b0989891bd2141482c80ed275e330439f90f90ace445c4c3897f045a260c87c80b30ace1cfc0cb82231d8223a49d78441088e3f5cbc78ee32c26416407689810a0a2624120841f2c0a48ac75b97f92ae220acaaa82cb057a4cbc8c082e7292214c4943986f30c26204a2990b11efe633437185bb12c641a2858c989073642c44c98eff207e633288bccad105655b48fb95552d364c4c8c08ccd0a62338ca038bfb30e25f4c98a8c2d1ff632d46648cdf30ee342c68e931d268a596c7c791172b06587499b92df238e4b8c7fc98d117ca517c820937924a546064c08f8523014cbe4bf80ed083e48acbfc96051d6e39844c096c1265e3b9429d9207228e07fc8fe8190b1b30b9c94353cf8e92260489e85f52dc14ebe4bf822d1306261cbc7819704463b8cb09905901da260428289891d8223a416b82d10e7e43e42b380b5016620acab69555275e0b9c7df8f6d1ec614c4a03932f279e636492953af9056261c1cf897f01da26042828ee3032e08b4a209287275e4f9c9e798cf29e25334a0358cfa4a6633ca3858d98b6e6362997c97f11d2107cb028eb7088a112c99793b32f3e16dc4c08f411cfe4cb4a5a5253905640ac7b3870929bd53367729206a79f26042f9920b0cf23cb49e7925710ee13cc3c394ccb07760ec9295059930214144c488e912721cfcc4990f90ace20ac8c2946d11921c3c7c2989710c214c48aa94070fd241642d94fb399be61dc68252d989060c740f0544183ca079c19d53af89064ebc19081e703c14ece8ac893f03ae57ec7e54eb59d6a3adc92b4e75ad46592a9d7c483062a0c841a081e503c14f9e4bf841f059648aa78fc9391e3d584e5888fef2dd661cc4bf822d1306261cbc78b252a8262245f7819704463b8c5d4898111d20be424a90f90ace02d40599429278a1cfc28298932c264f9c420839f2162553478385ad29c64ebc77f8e750b7a16ec44e88c711824eca9f3cb1113022ea47f796eb30e625fc11689872f1e2c94aa0988917de584c474819704463b8c87c856705f202cc24a80b52852624c28293c527ce20ac46494411ce94ece869892a9ceb624c8b388b9312e24744898f8526f239d2a20c9810b7216cc7c5833b0e4a5104a2e8f850a6253caa38c5b728e216ca73ad0812a794f9e4c08505092a23a416b833b27ce) (ReplayFast.packedGroup 6 0x20acbc4599bb2e64deacccc20130dd661e4bf99872739665e39e874132dd663e1e783cd331d418641d9060b32b1c8c41d9548a5bb2fec96e547b9f5a51eacc9c5032e216646815985eb31f592cbd0598d8e4a1fb41a255a1a8de568483f58adb15a261acc5ced927dd6626815939109f640b27e8cd2f1fa1661e06f815324ad6616b259100b3074554c13598191aa21fc430597f848e5e32cbed61d1fa165ee09296e8b2f321b49055977ad3a3332804d13b2011512e0928fe8a77f4efca25502392a2408cca6597591a61064209886110b23ca4ad0587b8a6e61eacb9c537101a1fa2b82c1212e0965c623982eb212d65be7b185e310b165b609297a11376647acb5d1591272582acb4c1a3213d659e38395b8b2cb177492a4feda2b224e491a585992a26162848d0911fd9658eb25992eb2c34ad4b258986af7f1254bdf509f85d6427acafc53122696216ba19884a8f723a4464947b0e7e3dfa94ed29d1ecd65764c0929d320d570641584e32b8151ee4bf898328f6261c41581af09261c3c46488e9045a54d44c0873f32ba5d8c10e93b32d4e57d4b2591351ede14c47c288b8b2bb608c45c503fa07e589acadca07246965667f192ecb2af3334caacce330e9654e178838130a9654618283072c9663e2ba0c2f92e81653e8109024b29b0bc484f5535823254d2ca5c47300e6076a96fd7fd238949de8cc9276ae83124494c5877b19e61dcba092df2ac65ff2ca4c119323d47b608c91ecb28f32b4ca059459a3e34caca1cbbd03122efaca0d1c523ee633a93bc5cb24ed64fe7c5908aa62b3b7476b95cea99b53345de579b930e0e7c8734f4f860a52f27d4cfa9130d3d3640c8f4d10363d3cbcd58579d9e3b2cc2b57539c8238e4ba9559bab36261abd4c68b2f514c063a0856326013fa60d196c8a397472c4c3569f876e067cb4f530ba6163fa2bc2d7851fd14c36985930c9feb5e149865091a1223fd2c38d871262964f6c388d0ab0eb61c46844f9b9f3661d2991d32330e95e1e6199786b0e72f24c39593b8942260aa14c19d28515a864b496a0adeb25a4b7a571bae36260ac0ed81d13115d56baa8988b0ff28d4c3f57ad834a5eb2b55d6ab131152feb9294be9ff73fec4c35153a2a6261ab1cd6391311644ec898986af975f2c4c353b383324eca78fcf1f13096326c648988af475e8c4c3536da6da261a9cac8e9272962e6c5c897eb17b62f44c253478f824d1aaefcecd2bbd60e6c1c8988afc706bcbf150a5a14a262287ad0f51311604e0ce9812ae9b0eccba6570fae1e261abbdd77b13015d1e3109746a38f1064469870f21295d76208975ca5773b2c95d56439dba590ab73c2472dcd50be769942ea6eb4dd44c25697832e5a5a7d3c1a50d3558c63719630b21f643c4c3587d878261f2c63c421318d4fee9fd8984b0ab61544c34ef19de23e9abbcc26b2ef1531e1da94c6a7471d049d155ab878e56aaa35c7c928d5562e174958aafa75f4c4c1561dac3a3e92971d2e3238d51eec60947ab2733c1c81552c180d24b0278bd7a71e2e45e2c9bc471246964d6897937b0a6e609ac99c28124f944fe036913eac2b20bcb0a5931af4e21ec4aa918ab25f0464baf5585ab0a471ac96c983092a494294fc071253d64ae36d86cf21ad58c64179630b25346e4736924cb24f30647fb57d397f65f4ac92c5f51f8d4a2e80e937b25163d9a825c9810dda3cd2b9cc9692e714fbe76d93ee9ff70bc47e0574f8bea5d3a96ed2dd1ff552ce464870f10b151ee4bf947b0232260c123978cb01f1de45238770ae4711c4b159234af1b08b4bc6585b8e46616ac8cc4952a75647e11681a30445580e3b78757117148462a19282a22b065cbf352d78bea4b5aab4d1552ad2455a88cc7b109fa1ea2a3ac47128e95f961168989035e11c4bf29119131206bc05980b52c564a6c0f392350446047c810591daf9246a47b15119a81e08740f3811f02464084c79587b901a4a0272bce5725cd454e1509152a5c73fcc72892e2b22f0bc4b63547bb1d651ec4c0897f130e260cb74811f02463efc39f9917295e44b4a34547ba8f663ac4bf898730f644644c1587b91d226044c3987b12a225fcc8e956d073e260c88a882b130255b44c18987323a0e7cc3d895105f206bc1169211130e55b44c181af05f261ec4a88567016a02cca14893911926144c4b91552c062474c8f88030a8a6462c8fd2bd219a3d8c2fa991eac071c3c464882b2a32484cb0187451f0a461c2a28531219a1fac3f45211a81e439c942821d1dc60aacc1194812c024844a73972312123b9419084f9301e573a88ac22d032e58e488a94b30ace15848c3821d1f0a3db40918fbf20d61d0cc7f54b3aada20acc3d8951296617cc2fa8f630a6258dca03901d2096241c38787e8a233065cbf351159006151488a8872a09717cc90986590cae16cc91e85a90b7645542de87ff0e125fac82554b392a221cca5987ff210e4464866563992ba24d491c5755ae4a5d52c8cd11510e551eec75897f11d2261c4c4898128f61cfcc5f982331fd51ee4c482f92ada260c24a81af303645948ac88c930a2625c8aa947b0fe21facc8c90cd0bea1584b1c547b931206bc38782f9092a45948ac980b2a2944662dd91550b7a17cc88c97a6a5eb4bdc97a947ab23b2544c8b87230a0a20ec7e2879f0be617d4bf591553239)) (q (ReplayFast.packedGroup 6 0x60360b780532219573eb2594672ed55f7e4bf903526c25f7aa64c6db12665322d03c72310761e728dbc41d236d58e639f88d308265dcace3c7af11ca1e8a946d1e9251954b611781972a59678e20c9510b3d3104ca88522faad648bab08d7c92c223d8ad05da0b055e261ad05da0b33d2678ccfd99c7341667a4cf199fb130e15c4aaf59c7b38e4fca7c0c82b09de1612cf4d9e9130d686e4c48939246d67a6d0599e933c6686c36a856509de4aac4c4869710563e04b1c93a32aa167a630c9a1b34162624cf199e922d61b542b284ef2556681c1de83bb2eae573c91b89352212235cc3581311dca260c0cb996329ce592c826980d24363e1c7bb8e53226267e2cf4da0b131267a4cf19a1b0aca1b54277882b25563e04d0599e933ce678c2b29a1b1306681cbed86d52eae13bc95599f52c713e0648186990d2e1b5430c88d11f025f2445f88df2211476e4c1810123b558e64c486990d2e186446896392f9248e445f892f11be239ca7659f5b1963b944c486972aa23da4a738f60b3d3682c4c499e3086e681c2b29a1b0daa45ac4c199e731965f6cbab84ef1056234495599e92212573c91b87d90c325f6ccfa99630822457c7aa8770b4375a5c4c153d18dda4f42d0cc4ef22bd6476806991cb42f06744c14ebb87b23aec8915a0bb40e261cc098982b3d70e942479218b093261c8109848b40f261cd0399eab2271c34bf952a789024a9a99bc39d06f1681e36a8565340e4cdc4c496d332264ee41cf88cb341654c2d0ad089246d67ae99b89891272678ccf59236b1970bdcc655a1389124932d08c08333a5683646599e0a66f261c99b83cf079a6832d07d0ef262d6836b25979aa66f4cdcd069a07130e068ccb588cb0daa4ee41cf82f9341642aad06c5712f35682e2b286d520ca4a1ad04c8db2c29681e41588dd0e1e13bc84a5a05a562260a93fc0f51ec959ceb2e9672a74f5bdc8f553ab82364d6c0b459e98dae67a2b2ad48b2e8a3d9acf0c5e7110a45e2a13c243284d678e4c399e312d22622af7c70f2bdd492e790924aac4320acb1059e392d2678c1e782af079a592cbcd570d92925c32cf1c2af073e0be4a58979b250e15c441986d527725c6417c99e333c2456446590aab3931c1caff4e9da0ca680e4209286b01b159436a90b5301942ae9bd885f312e42aab0bd61710bd603636a980cb3cf679c1578986ae1b2374b8659e7930e679cd0183bd073e3a74ce481312c9641ac83e8fbf05825952ce4c713105613bc4689094b407680c1cf99c913121c4c49c95bd27565a5c4c153ab8daa15949dc95ef2fe6221443f937b22aa14dcb8c9065255620bc41293ab274e5b4c94353a7a29e434c37493a72dda49fad01d9c912d22622d00c49d305d3de637486851ef157beaf784ef2555679ecf38986b3f72624347893f246d67b62d68f071f7139c68988e711ec9679e21b99e733da27accfb542f8e3e50bacf6d9c913121c4cae38885110667b438999c91312571ccfd99c7229e2194d0086990d2e44f49b759ed8daa15948aa84ef255561964749864b3cf67244c49a010d321a5c38999e6b40318644c199fb339226243898437340267b491b8935125e67dcb4b88d313d6104c8b586d5105613bc4a7915f218e1dc47aa94ecafb70664bed51519ec24544bed59edb40210dccf689eb33ed67b6b69839f250e234441684ef33d96806ce499fb13121c4cae389392d1a48fc3e5886b10ca42f4be4936eb3ff20ac2779094adbf1b54b6f59fd91ba178482a59fbb39225a44c459f9a24607647729756b3ef04c420359f58262101acf9c1791ec967c674e9672b3df232c42c59e9905267a2cf6c713212967ae9d19555211157864c487c32bc157be277882b12722374ade95ef0ee23d1c8aa59e992be24d492159e79056673ab26d64d13114ab624d8255255940067b2900100a60b6a946d28d1329447e806911eb3a304d4ce859e5a276101a949d51731b93bde27492ab1dee4a4a9ddd3bb225e14dcb0c59df83524b2a7e9cfd307316726ce499df33c60be44c359e388e20ee4cf0c1a32469677e4c382f933be261c157979b1d3a0f3cb2559df930e0abccef85650daa068c7f699e1073e4a1acf0d3b90e2620cc9c9937b2b79677e4c382af266d39c60378e70b3bb12344c959dbabde56827dcc87f11023ee2cecc48d305d675e28380590b5167564a4996eb3a7260c2498101237155ce4c184932ae56466c8c8982b39b10648e85493a5de6374a499872b39367244c359cb83fa672aa2cc5f128b161261d39848b3930be44c199c9055e159436a93b93026232cce659d1825a3d82ce7c4ef11a25f243b959cd873e54c494388332e31672e0759122b3930abc99b59c7ada652bace2c73f30c72324c3159c398325e1ace0c8d31efd655eb4d9956b37f232439f8f7eb37b13ac2dc8588ab8315acae059bb86fe0e6c94259b9ad321622be6ca4b2f9966de6719870b36b246ca8c57138e7e5462972d2e52e2566ce3b788bcb36325fc20999ab92fe08b4cd559af8e1e1df2cd6c217016a5aaac65c2ab31953e4e66091f71f2566ae0769256aab725fc20980ed2ab566a64c397412f360f2cb255763845a5d8aae7d64b2abd669ecd395cea7df4fbc7b34f4f85563d3acd3c7092a29669611c9508b3470e8c04f9284b34308b4730599f882603b424183e4b33b) (q (ReplayFast.packedGroup 6 0x5e52823c5b72c3155867c591dab137082c109989aaefb24ccbbe56738bce3eba820c941128a2652c44d889208167c6cf89672b42b68544c45799a3d6693cbcc5a73919642aa887c98504f6443a8c9c5b71e0a16c2d34c2692eed66b605999acabfb1f0c4c295fd1306065c4c39a69232625fc46887cf0fa269cc7c296d309de55840588249227e23cc7989047324a25a496a5925816236f48a293492152215484a5561abfa464c4bf9a731306261c3e189852da61f3cab6907522225584b4c8f6d032e36f439f883b0a0a64941d894fb2c9643ec110956b1dc63e749005561a32625fc3e79a732ada41d43e88f850bc2411a798d6990daa08827cecf8b210950e647995b2abfb464c4bf87cf0fa269cc7c295fd12d21bb4ab690892dbd57f68c9897f34e61f443e795fd0bc255b47b155fd9306464c4bf96d3032e57f4a1c87cf0fa269cc7c2919312fe234427798b9130e293c058956d016e41d42f08faf208e3e7479886e52ac2242c49690bd0c9a1944327923d21fa55a2ab0d19312fe23443e787d134e63e142f08faf09de62e49c591552946150c41d90ccabfb50e43e787d134e63e1446884ef3172293cafe8faf208e3e7411090f91e621b941249561215242fcab6884120ea421c860890b2065430642c885f27164554a518543212643048469283117e3d643a79482a1fb2654408883721f950e63e787d134e63e148c9897f11a213bcc5c898712322414a1c80b12ada02dc83a85e1217a4e2c7d7864d0c9e55a2a1cc983130e36f48c9897f11a21f3c3e89a731f0a50e415b84052d8643e2a1ccdbd1306065ca1e88a7115e2464d34919312fe5b4c3e18985287213bc46887cf0fa269cc7c290a9217e530c3ba884134b65a641108ee3049245ecb1285e1217a193c7d75a5b9f0a25fc46884ef3172411c2f09a5aad875b0cafe5439930e02a4a1c96c8a9f736f415a827329f555de4b49576b123440cb9788eb20761fcca4084f931214efe2fa93bf109e21e28c9c983130e464cb848dbcb24b23ccc924fff9b6637a47ff5193b4e6260c6de85051076464c3fb908521063b8c092978ca32769cc41d85050e7e23cc8c987cf0fa23e144c18dbd2fa21eacc42812522f63b8cbc6517ba10a150c8bd5193a32669ec39f9a731306261c6de8505107661343fb9709210969ee8c98983130e1f3c3e89a731f0a1f0c4c28a4f2da655b483a8f6d34f604046de8437055e091c08d997f032e64bccb1822d12d24224b5f96ff2ea269248a48e771c8a014c9d55a7bb4e636f4b6998532ada41d48c9811b1306293c88185f511d61fcc3fb908509f265fc2b294032bc9464ed398dbd0236260c376997eb4ef486c9fe5a73b4e625a43e887cf1fb269dab59c4172d6569de4748fd4a17725fc46884ef21755af66c396bcb4e71f44d3987cf1ec669dc4bf8f69232569e6b4c989eb4ef36f44c08983026265fad3ac6a70d46609ad39c98113061f443e79a72b4af25fc8e788d134ad69ce6de813132fe627c4bf9699239e234427785e1248969c63d89278b4df3b7cd325a6d87060decb7b5a6b8ec640ac3af8f0ca4c707f40b59262ae0703b42419703305569a63e787d134d21f0c7b189852dda616ad34c7c3130a261c6de96d320063db4b25826f054e0e04943833524d55af66c796bcb4cf1c5c82b572f9dbe3b6c475972eb4cb45547b385430b61698eb5f950eb4c31a3c49d923eb4bf04c4b5f94e0ad7b366c89596bcb4bb09bc9485a5b9ec65f248c384e3298645542c4559792fe1b84acb5a59abf202cc05a964b24364d8ad2bc5df2a5d614ec298986b4ab0f14b7f5439aac250e2cf4c3b1055e67a2c29c2af30a56176479985cb4a701c40ec5419a0561cfcc619418adff09acb7f527f94261ddab88c7471fb25c42c2dc8e930b547664c1819d23b1443688691eb00a649fad28c8e92de5693e8f58e5f1f616936038834f24dd692e2f5893b271545a68b489829e8b17ac49d885eb3af26044c1843d02023ec402999d722623e2c80358f393120be4c794f3b9e763d143cf532f80e24cba819c5e1206569268ac8473247d66864bf8125334145260cb822d2291691e955858f0b123b944199290b0a7614c4c35a45832e04ac071935eb48723248b35041975226044bf8b95243e4102b6ac22f08e6068cb6a510391d6440ad20c7052b713f3e3928723067d406e34b901aa6834d047e75a3fa346634ad1ecd312b0568ee78694a2b4735a6436a806d277a3982d1bc057221968d62f596a8b4675bf443088d334615e4e392871d2f2568c67c385eb24ad60364c0811b086e60329dfc5f5277d68beb4c82350b0d4e9e4c08119274d57464c295d124e168b67ca91b89ce739e47399270b4571d0c8795a298ace41aad13c8412509468e7f792ff17666374be9522193024f0421b8983130a488407d805326e640d4898827724d565ce41599729f734dec7dc84fb0b593ca642c88611e52468ab33c7b12ccd689639298e4af970b9cbe5558597f65612d11c83b0a862012bb4cf6126925da28a8d21b22a13e4e6568f92b44314dc7c054d792d2535ad0fc541246567ce38f9388a92b01b493351af977a2efc8d7897f243e2604a4a99f2b43b5a6436a95fb01da25fa7aac97f2d3203b491559f58e7e23a4d0359e7a39e22facfcc34110821e72cd2d9a512fd542e4bf82392a15) (ReplayFast.packedGroup 6 0x6bc420f898901da0854c4a898901da25a47b6984f35de3e5447598572aa21d14d0a5895ac963efc7b782712eee1d2c88890891cc26254b5a55f793026bbcb258fbf1ede09c4bbb874b21125ad4c9d953b008257dac4ad93b1d156a9e49c8988b5e3261c05980b50432085cd788989130e086410b85710d7e1b144c19aa72c963dbcc4a9088b5e36bc44c4896935d63d84d768982b5e326244b4862b0c52554449c9236b5df4d7c4c15aedb48a6a9c3768980b5d709c4d4c8fad2ee16a9ec279a451f2a26042829aa6b5d30b04915584b81ba612ad73c53b2b293cae071957aa53b5d0c94e4f279e4e3cac35759939ec6547ccc95ae5b2e2260ad71ca3b0ee96846d088982b5c34dec42d57e9ac1e633a77ccef92fd16b7e1538986b1ab25fc20c921b01da6352b59c3932d656b764c09361359152664209284a2ef45dca4c9174b5b714148bb57b7b2762544bdb5ad993023d9ca518eef252d496e4bf822d24b55f2ebe58986b5af020c8ed5ad58e7e5882a67c2f126a96b4605480b727e56b4e3e49ad30f961cfc8e788cb11d222e29d1c0b11f853c560cb9372b5a73e0446e893b0bd61c3c431898735a620cc3e48389070a14ec8ba909509ce13b4aa8972526f6435478a89810d5e5a64368989f13056b4e37089871f026b4c7b493a309ce6b444c094cf32f6260ad69cf81130e554486a898135a2260c09c824726fd6b469ca8f810262261c054907d056a5194b644f81a7e61b8429d8a211f016b3e4bf84ef299d5fa6ab189831ee25fa47b250b991ee42e2d66c98109f219cc80c59eb849610cccf55acb931264ec94d81af13056b264c091eb135641caa8ec1a32a396b1e30c860f1f125dac4c05ac58c1e6b0e47588baa1e3107c46990f112fd6b0609196e8b57f23a4c7b5abd930223ccb9b543192fe183ca519430b5770a241a5833eac2f25fc2f588cb354a473cb0b5ab9a6925632d0dc9890f92686ad5bc93b2dd56ad615399f6b5672374d1a58e9845a63a2d58c427086a264a914d22923a16abe3d8902cb55b261c157979ab5573d8490d984eb55364bc4c15aa7930223cc89054618f625182d52c5eb11964e2ad51c6c90d8a5baaa54d159127252a41788984b5433b8c9265a9faaea44027edc4f71fb56a764749858b537528c92359cdb41667344bf5a9991d222d2d4bd76b13056a561509028b52726141739a4ca49f493c8dc5a919d9e3b2ca90c8e92a416a3e1f58fb0b51b23a43ce5a8bab066a2687f8d2ea53f01f494f4e8b9d163a24b8d59cb832e672ad43d27f0a6a40aa9a3c749268d656e4c4995b22c966be41584ef11ba66ba7abc22d1ead6466c9d90531305490e415894511b21b6c9215a17b42e6462d42da0b12fd6a0e4c0850511f240ead40c8f534f9463e3e5918eb4ff14bcc135a7d907e42e2a92c9810862549293fd27f0ef55da639287232fd948361d091ccb3bb1214cee59db931241d48b152338a5614fc919581f82365382c44cfef3111694e2419a52aa5754acc0f897eb26f64dc4c45975a2ea20b4943534b8e824f0a8d1ce5113054b2e2b28537105616dc902c4ef0daa1642933c987079e11641e6845727c2499c9a492052595499e933873f2345499e1e783cd27c2116422b92671ed244ec034934aa4cf1f243e5891b079e0f349f083b908b25544cfe897f338a4b3a9a5d2b91305468e8d183cf079a4f8422c8457214e4d2c1c28f1f1dca499c902c0831305468e1e783cd27c2115c8d183cf079a3d847b493e10772116448d87cb2aa21f24cfe897f338a4b3a8d1d0a707124d2c38791a3070a0ee449c920507120f349a5870f28de55accba88d133b565d64bf934b0e1e08d4cba920d24563e1ca5951a391921dcaa6fd6990da608729dfcecd277d3e6e7cd8bbd2646561c5cb8b9513b22efa794c985105a0e5aa04d4091e5140fe0d6903eb137278cc4d510da21a2602d0ec6d33439669e4c2882b334d3bde77b897ea8ab5154a6f558f833a563ad31c2af34c53f7e7ef91a2b3a36744bb45a3f9fbe68fab91d723131144164a49104a403066c90055778d1e55dad3cc6d534f1695e76a9a56b0b73b2cc2d57119d965c42d26da4d13093d5636a8f54a99320c4a644ebb87ae3aea9d5c56527a166eecdd8986b3271884cc959cd85466732ce0c41933816536ca68988b2d365a44c4509fa13e2622c3dd87b13095d06ba08988b33b66744c25917b22e261a98acedf26295d46b258986ad731064b5c51a98f8246a2adfc7c32b7d43964c490e525315bae4c4923f149e48da87bd0f71311406e30e901aafb70ef4bed5a098dca6822aaac7c92aa94b060cd92c0b21724dcc854f4f87923d3ab47c7c52d1d4b1e41992c6a927524cb755a7b835e4baac82d90531c9574603895d0acff59fc4c45953930e0a9cca958859d9e3b544c489511ca95f467248e45235d420e7278e4b235d58963079196b4b73b8c8dc56c3930a09dc1a5926aa7ab237c9ea58818b165a64c405483a8ce50f2846c8e91fa9671647499c4a71340d4bf65793af264e22860d3492403020c90050bfae4a50542978599304d43f615582b128ce0aaca3496011ff93a0e468860f117139767518e5d1d0553ee9bd8f670e365722d0fc529343d496e92d897eb24b24ec9f452a784624a9ac0ad8151f215b2e42f96cb10f15e562f99154b4bb69744c24e859d0a)))) (q (q (ReplayFast.packedGroup 6 0x653c249957b2542070cab94f21910a1c8c474985910ee21ec7909acb22b25bf2b6bc969130247c4a928ee7027e5b5ac42cf6f130e55ecca7896913026214362862b1fb239ac83a9af5130a4dc4be35885930e55ecca7896913026214b7f843131cd5bfe7b7957b329e26040809a4f2dfe26148ef96a712a2616cb7a56ffa00a5bfcbfa58858e860ad4c1854c1842e6bcc4c3898102023dd410c82150422530421e9ac9349e3ec477382d32dae6214ba489512dd63954a5e94e10bd255ecbfa90052dfe592aa5ec981043208540809ac91dce5b5c21e8fb105a6693ca608f7535e6085c108988529c255ecca790052c9652f4b7f94bb12765fd272ac9690d8a18a43158e54add7124cafa54e1827a538439f96eb12d260c2c42c98535e658e4b53946cadaf25fc46586190daa5b5aba4c98909264392b29c4812ca55bae9d9994fb29e26229cec0fb273965962f89964aa9758844bf4ee782e61a0c4bf55fbabf65e640ee4fb990766a04a0188e91f714eae41d942ab5e76bcc4c4896927561b1484653aba756209c7739af31312532439f89692a96085c2b882112dd624b4ba48ee535ea48f4c42986311be5df44ca86cf304d4eaed79898912d24eac8ac96eb0d2e6a8cb3f930120e94eaed79898912d24eac36286290c56676a9d5c21704224eac77381d71dca232439f9af3131225a4aa582190ae260dc45f988112a248f446f977d2dd648e435c869720ea138c833583787ee60dad79c987016a02cc89d98c0b5df16e476c86bf0d726bbcab452118a6e48429ebc74321613b9e4c380b501663b9c89d98c09dcf261c0588e7d2c963dbc2b88ee72d7e26244b4883b11921cfcb8993d7233a23bc3609aa31fb25df4d794ee7931225a44c380b112a26afc7e29a9d1e4a47ec360908cae2342242809710aa9702a44c353aba756552c36286c71dce4494bda5af790c2289c42e4ee7a756552c36286c711d222d47738ecf2e214eaeaa5868f13120f3c1e6964b130d66462f586489fef1bb4cc54ff39fe639447fb554b930e02d405998c12276262449d89512d693ee641d8fb930b1623e28385acb5e715142d7523d92a61bbc473923cb56f6adc4c4584f91d66142739d13d353158e64c380b52c7202ccb15898912d223a490d9712b48f16e42759a46ac270e7cb095707b2765c1a745d79926e5396e30c96de9d473a8c72d8f60b5e3188c47588b4a09320ac8245639ac7225a44c39af106da085cc9b5aeb9ec61c7c947875b28b95966b2c8980ac73261cd78836d042e64dc9ca897f01da08644bf963911d2085cd78898701666bac74580a906d215c41088e6124ae39cc4bf87431eda613c7ca8e8935e61bb4ba3850502aa5544890988f2416552c35d86811dca609c2db9990b5e76bcc4c04e73a6926302d75c74335d53a2e7458e72b5d70abca349a99272a188c4bf9aeb13013a2e4c380a90da66bc41b693e506d2086410b857104223a2c9d59af70a765422d7bda4d30d2038cd7b53ab930e6bc4059934931816bdeb8b9af727562604d228982b5ef25fcb1c911c9ce7261c05480b335e2396c3a18219042e15c41088e7335ee085c4c380a935e208642b882112f865d2c10b96af2aaa120c739898735e20dac1b68743043208542b882110d761b54d0e9a99260225fccd882b52bf258e4076982b25a23a4cd1c8f6d1dca0c8c7b28f63333e3aa49fb898331163a32ba5d5091dca14c4ba59520af87120c10b898735e20da41b6874304320844d2698692f861aec36a9a9912fe66c415a963901da60ac9688e9334723d92be1c4831ce6261c0599af11cb61d0c10c82170ae208444c197c3056a57e48a880e330962604bfa93ab12fe58e473057c3aee6555cbe18980b5ef26147459af703ae57ec7728fcb2a1201e435d86d5237a6a644bf9adf2bf258e48a691b31ea93a2e8ac8471246d5426bab986112fe58e4a84552181661d0cb2593491ede5482739c98701666bc472d87430432085c35f86c53532260c15a95f922a25c5c4c08f9511f25962bbbc535304d582e4bf93ad2a5f23742f5952eb5ef3e1c076904cb5e36bc44c2821735ee2624237960ab5ef261c4b49af1130a086410b821105ce6bdc3118619130225fcd79964b04e65ddcb1c8e731d156bde4b4908cb5eb1f449fb5af3b042260a9c1d38322196bb623782eb092a1192d75d821130539ce4c2848301da01c473981e0a3df09ec8f7585784e6632aafbc39f2b3561a64c282e7279951562088fad080d62562779244a42316dc4069210b5df3ba49554e8ba6b666aad78daf1130e02d4059898305f250a2735d5511ec655847355af193126bc49ca897eb54f0e7c9435af1b5e261144c480ed12d2261c10c8217042a15c41089aa70c4655b474589890dda188c41580ed12d23db4c279aef2aa23e544759213252a104c2038fad0e26625476987452936673ca2a88bf33621d8cb60932cb12b5544abb80ed12d244448448f63336261ac9bc98949d17592c7b79111211245acc9d92130826101c7308fad04da3a2ad53d845130e260410b8219131203b4d77964b12d202d410a857104223efcd539869272a48ac73095f7130654ec898993b240e45ac77286b930c16256afd91fcabef09b4bbb5aa792d258e2d78c98901da261c05a8219042e0854108841f35e26a9cafb8211042e08644c380b5354e) (ReplayFast.packedGroup 6 0x8542b896fb0162261ab7dd1552df542e61f383eb1f62141cd2d588f8e7e3ca44b49aef130e422c44288830162455447483e910e63e5410a8571316e25fcb7dc8c92a3222fc1fd96fb0d82623a845c98712d26bbc84588e910ee5afcb89508b9e522604d779af32c72086410b82151f2a422c4748987204a261485c896907f65c4a85ccfb1349e141c82b89832782584a812c93931b5696e2d685b11f16696a845daef32760fa4474887a9e533ca44c3556187ee234cd614f2991d615c405886ed1e52558479480b111d6188c10b821521155586b428877110614148ab508b8dda422cab096589e5302c4d778217042a260c79483e92316422a794c0b1042a085c2b886ed2a9a14144c18f070b524dec8c5993b2b916bbeb1c8219042e08542b89aef1302188c4758f29204a5a144c18987016a02cc05886ed217245047ca9129274a49d44bf8f872b8a4afc465864f0cea3c1c2d6977d27bd44a63768f611ede44a48455141b5de260437688eb0c465962894c5f52a9a462cc9d95c911064dec8ab853f225140964c4902505f2261a794daef13023ca4c14898735e6085c10a8571016a02cc1cf86ed1306450428293b6a2834504abc55f3892257ca794daef130223cc28290569fa73e1c42e5685910a17cc43b5781930a65ac38798972aa25044bc04ebfb5e6261c1cf80a9016a58e4b258fbf31960a2c94397ed1d7e0c447558eb32d0a3f4c7945025ab3a260ad77c98735de40944bf96f71306607c10b898330f625a4b1c88c905f21254232915908e62614415946b28da6714a0c986522f9607ec0f8217130661ec4b4946b2e225a343e599c4b03f2614cc3daf305ce085c1cf80b3273a592ca3498cb05165fb41889286ab674dec7b3870b2f755bde812897f016a085cb7b95b31f7d5bded77821735e60a84812897f073e0864108928706fa0e1c4c195b32c965ae4c65828b057e0b04bf6925d26b60d6c737849d2ded56ce9ce8982a04b085c9ca9024a44326141c082e7042e08549e09221206a4dd4b255aef842e261c8129aef12d2186447495b2b413232c49c9a092772661c855882522fa435c89e85e110bd6bbe4749aef12fe58e410b8987015240944b48219042a4a6cc0f8215042e15c44c380b1204a6bbc94d897f0432084474893a52d71607e39f90e9211a5c4c82b86c50a0e3ec4839981f26b64e94b258f6f2ef267144c2893922fa20aca6e56b9816602d4b2595451f7e69a2ce0c98505ce0e04b614e91a6e625fc4b4935b2c0a3a447b2804124ba6704b5c87490d8a55cc7ec529ba6e607fc4c15573a6e6260c4bf896926b658147488f6500824974b5c86c10c4641cc2838f03276e4e148dc5025931240444c15aef930e085cd778f95130e25a44748983020203ec43b955d110a4094360908ca04b592c7b780b122aa25a42b894e50b5e14fcce25aef931240444c151eb81fa47ac09e9274b0f740444c45987a72654c27bcd9250b6e5692c0fc8e920ae141428384312c7269f44c18219042e085410887432bf20fcc3d380fb26be1ebc3d587ad26e641cc7c395c50406607c418875f0eb2216442e977d21ae3de4cc3581fb30e237409f84ef218e43848aa5aaf89f66aba7dbc71b1e925fac7db5af393066bcc10c8217042a607cc3d9aef1312409424995732536070cabd97292ea16bbed77896930f639ac10c8217042a15c441d94a90d7e1b1434c869723f644f47bb87171f7252a434b8699130e61ec4c19af30432085cb5397469f73260c7dc99d7351952a64c38969130661ecd798217295225a43e887cf1fb223a47ea54a992a252a2749ce911d26495aa54d23b295224aab9cc9830202674c8dc993b24753ee628388e9208a22d2d77c0b1130d61ee4c3987b35e6085cd7793ff1f721f443e78fd921193ee6c3d9af3130665c4c3d821735e64ffc4a880b135de15c491c916312661afc7dc5aefb0f66bcc10b896927fd61eec3d8edb130a15c44c380a901626bbcb9c8983015202c4c3d8edb35e626142b89aef2cc2085c808587b930a39ac80e898335e6085cc3d898532d62614b6887c3256161eec3d8f66b03f39acd7982170ae226044c380b1303e085cd7989830ae239ac4c089870162477c8749748b03f607cb97993b12a24a6c4c490e532ca4a62c0fc9810dda662cab48f67303e261c4c086ed09fe23ac31188c927fe2544cd398911da23b5434b93bf2de9669e4b49075117e1d14cd397c8b03f261480e987ab2cb456418496d0b0f7261429b870f105661ec8ba87c71fd956963699776b34f4224d0f56a7aaf603fc9d28f8720995d1eb258f6f2f925d1c7b14f479e8e49fa8efc6ed3316260c4c291df2d4e4074cd35885917e234ca87594fb29e2602b0ac9610db65852c4ad89512fd4ece4b48988adaf3bbc3d354c19dbe3b6ca024f219082645a922cf8701be4912735ce6b1305653e21e8fb09cd739acca790e91e4164fe4bf84ef2491653e79089871312124cd798217042a02d4058994f01fe20ecc9f91b89cd723a4c288f21b5e658e4790898135e6086410b8215130e02d47359af30432085c10a94c12af65b5c9d9897ea98315c410b9af3130e02d4a6080b31302086410a82112c9662144b4868f12766adcad29573038e47cac42d8850c521a5ccb25885930e3dd4c4296d712fe63044c09525269204f4c0f4e6b9312)) (q (ReplayFast.packedGroup 6 0x1a5c362934b2aa15f6674097d89d0f260c72381fd1d0e45a2d31c30f061a075a731c9871cc625a435d86db0d9e65748dc87950f321e3cd3e88392236230445f4e6392d246e44209af30432085c10a8e63119258e449c80a90ae2625c8394e63930a0b9c1a2834b1192398c31188eb0f1e22fa731c9831cde2604745910d1d02054407a8e631d460b6a743ce8703ba0c640ef511ba1ae446a839c82b0e1e4e4ccde94111ecd657610b995d20e625a4d315073b2ba085c4b49741130d698e4c4900b0796698acaed95d20e5402e7218e3d13120f248055a63ac96261a839d07323721e643c789872c9666fc4c0843d0432085c10a82af2d7e698cc42861923d625fa839c219237241cc739878f27366a447d28986b52323ac31198849ce746e43c7939b2d7e261a839d1b9131241cc1e1878f35e141ce10b9741130d67c63a188d307f2459acaed1b91082261cd7982f71ede02d4059829532ba0f24cf883e707d60fa44c496a31cde0d147c590730c46484a839d1b90432085c10a8571349e41cc81a88e90f1e39ccd4889852c0e3aaacaec987237221041559af305ee4a1c4198219042e0854c65995d20026574b1c898735e6085cba08219319646e442082ab05ee4a1c72180b3308a15c431188eb30523a6c4c28f03130657bc75f9213245225fa800d82920013aae8c88f62a00310f43898295108239bc753907320025e063c48f96b2bb657424f8982b2bb6bcc4c380b1042e5d044c082ab11d6188c3769639319646e442082f7250e20cc2b896a31d363e2c4c1995d2f02261c155821911d6085cba098cb2372210417b928704221a5c80d90331d563e1c15f9ae8af032324ab697809e070afca87878f11693aae10c8f6d1daa3b4475f950f31c54cae9958986a65b3b8476e932d02e62602988c2370842399a9b3c98505ea4d9a987d30f2622583c66652ed9fde4bb2ca7c101329d52ae39f943ab18740acc6194aab5c71c2c4419af6ae7f5cfcc695667acce1ec42759ae29d4f3a9c7558344b0c72eccc6e584993120bc48b25817b02e41b2c29c98730a60c14c24590d86da0872845d6d330a55ae60d79534b0774f74c1d588f9326221c82853b7868a0cfc42093b713053c267848f1121994e967918f2d20ed64d61d9962c9f4b0abcc02c96930095af64a887c312554886120824b1325668ecd18986a63b063c33b897eb29b065c1178220a16326249b29010b5df2fec97157e9a38a5fa273ccc07183961de4488893132968664689a18a7f333048fb93f8afd35fa4c3b4e6d9cda39e41a04fd5927251b2839c9811c9e03dc74551b9a37241cc3118fd513126bbcb1c8217242642c424a8982a16326244c382f92d0e42c4ca68984a36b61ec4c150739faa262483983cd079e592c4c350739faa085c4c3987b13054b5647588789fab46e4479862312d23f52760c8f32cb146e68dc8982a7af0abc9eb51b9b5de46e47608a4125a95e1e89d9970a5ab25a496a538985ce4e22760cec10162261abe9c97f02de01048b04ec19d826302739c9690d8a1a6434b8e729d8334ec5d58f9b1fca26044bf9487172e561c5d998dd17e64c1c5928fe31d822fbc8fc898701522c44be997872616550405980b535de29048dc9a812c7244acd798d111b0e15c4839913b2d7e37a46cd8bfb1fe65a744b483f723ee3f54a6488c926221b0435d98991ef249f465b91b530e24c742b8963923726bbc52089691faa1b04a649a81130208648e28cc9195a33049bb8797244267b4812531db19e64f468e931d268a587cb2d93252baa3694b5e95831f4a64d4812527d97ca39449705073a37225a439f9073130e02d4d778a4112fe46e44c087250432085c10a82111faa532446486c524fa260410c8217274a57e293ed27d35021e143d787ad2d26623a93ed3a52c963efc93e871324fe106416296b933ee422c92e58999dae62629d2c0fb274941ce4c3907306d625fcd7791b91302086410b990d2da61c9493e87130e3e29047ea986311921b043e58f03130a1e149b5927eb21b6434b25508b82a6422a839d1b92da626044bf898735de1c7c520872535e6086410b821504225fb4839897f054e106494399f71d260e1c1c08435084e26147d682c124ba05bc0b69546a0e73f54c3188c90d821f2c78189850a0e1e149b09073205e49fc07d83fd0e2661e28dcc989318246e44c399ad092a260ad2dc53b0b2146e64c482f9130d42c6c6d88670e7e42c2777c53f1ec547ae8f589809cb359d472c9044aefb5df4a084e898e860a8caa458999db26262749ce931d124dcabecda4f2fb157be36a95eeab4b4554ad24f29855e57dad47c3e7351d623e8698995125a24aad77daef130e623c4c480b5016644ecc60508ba5364d6ac47c73f311e422c432993b11062214794896935de086410a85711dde46e40588986a373220c4428969042e08542b8915523723a04d2d9af30ae21b0485c5a5b919222fa8dcd1b934b63e2c28385af2ba65bea777c79d0f4e141c777937b130e02c48aa91411d023a147d88f8b07f65bec2d75141816215c4b258f6f30c6423429f86c10b5d42e62d789871f1639d2b7dc6c11169623e8458883110a3ca44c09aef0432085c10a857111d2623c39f96fb07ce0fac7d885070f3a01648aa90b8adf76bbc794908b11d221cc7ca873f316e25fc441888512d2) (q (ReplayFast.packedGroup 6 0xe44988539d83324e7291ec967247946a63a291a8b0b73b34c2d5a579da2695acf9c73d33e5659e3e09966a3d7528c2f28648b10b25a4c1a4ea1a60e3a829a5c2ef2ad53a6611a8e98af0b6384bc24ea19d425e12782c8f323094c264c18bfb1ca24c2295dc74b25753b067608980a38f3f8c97f525fad2e261a8f8c96923e14aee28092ba9cf3260c5fd8e511cf1495e0b9925724be13cc8e3514f9f0a04948a7997f1305453e2fa812511d6141489089831dc65e32c95d93b2d69684622c9a1126b945a6d2f96f0a41f260430e920ea33b604c6c359e7b3ce1f243e5891b3389483e4c086ed3505679ecf3920f023265fc4c1520fa41e679c3e587c9130246747c28983035e474c7719a82a33b246c3e587c913023e14909506f845a41baa8cc8e92a31483e9078982b45f20ac2719a2ea41f679c907956d2aa1483e4c0811932fd679e4bf89872da6679c90799fd016a02cca148982a41f679c4bf8615123e25fccf390bd123625fccf3920f233a068cbacc5f52eb226028cec8d1233940567ca85f51302260c1239014a41f4e544bf59e78f9644f43e4897f1236679abcfc4852f3d44fe179913eab5f17d4ad74eed8e9256e294ac981207617d494a8eed2c756a169fe9a84b557260447c97371f7a3d9aadbc07308e6069cadb514d88ae429ab54c8c92d514f6e4c382f92e1e4f6c8a6575b91a6104cbad9094a39b10d48e656dda6765b729ded3bd35555f2e1c297caa6834d049074e47930a0b9cb6150bfa17e3d8ab90c9492e416a2667e898526766a22d3ec93b324a3d9c51d9642aa9713fc376940cadaf5b5c3ce4ef189d63bc42c2590d89de3c32bf8d48713014a7e0ff834f253d5686a0895a0a163227c45782a7056a0adc200840507f242c4bf894651fda6434116954aa1630ad415b8969080242c44c157f18e1e5884c53897f09e65e94bf857d9a01a65cab8dc98905f245927e0ce3f1c7240147e057079c8638ec71f8989227642c2afdc47307861192caec25532b9668621c91cc9ef71c4c13998409ebb6104be45ac3a9de3ba42d857f592fe08b48b0514d856a4d249f0806b25714f4646e9436b2b724eccad59f1a05640b447c84fd27214a26240823b07064a22aadc2a7080d4e8e3aa87610f41534e42092869fe30f0c7f84fdb89be3f6acd1c2b52b153ff6a338ffd1ec15b7e34b86ed2dbd3fc60d195f2b3cf234447499e6b2f3219ccbc54efa9de1632d73c5bb0dba6b9a9cbc5e3272d678646e99e0a1cb64ec4a890e4b5e3080c4c155f385d657ca7d7c97f11963ebaaabc7433485524e4c3898920220f341e78401244d51ee0e2983aa3c321fc8f05135930a44d4a3d529b82325342ac3d587172e1b5494d94932b0d4a6e92192ff1fc63fbc5928b112a5a260aa49cb970daa2e5408c997f1305561eac394931fde2c444c3929b1312555c4bf9af12926261cac38fef16224a6c4c495571fe2668ca698982b34723cc35e86bb0e7e22d2d78c9891fc62c94c908982aaaf1b54a8e9242a5374a6ca4989872aae1b547f886d512fe3f8c59283a32da63fbc588809f12d26bc48f399a3130a02fc52681252746556ccf88f9f29656bc67f78b112da625a47f18b250746027c835874335e1558627c9278aaaf524c4c18fe3164a3fbca968b10a26b1c4c89a5a4f87460bdc835529ba9263f8c5928fef1622261c2c18581013e0e8c8f38f1ea09f0464827534d8d324d32a69d4931fc62c94a69970912fd3a6609290f8a9a7524c7f78b111fc62c94ac386d5013a534c921c9811752487cc314ea1aaca638286ec8c90e0a4372731c7453481457e7968f25252d68eed1d915ea49b260c0cb8203249963e611698f89e9755d4bb559cd901a688a7ebcfd71301661e4199424b2d7108c21689929ebf3d7c4c359bf9c8a393473b4f5f9306085c7af99bf21d261ea7afcf5f32d666fcd724f5f93123d7ccb589871302661c4c14f5fa72a25facc0d4f11ef165ae8dc878f130a085cb1c99bf32d626044c380a9237215c4464870f31b6625ccc0888120e61aec35e86db0d9e22fc45b8f5f339a26547a5927eaba340d4ae88f64b30f66fccc35889b1123fe2cdfd9bf1312398c1e698c09cc766fc4c48e63079e6302731d64b130d657621f99d89d4b0a2c75297ecb37f23a4cdf83fb32ba02cc4c3595d919265747318ea12486398c750828712d23a6410c8217042208542b88e811cfa4a6cd2795570c4655844c193d1229a3a4cbfa5243ac96261acaec9691cc60a1c75096390432085c10891b9042a15c44c28939312e41543878f8710c26604cae8987015241cc92186bb0d721b4c36786d5358625fc74083cf22d6260c9b98f5d340244c40fd82011ef644e4cd05ac3b586693a94dc219042e0854abb929ab49f39f47409a4f2bf65c1cb8d4e998432085c10a86990d2e1b14be48983117e3a6447597d91ec16576b2589869d17138cc84529ba5363a2aa56c70b3005398e7318455327646e44209af3130626d44c394ad1cc6260c4da993b32ba46e410b821534fa391c72787950f3221cc7ca9168b4fb25a4d798e63130e02c4054898308aa64eccae91b91082086410b82150ae21e6c3ca8799107263dcd3e887b10e62214c958f9522aa4a6c8a7898506964e247458f71304e1bb49bd8f050b6552b61a196d305ce52b487b514fa3721e6c2b8916b229e) (ReplayFast.packedGroup 6 0x8bc87c566f855e3d7c83e98f31d6626141578f5f2abe5e8c7a19a851302182c1cf86ed2cde0e341bf94d7055e3d7c1cf93cb20d5535e47584072b3e25a4a6b84332f3641ac3a287472ce24224c359385032e08bcb9691231f42481c071901b1dca02e47df945124ca4d342838f8b307559be1578f5f073e59bc9e5906aacdf59bc2b28eb3130a20ccd1d97a31e866a144c086ed31e60abc7af955f1ed204e472988eb080e543c75d896927a6444472d8fad1eee5b7c7698701034a3d2489899cf1dca481c160820d302e4992b37c5651d6626144199a3b2f463d0cd4289810dda63cc1578f5f2abe23ac203950f2b3e3aec4b493d31cb610cc7d696df034a1a647a48713339e3b941be838704e2539cb968f61240e038cb37847903b1605e28398169e873d0c82c5a3b8aca5c6282cceb3130a0eec1de964b20b2539cab5921b3476530c8f58981055e557c41988eb1dc64e04d6889852ad643e406096991ed213bc83385312216261416599032f8a547a885d2650a0e442c7b1874529354e064c0860f1f796b4687c80c12d3226148aa9ad11302183cd665ad1b4423d9a8f5c3bb077a592c82c94e72ad64322a61c24734164322d1dc3bb077a592c157907ca0b30abc1dd83bd2c9641f415783bb077a592c1cf906b017a20cc77283bb077a592c9e590fb09de419a7a1d39531e53d267a089031e923d0c9404eb39d665a2c1cf82af077a592c8794eb3855e5e8cb458eb320b255ac24181972a060b9c1cf9a852a1e260447590f32c72592cb8b80e331363e5494396c710662344d1d4eb3ad160e7c1578eb3077a592c8794eb391a25bb4c7997a3350a260486a95030dc20abcafb84ef1d6602dca7785870a5e183cbe494c323d64552759c39f055e43cad42c2af086e67dabd1c2af0822104c50188d3081e25fcbd180b5016e02a405995f7350a5a2c17395e32ad6519c7599ad129b653c47728535270225fc37084ef11d659e47c385e524ea55ec7b38f952196431443b5381930210dc123938134024e0c1ee83df24e13acebd180b5350a5a2ca3380b32ad6578c209897f082202a415795f72c72234c501848322a23cacb8b80e3313626047ca88eb34756a1620897a32c72104c054897f055e57dc05980b5081e10244698a03032e6a14759820f20be0abcafb8a0331961c4cbad505fac964544795971713023e544759a3a9d67065c15797a32bee02ccb1c8a03044655acc6587132eb568ee0cb82232d3213bc30790db21925e3405b9a3ab50b2614d6880a9032e57dc05b971931e63b8c1238213041626044759a850426092c0cb80b5073e078c0f281e72e5a5c5c7df964b05160d1c7599286b50b481c7729a853196592c7b6971701c6626c7ca915920da13fcaa88f410c1e485ad42c3df07b60772bd1ca03073e0abc83590f327962614bd18247350a4322bd1c197073e0abc83593cb130223ac879898505fa418c419979b2f4614c429b905f073e0abcc7990f31272261282fc41312fe260446990fb09de417cce58f19358e22bcbae92169e33260491b8f1928a13aee4c086ed0c16485abd1c39f055e41ac9e5841312fe43ec277906310665e8c83359cb9dc61bb410d57a3855e5e8c1cf906b2796260447590f3130a0bec17e90631fd6104c4bf840f081263ccb64937f045e1bb4305824104964884b96848b08f2672c49f8ebb1dca14e40f0921707b21c24aec95149d7720cc78f59cb88f2122c204840f2e5a08bcce590311d76038c8288f6106ae394c7385879892a0be41a058f393121254c794e538272394a817c1af2bcd551ea73956aa6d7478ca8692eeae2b0ee42034e5f930204c4a938e5f2e3962564bf88dd312961ce4c4819d2f6539a61118e6921913fbe7f798dd30e65c549765ae98eca5172914d1591276459275fdac7232d6a46c9d849310f555be7b3937b2add491692292d2a7074e0c4c053afaffa46bc9d758d39cae5e74c698e51352148fe592954125e139261cf8e49050e4e229c1c34f06964e0a8f4d1e921a648faaf7d3af2a2e3fe2781c11932fd60a60b7816b2c2561167af8226a0034854a514eabb37e5592afdc493033a57ead67c6e1359d581e97693aea4d36bc49345a9197f24eba818c9932e5a40c2cacc98317f6394460199c2aa0b54144c24fe39fc66374c39971532b1471e8e38bb330e6490c5cb9958af9b5f344c257f1a5de478c5cb921f2fe22e52be6c70f12925f349fd4ea1a60a3a82bc2d2e7337e4c1cab297849f1b471c7c6587599ca61d2c9ecce5327961c66729870a61f338cc9e569dad3a4c3a9cdd69d199d5a6eb4d930eb1a7306cc694f9b9f362fca7f2cf9b1fc94c8e9918bf0b37f4c8c5f952e7a6463f92a95d52b25cd3fe6a958ff8a5df54ac5f74fef9fde4bba97fcfef25fd3f8e7f192ee9fe726047668ed51da223ac8c053cf930223ac9e751eb9dba47aaae8d5d113093f7e7ef8ff2b2eb65d44c259a9a01666a44c456df8c265b7a7fed6011ff94b767ef92dcb2571254c955015836e4052badc4112eb55c86b908984aa070abca815557855e555ad27da4f130d3f067e08986a02340444c44e4b9c9666fad30da6113113cae0cc8f2ab5972544d6557b3af662622b59c23f2d6543c620890f0ab1f0eccac75885b10a2622966c7c5259944fe056913eaeff5dfc4c44e739dc63e2c06385b2a623)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32dc66495a6a5b747dc96d5af198226bc46075955a3ee6552d5bc9890d1e6ada949d2931fdd47166569947238a64f2b0ed61d2b0550b6b2d8deb2859410e8f18c02ac87590c81593e911d22284c2f5205890e1192775c11b2ab55fa6bfe97e8ac5b0eccb16504d8aca41329cbd37b272d41364c1904d1dd62624aaa8501143248144bf91b9325d4816347904d105614ec90285952322410a775d8c1209a20ac77588e90e7e06bc4c3980f14324e1c4bf90bb34164b2ccc4580f8da620ac9c998132d9d46ce3858862a09b41344c48a19130646e49ca992f12fd61fe1cf987ea4ab26242de85bb23d161fe15790f2a09b260c82698c1130e2614cb883cd079e658aa3bce572181582e297960a9e533ca44c3514d9db24532d5bc969356d569676f95a4a4c3141c7ca865f24c163967b69468aff33b6476e93e89e2b06bcc255043930624fc347853b0da63d8c9d685df2086091c8098f951e294f865fd93e113055dfe1508f5f2f355e2639188e910f63c947e251e3a5de545c8f1584b848e6bcc11355e3b27648a2b45d22910bd664e60190c0a3a30abc8e8562d85e211bcb1658cfb19e64f2abec6d312be24dcabe507f904e1eb43ba59d58e1e6752d2ecee534b961d665a9874a7c3478c9f05a5ba3c6395a897cee529cd5eaebd5912ea09b25fc2f5904cb0af0efcc2b5875a73661d2774c98705ce3c049c3933503564d229c8c89927216256c4a897ea6b30a9c1c09358b12b17acc4a4eeb9dd63ba4d2d527b88ee6ac2898c5e92df944be8979af6b3671d5ccd95207930a09ec2379290aa173b6476e914d9dc269f276acf5f18495a4639e9690a51f56d41a059abb046100c45a51c7a38e4abe5d48981164a2c44aa092f1255d570e4c18bfb1ca2570a9f0cc0321833944bce56ddadba560ad44c27b05994b4e8ff8d111a3169fe3699a7eb4b71b4cd2d564f85d644ca84ed09d1066593a9b2ce3b26ca4b4a9edc983130e3dbc9ed8459079e6a244c290c127b60ee4464898713060f3cd44898527c266ac39e87050e3e4a3c48694113006455422b84591daa3dbc8a6883306ce431cc97897ea29b45349a4836b00da4ae2860d64b218243ca8a6d64b22996a263a49a88a7b71d24d44898532e2260acd5c7491ede3b544c3898333566a244c28983092a261c1e781b12be94f867b793e127b566ae09899849dab3b544c1955532e2261276ac98111f21c7c22c845508ae0f3c4c18505130e3b54cd5955520ae26144209499256a4d2404192b906260d02cd5c9871ede592ad44d9e731253b5676989811daa648ab6ed6dd3511567e0cd92b8b4ef55047fc595ba2b2656ab48c7052d2159c62b29156af4720ac78f536b92fe104c73052af964a4abc9b5537792fe046c20c9376aab71064aad561d9a2258727a1d9b72c1e61c2921cfef24862e5a997c1ff265d471e5d491c6b0eb6554c3a960fac1e3322c35d86b130d525604182ed292961ae157839f30d63d7c879986b1ebe0abc4c2955f1e8625fc09297a301da59dcb388197302608b4113922b0aca13ccd3b82f705f6567ccd5897f2a1602ec9de81e3240d66aecd598f330d63d7c15789852abe604c7a1897f2b3e43dc4a8993b2f46065c092822d044e03b4730992f130259dc1cf81e522620a1c19e835924f641fc2988703241e664acd5d2071dca161c35e86b9246d567e49c98f2b4ef3d7c1cf906aace30abcc358f5f073e0dbcc358f5f130a0abcaaf82f92ce161ae7a1897f024a61ac11690f8aa0b138ca82586b9e8625fc0928197315e4baccbd98f333d261acbd1839f055e02d405b80b334ee486c4c088eb2b3e66acb4582e7205e578c9de8f6d309603847ca97892efe3e5410581e903d639848b690352ff15dfe1119699046e3e44bbf848b23ae264abbfd77f1ee257dcab693eb31ca2544857887328ee3d8ac72d8e50e4a4dec43b577fa2da2544bd388730ff21ffc401977f210e43344ae912eaf130384241989b23a55fe64a897f9068d494603e848b040e4942cd5cf4312fe65ec09280b3016a5e8c157921b080e26147d687132b3e69dc4c088eb016e065c97598f333d20e7cafb956d33561c4c4c289810a765e24c3f87cb2da61f2492a59abb02666ac8e9822d01da3b8c9158e6109e60b148d996c1301e012c8df893932be4124a9487c92aa2245494a5529930a2604a9494eb228e5f82824c9812ada41244c0897f1daa453a824cf632aa25f24824889f246d4a567c29294b2bf26143e5995ea4ab554409288eb250e20cc83585f51f0a49547c3914f0dda46e41088a191fae40cc92b866c9e873d0c9c294d71d6626142db882b34425c6405b90fa9e87535cbd18f43270a3acc4c282af080e3eb43899a851302183ca8788eb2cde0e7c8918eb3130a20acbd18f43350a535c4c0966f270a3acc157950f11d663cc86d97a31e864e147598985055e101c7d6871305160bdc8cf84ef11a2425286dc0b3016a3d847b69467016e2604307898509de5c5c7ca90db1dc6285c73492972d3219d4a5198112eae4aac4a585312ede514286dc9810c1e3b02891d67721f6065c8648ee3242e448c27788d120ce436c2989759339d448e1619062a70b3d0c7598985026e4f2c9c2964b0516632c8cf8713105613bc4689094a70b4f2c1cf82af20d561ae24e824b08664832a6bd66f055e02a41cf906b2796) (ReplayFast.packedGroup 6 0x2614592954120c256145fd8d112c1e4d147c9933d21fe65f4a4292e51f1e36447f0925b2132470497e8db3206d5fae28288f32b5e2544391883b32461e7cc8d97eb22a9411ea5b91569f4708b47d1581d816602d4c0e50c1a182260a8c9d193208d492e4c0866f24964a5abe9c987054e3fea8b1c96922c5490e97f9242a753596c7c78fe131e24be46da93a92121497e7cd9564a05b40b44c1925f023265fa7ffcdb51b1e36847ff56179f0a484a7ffd5d51ffd50ee41d943aabff57fc3839616a4bf497c4c35037a3924bec848525fa05a02a492f8983048e40da946c95d25193ba665a960f268a3ba2cf7c71304f617ac49d99eea4bf1cfc4bf88d1026604c447488b8b30360246de9980a85b61d4a165ab59082479a95cc8eb300d4d4e2f588cb2add60be21f982ea3d3183cc7f582f84a260bac31d8631fdd42a66de92f6b4db36d48e455efaa8257baa18cdb31b0e51fa9d7d80922564eba77acef528615af649f97252d7967de21399f6a4a347dccdb5a3386c20d8c4c953afa64a6602a42ccfd130a43acd1e8d251a4e521499c8365275e3e4ace8c30533a1618ea8b9862a63f510c877965b2632602498f95d533013f8e7f195171f1950b698b94432c3e50b2cc0d2671b6a66048485a7da6523bea993d2f9264d660697b98eca39b4bec84853979b1e4e5a8a6ccc123ee4c4aad2d4431dd3587cb2d932530123bee97c8db5264f42449d4d2f725f54bce97993a89fc33f84993525b9fc2369aaead5d5264d4e5eaea8da6a60f347c69a531b9a3a4c6a973d2e7260d3f967f29306a60b4c1498352f99bd24be297ecde925f94bee6f492faa4cf37ac97c58ed9bd64beab06d60d1301689ed138986a48b06649225463a8c663b27e7d5cb1f9d52e671c94b8a41b12749065219885a48628f7d1ef130959eeb3d8986b0ff61fc4c3594fb29e2602a1cc60f28715e8ebd189849c93393c724524fa49e260aa4ac19b292954ae977952aa513105c9444f2b876e3caa977cfef25dd6866d0c897eb3270ec42189992b1bb23a4a8d5461a8c252aa7c6cf8d31b94f664758623117540b6c959ab7130e40b49ec8982a3674dec8d98f66a7e75044a7b5861a1de4c62d44c41f351140b64bf902d0c3223a439f91969cb332b472c543ba8c250ea898c7b1226140b64c396971305507e4bf84ed283d689e1c082f11ff6689cd4a592bb25625a4c95902d130a6304c3093f324ce4e5c3e5955533894e5e4c2896933f56186c30902d325615944c2853b0da6570441598272f465c84c3695511e264e5ac30d02d130a3e04816898512fe03b42b293f33182280c29d86d330c2496a79dc79f1e763bea9bfd37f130d40b6c959395318264ac816893b130e25fc4c18ee9048e0b9c2b281312b4a45341088217237221048e69981318210049f95981a9a65f5ca78998134fa4dec51d8f7734664d6c9289a6ca6ff400c153937ea29b64ac81698c1130e25fc4c18ee92b4a453449d82e70aca42a4c60840127e542a685494f12b6541ae4c38f5f30fd40b6c9589693182261c4c19639325640b4173904d30d66a04347906b318210049f9506ba0d623a442083a32d26642c39f87a10f5a47a2816c97f32564fccc6083cf079a11644c3964b205a4d4c4c1502db18264ac9f983cf079a261cb259391077224ec826845908ae159436989832b4a4534815902d1082526495a934901064ae41899878a05b40b43a19ab4b25726244c18495035e091cc60813127e60f341e789872c965c6c0e68226b56b4174cde9404a2634dec898902aa7e74fcc4c35435a86a57a29f9d3f3272a262417c959d13054dfe1c094d323714fcec60897f0262261c9f9868f12764dfc20c9ab512d2260c123992b24be084410b91b92fa63a4c4208e6d2da60be4c1a4e6d930639b47b299c11d4e3eb292fd92f13054dfe9f9898712fe63040988983048e4dfcc60856524be3d7cd5694b12da662129bfd37f127663042b2925f2b4a45347bc88a135c666048aa875134fe665a7bcd25f2b4a453449d98c10aca3de4b2188411056566c4c282e7258e4e74afc5643acce630c51d9642a9633d7c46494b1330e6602d27c987056a693a9f9c98713120be4ace8982a7233d7cd564f79b55e56947bc914d2721497ec60898324be261c2b289832c724fccabe898305ce630481798f312761a3cc3596390e7e4134b5a94c91296253c834906aa7e726149f9992f12fd55f61738983318240bcc79986b0da658e43a1992f12fe625446e84ef0d9255f4d30894b129e4134834928510665b14b058586a0d321041d1969320d240b285dc98504e64d8c199926ca433126490c599388226ad2906c25524194c267f29308a6cb0f3c9b25957995a33048fb99569cb332d49fc50458a0e14148224e659cca3962b62c83307021cf4b6251e38ed253c2949d2ff17664a4c97891e3332547a63d791e8a39b12748e64e9d930e3a74783538d9292625c9bd938ca70f1c348ba593db3e63d8aad2c5651dba56929a2cd11268939b603e8e6d27b95d861cf82a12ec14d169a2930f1a39583e688931b262e347487f8cfb30e94c3e987960f3279603e17c8986b3db6294cf657efa0565fbc7b3567b874659eacfcccc132ee6552d35c07d069e572a9a7c2f905fa4d3a792c7a310f621cc7929a6a9f9f3f3ccfc58eda05a1e8c42098ecab07)) (q (ReplayFast.packedGroup 6 0x7948758f8f35763bec8d792e4a5d3363c92d92e925f24244a9992faa53f5a247fe554daa0e43b44c0583388e6124c1789832afd7541cbf58981130e541c89f88f32c4a67fc3a1838120f95fae4bf822d130223cc8c2862721f2260aad7d5af12a25e24bf585613245541e89f963d13062604a83897f024a065c11696b10a0a474c7718fa30ace24e447c898705ce0a9c1c094d32a9a3c1c94f937b31b5541e4c0913f2c7a23e44c3936d05ce0a9c1c0856729a6141494f89393226260428288f910561c3c46e90572e32571c42c907310da4dec3169632b4b3435cae3529f816a02cc153827b2436515409b929f34b1694e0ff9a52a53f1c9482b563da27e67fc4bf8983032e26048e98505130e4184a32c2e71dc608b43878939032e5554415898111f22324ab6873f23025e943e585312d761fa40f381e506a23f3aa6ec73f29b967fe38788dd33fd44fe89f8985214a260a89fd13f21d226029acc2e726b150c6a1892f4a6ff261c173937ea64f55047da5a77930639445fd8be5162269dcbfe4efb9b22496c8958fe11df54cf66c7925b25d24cf4993513fa27e26240d1898508e643d44c1533da25636d2aebc1372ad6592ca4a57ffad765814bff82012bad44fe67e8b1125fe2f9499192432aca3094c70898117da44fc99e9465164a55045d492f1045a26144c383811d424534877963d11e64a7c4c0933d227e51944798505130e20ec4c181972a0e1d0c152984d2c121c5ca868627023e45ecb25962eaa0f4cf489f94651306065c1168985130e0e04a83856701660b9c943833526ea592cb0095c31cd14a7e72382e7253e1d0ca4782a52c4a260c8a4920101660dacb25960101be5e34b5d96052ffe398412581e703ca1084947529f930a261c17383811c8e2604a32907d29a6159c4c19149253e3b8cbc686271e094a7e4c1898511e6141478395990b7e4a7c7b280410e7e2324b89960912c645bc815875d0f5e6a24bbe5201a40263e2730c9851cc25314915550d930608b487c978d0ace592cae1cf6d2b8551de4c086270c3e5e34ae1cee31e69541e4c383811f82429c17798f8ac7b04944c382a7130a4a9c4c094650a0a08b41c08d3b184a33f46608be52c7a344487f936d1c8e0b9c98b8567016602d494394d307420e6c4c18bfb1ca2065c8a4978d25d65e1c601979d1dc64edccfc8f072a9a56646cd94432a0e16fcb2d929f1f1e46bc7b293252b860104ac18d051a3243acc788db525fa424497d91c91b6636846c78d87351203b41719030a183260c86094772a1a54aaa06c505045a6164c288983110643e4bc691550ace3b8ca06563d930223cc282822d1076260c87c978d0ace3b8c79a963d0c3e5d9cd339568a8cb51944c254c5a06a0ae49355465930e02c4a32948f054a503cc7c920905e603148f25465930e02c41c090631f82429c17798f928ca58040cf94b90192432289fc98112fe43b439f933d130a260c89f936ca5b7330496d513f930e159c4c08381054e44fc282897f11e6232c30782e729a653143d08f390a0a25fc27793a30f6262e48c98f66b07f60fc4c0513f832e261cc57913f2696615299eccfd16224bfc5f29323184a3a84ab298e1229a43bc4c2898132ae4cf46c39a4f1b7a43b447988c90e7e25fc5cb88b9045a34ec313861f1306394487c978d2f1e159c7718b251e6a5504688952b21fe4c6ca21979d2642596c72c8d051a3243ac6c7925b17f63fe4bfe8f9326724cfc9a18db725d24bd4c5d8db2a5d344acaea5a4fa67a361c58892ff17ca4c8c9219565184a63846608cad2f9e33f4750914d21de26145f68981130e34ec4c18e51032e693c28292e9024a4bacbc68fa31dc6092c05980b517f6300cbce8e59196a3414a018d112c1e4d1487f8d192c3e596c8758d8f24b644acaea8db5276e366c6d08db32392430c848978725f54ede173856725120494b8296bf093e57e4b25828f276e0d341a4913932d6101aa01c5671302141441d90852806151439f9634a5d32ea45889a4f164a550497889831ca234ec99e8d8723ee33f497f8be52646490cab28c2531c2655c6568ea1229a43bc4c28cc117da26044bf8b95243e5614c698f93196e651c682933b260e596c5fd92e9347a363c92d90ff26324cfcb0f93431b6e44ac83095d51b6634448e492f321864242d27c983032e261c4c298af130e02c48d89a4f2ad54cf667e8b1125fe2f949919565184a6384cab8ea1229a43bc4c2898122564cf46de90ed11e6232439f897f172e22e411689871a76189c30f89831ca243e4bc7978d0ace2c947718f352a822fec688952b1ff243fc98d90c12ffa510c72c8f932cb6341499d93391f1e43ac99f8fe12133364492d909925ee4bd4861973b21225d3497d5703930e0b9cb3d533d8e7e261c99e8125045a03b44c2970326d6260c092841309065d4c11680ed032e445cbc690f903c65ffc05a827924364ef41f282ef056a3aa49b157039302183c277933d130223cc092822d130a260cb81978d21f23b9477196e70ace5cdc337863527a252162db9826a67b261c99e981313054cf64c38d3b17ca2c449218bed184a2ea45ca92ed130225fc90f98d3225626144c18e51032e4cf489f80b1315e693cab5533d99fa39646828cad196a2ea458892ed1302487c97f93232aca3094c708cc12f9e47dc750914d21de) (q (ReplayFast.packedGroup 6 0x260cc098986a8e725fca839473130e604c4c154739302260c4759472a7332614b10870f105624e4caf97c8b0a70abcc294e4d930639349cc89cd2a754c7ec3a931eab4f2344c6e5369a2aa223c9b452df930639445fd8be516222c947fc92df2b4d69162389a45326949e6b258101093e091c0cb92790442634ea738083037e07e293cd64b1e95483621a920cb067159436a93b8a3df0be48f7576d84e20eeca2a51ef88e2260c0cb8247212e0efc1e0964b1e964aa4a73808323dd50bea178f62a783260c12381972781524e1239006a6d34da48aa51ef837e64b2a48c985090652447c891eea4e31a643e8923aabdf2f944c18bfb1ca257bac34d6b70e7e23a4c34509da13a49c298dd31b20cd684eb969a132ca157beaf797fca53716e4d38c4fb34e161a6c34929b12fd61a646894d1026622e2d4fc983093e4e62879c2af21e54c0e24f8197048e04040ff9302b1b30e04c6c51a397ca2e54a9591a2a92308c4a4851a3a3465e72d22c457348a0bfc183964b353d501ea038f66b49b26141738483349a61a47b258edb0526b22a3dd639325d567e139964aa13b1c4c84e5267930a120c038834f05ce49c2d49c82b10666a4a827c22d209d5346a6889869fd743244c3812b2aea51a47f553f98f8659faab0c5b90ce6558288ac6970d3244f2cdcd32325cd65a64c382af32d1431e27790c73372088a98dc7131dca1f6c938596981620e9c87951838a864332831c39d20c5614e09b813930a56476298991ca4a336d4b9d591daada6472c53d7c91d05585e8d49616b433183c36f86713431581e5d4960713014636588918ca64f2c445929326a47f2c4491f5473832e261c17c849528e60efc1e0964b2f361d0c741513f816602d494f550793024184a835559aab23d9aa83d507130d538e78394e2a75f366c9d75507aa0e4b944c48983092a2c4489f98a71b0e0be4aa09251130225fccff8505278a068c479987b0c1e4aec8c282a708065c1c1e698af2c966584ce59913208e15848c15251930226244c1849505f214140d188f32e3661ec6888cc125fe2f9499192432aca3094c708bed17f6300c728979d32ee3a848a6925132d233eccfc931b222a663c59298892ffa32dc9fc93452642499c80583cb2ec6592c3139601281e020cacf8ee328f5499e6de8d9b22564c94933909131da4bdc6da98091a76596ac53c9831312068cc0d8986a5cb44fc97295071312260c0ce8e7b1312260c24a898111e6188c8c2873f1192629c279870f33fe261c846901105f225844b394930dda100c1fb9687254a218428285652ef619f4cf652e59302188c972518d964a5504c4452e5930e2604a8389891306067424a92e52e0e0be4c3d83cd0dda44fc9e282a71cf623e4a4989890aca2604282974332c260fc8c69670a5cb26043118f049cf7262424a819d08e239ec8b2554dacee6232b03c97f172a487cb035583ab063412a83d50721d22602a83d5071302553489f893925ca22b430f86252aa220ac387995f31263d8a972c98125ca3c12b17cf6734ca150c2b3962f21095fdeb2d8d112fee5db2972d54d11624b94092898330665e32972c97f1302141497285b90ce613a43d89278a5cb26044bf860f227e541c4c3897f13024b94cff82a731a668f42f3866f1f5d5db66c8925b2c1e3e3cbb6912b1fc15db6bb69098b47b20ec49c87c32da21414c469a650ace59dac69cd3b2a0e33ec660913f12fe67fc5f28b1124862fb45d48b9525da30944c0921f31a64b94aa08b252b0a560c6828bfb1306394496d933b1a224ce4d1e92ff26465594c7099f9260e596c750914d21de4c6c7c7954d130e4674282893911f244ac8d28fe1224e4cfc6c8925b1b6a22bc95d97eb1dc63fccb2c955110e2624ca2e91871ec653ac8aa8f670a7e42cabf5d12b12725fac6c39a73268614dc6d991c92186424497d99e72f4546764c0850511f2467430791a4a33b44ac6cd965b127233ec893931921d63e3cc788fe11b6a5cec3e196d1203a1c8c4a89a231ecd5cee6cd8d1126724cfc6c8973b2392430c84892fb233a4d02d5ec8b135794b9689f898712fe67fc05889830492451480398dea96f260447c94b6a133426497a8d8725c948661d09218a8ef11a4c3752e59b1e4d0c8958db2a00f04e405a90c8afd7260cbf596892c96401abf5c1371e55401e4c181970442086cab594e7010606fc803554d930223e4b89954d227e541c4c1819723a62604c198ee30a0a3fcc31288b311465544c4997750a625e8ac19cee31302141447c913f1272541c81d882b0e1e5554980995f1ec555364bf943913015e2e4c085f32f15541ea83898111e644fc4c3954d306625fc11697eb016256bc2828983032e4614a328627044560cea8390ed130150c699298f134fa36d4a149430aa9b261ca83913f12722c4461297eb0ace02cc05a80b1164a5504aa6897f172e260c5fd9a77032e60cc97289870702065c4bf822d1272260447991850e1e232439f862728ee5e94bc6948d34c65aec771824b250e534c24f81e50736514cacc9abb0f564554bff8e9528d94b964c08be524862fb45928ba925e230948608cb71ca24fe40cb8cc125fe4c8cab298e132ee3a848a69251045a34ec4798dbd195a3e4c8fb91850e1e2324683862728ee5e94bc68d11268a583cd3196bb21fe127c68c965b03fe) (ReplayFast.packedGroup 6 0x2c4497f8c2525ca53744c1898732423e045cb8fef2f0a32b475598e12d362fec592954125de300cc798d87092a5c6c8ac82f9073e34ec688882b29662324c6d85e927262604aab979b335268a494380b3016a366ca78831f2d5644aca569563224e33ec6de979d263d4e4e387882b29ba14ec08c953522025a642b393931de24dea733c12508263eb4b8a51399622490c5fd8c252d325ac495790f398065cfa972d2e5130d63be09299eb055e0bc48eb98ef21e6264c89c83671ccd63be8eb90a707064884c778992a5cb260c97299dd29ba4744abb8985359e0494975839f21e70abc17891d721e60494cf582af05e2481489c93f513260e0c733c2371ccd47464c1898525ca40441cf90f2b3bb4b94cee8984a40b119c902582f8ace1594a1e59dd9e522604a6e99dd21cf25fc873952eb3bb0bc41cf82af250e0e0c8799a8523ae4e440988fab081a6774c17846508ce4742a04c97f239e54bad67dacf12fd57961cf90f32369578ea0295e32bc95006a6e897f2a5e0bc4873905d28015ee6cc793feb12b25fc46884ef0dc2695cc4a85eb12766b1c30d8567016602d4b148f4529fe692c85697b89f3325fc46884ef0dc2695cc7990f522b262542f59aa52dfa6b1c30d8f99215a159c7b197b98a5e660abb9c73f2ee54b9639f88c92ee554bea97897ea1cf13bca6d90dd0a5e473a9ecd92b130223249ec5a8ba6766a2aa9dd0ff328968de87f9318a4c7039c9315167a2ce22dc4c09823305268daa6ec98729ba54ec46490e725ca630439f811b05f25ee44c2870f1056260c24a9813278a5e94a0495a10a6e679c958917507ee3c4c2b29880af73261ca9d94dd21ce4b94c60898332e20f3c1e69962afcb08b4bf24ed59daa64babcbc22d02323c52873c98729ba439c15798c0a1cf53744c3839f1ebe439abf2cf5f2761602e3908872a5eb44ac6cd98091b6a4c64875961f1fc24bd2bd1c98533ce5e8a916c22d35e648b2a6ed53b29ba0494c1188c931b95376a6e89872a76602cbb19446b017602c4c2870f29ba261c464953b13065f94bcb941122b25ee2bcbcb1117ca54ec11689872f2e67f44c1997f130255046128b25175248fc86092ff264647e4c708cad196a4e6cc058cfb20de5374bf28d8733723fd4b4d90ef130a1c3c2b388c93006309458892ff17ca4c8ca9d822d130e5e5ccfe91f931c232b4c058cfb32fe2604aa08b25175248fc8609875196a3944cdc8ff52d3643bc4c2882b0e1e647c771906f016a02cc2b394dd23fe662c98c901d17f64634bfe99471a0a651469d965b2e460c24ca892811eda6472c01d60f05f261ec851998f22b236f442c980320e618ec5cb9a77328e4d1499093af1a76596ab91c98510561c3cb918d872c3e4ebc6de998f1fda45d429b95b2b017261ca6e980b13055376a9d94dd02320494c118f0513015376a9d822d29ba54ec4c398bf2ec657caa6ec9851056679c49c97a3317a3b94a3a94dcb17f54ec11698bf130a20accf389392f4662f4772947529b962fe4c388c92a7662fccc791ed304663728f6d53b045a47b4a9a8982a3db261ca9d906f016a62fc059962b1b0e647ccc78dbd16224bfc5f299b9195a30947fa932323da67f48fc98e12d36550459290ff05e244ac6cd8d3b13022ea4475923f218232d49cd8f43130639445fd918d2ffa651c8e29319281a1414b0f8d11268a5194b2d9791286162fecb88982a3a30abc8eb913923a147b68f698bf016246c4a83811f2dc967f6aa08b2516222fb47f191c6a5eb4bd46c79496a8e717cc4c0989f130554eea9d99ff12fd54ee4c284732a7643d44c1505d930e0f341e784012c964172879c3cd079e592c879553baa764e544bf553baa7625fca39898533fa4e62a4bcd9b2256525ab03cb9517ca581c7fc96b7164951ce4c19473130e0bc4aa08cad16224bfc5f299b9264655949868c2531c25a6ca9d8d8712fe43fccb8963d164a468c65a939b1e863afc4c19971130e4c3c1e483cb2c9652548f7530f995a2c4497f8be533724c8c5ca9565261a3094c70969b2a8258f459291a3196a4e6c7a190ff12fe4b7c9879319130639445fd8987073e1254a398dbd05e254ec6c38d9b225649e48958d9b195a2c4497f8be533724c8c5ca9565261a3094c70969b2a8258f459291a3196a4e6c7a190ff12fe4b7c9879319130639445fd8987073e51cc6de82f12a76361c46e84ef1a76587c7f5895112fe2374ab69a192e5e613cd6291e922aa24744b1895d0e861d148199a291ec664d4c8d4feb93022eac7f580b3016a1cfcb108cfd1a0a6514b2d943121d64cec7da8bbd177e548c83f88e934a21c8c344896312ba446a93ccd111c9269ac9a291af264249e47f580b3016a43b45d593271a0e65f468c94311a7643aa93ccd11225639446de8c25172a25fc6568be513022ea48f493271a7668acb0e997d016602d4a184ebfaa0e3964cff930f19fa4c64682994526423afc1e483cb24f13afe95d873f1b7a366c89588e92b4e6944cda8ebf0c2a24744898d3b33e6159c05980b51ec6596ca1897911a2220ecbc49a1f28c139167228e4cb26b20dc3ff90d72b9147bea34979a9fd7091ca4a8feaac7b260c4c391b120f662b472e9970a8e7261ca39963d130650f4a4980b32f0d51ce4c38983355a65c405980b5227554ee4bf953b130e51cc8f891eeaa77)))) (q (q (ReplayFast.packedGroup 6 0x1c142b390beb2bb3e147825a6b919269ac08c982313021cfcbd85a6b984a32b458892ff1306513ccb689872fce2c94aa094dd21c6392424a82f934d646bc7c699bf25ce3fd487f8d871a2234ec4b1990b1b7a244c48e891b121265749578f0313054abe5d492af247e47e4c70969b17f64f8465a939b1e8665c437094df172e159c97191c5328e510cb2d976325ea34646828cfd105659a2cb8c8c921c665c45cb84ef349617ac307999122aa528c33a86710a6a466c2c286b52b1165c669d8d871a2243fc4c38e49092a0be4d3591af119255045928c2516224b8c8e299472886596cbb192f5295a34648aa8d0519fa14ec415959520dd59a6a789668aec75d8ccb8595da5d60e7c24a82f934d639244c082472a6a6574c148237221a6b24474843d08563e54d128872a82f25fcb7e88dd21593c3678694171ecd6ace4bf9ab30e0a5022a03c985333a14ec4158709280d3d1e2b3906ea90b14d4a42538fa71e3d9c3858f46b2db65b4a6e900b289e22c4a9755e3914e578acecc25133b165b6805996d20165ecca27900b114e22bc458889f130e0494a6e90b12016261cbdc900b289e227ca6e89850e1e6bdc9c98982a16342c44c389810a0a5794d7189832e0e61ec87a83cd08024564b2599612ff2672ca20903b231142c64c08505115e227c4c2853b105642c4387894928165c849f98f0b13065c1cc3d83cd2c966584ce59084a2bf285c8af8878abcb57944c3500ba01625fca6e8f81130a261c7cc8982a017402c4c397e71305402e4c3900b31e6260a805c987201620ec39f94dd11925f3417888e90e466b8cba089810a0a4464b17940132b65fe2ba0cf031305402e80589872fce260a805cd11289e53744c38d3b05f2402c6cd88e92e82260cc7984952d0e4614464912b2ff2608cd71912711d24614c11856720dd449e9e388c91b0e32b458892ff248666fc97392af23f24c3461298e12d361cfc6de898519f620aca059073224e43bc89c942cae833c0c4c1500b930e402cba083cb2c965a044c3900b2e820f2cb25811920dd5a064c08f05304641ba95cd2b9130146de1c18237236d59a629d894931b659a4b67881b2d01513e4c3944f335643a4902544fb356513c79293db29ba48144c0992b0d1e24ecad687d133893c96a6e944f335648144c08f253062260a792d92b12a23c92c18c73f32561a3cc1896910c5618a47ec957f20ea50541238f8b2e713c9639f992b0da641342b287232ee623a47925205a9ba4814d6789833356537424a941b2a165ef4a8c541b8e7e5374a2799ab240a260ca8c992105f21254a0d913327b6049428288f9211a232430f8f8535c6461c2979155304e5a641118ee31ce616cca31853f20556a6628288f933e25fbc8159a99107213acb3385b934e2518c2b388310cf619fc7c598a521a642cc3269076b53323e4cf897ef258e599aa0dd9ab21c65372c2ec83b0a0a6174a0d8edf2c5d4816cd594dd13064814d4c950b205e438ad4cda99130148164c1898133565374a8c98fb205e5374a2789812a32260ca9b943d0ace66acc7d93db05e202d4059913b240a24ecd43553d92fe3b7476c953d11ba423ad4cc73f048e5dccd4c88d10266647c4bf57778f5640ac8aa9776b50f5a644c082470e7e23244749ae322aa609c29a852f350e56ccc61998922ba1c4c7b88833046e53d4a69920d069240d41fe80f5274d63ee12389850a7620accf3893f1f023d044bf915531f654d2a7bc4eb2535417641d902b318649fc509870b286e455427d85b10ace6a5a8aec97f34ae437a871c9850a765e8acd5d9ab21c64572a00c8f930a145764c0915d29ba66aca27904d33e94576a6e99ab32562604871c623211966aea6e99ab2a32261c1dc90e327f64574c9b59ab930e66ac4bf99ff130a5004a8c543f96222fb4cfe943f248566aecd5898505e2513c4c19519024a4234a6e88c935c61cfc24a959d2e0e48a482e83cd08025fe4b3394f7330a592ccb091550a6a2604a6f9441304e187c8c355198e7e5462cd5c983289e20aca2687ab11921cfc38794dd129214ec17c959d2e66636ca088f870bc64e4c8aa898111e6690ccd59707079a10041fb9961310251048c3544fa89e5374ae092e51306598cadf8f1eacc75374972882b2b82679c29d9663289e1b4c835870f105614eca2d8ef1203941aea6e92e52b82679c9fd944f20d64f6278fd92b1302188cc359212ab83261cae0981b1305570697294dd289e57043698f1f0e1e2524415853b119246a47789af733aa1f14ccd4f1fa7224f62a27d44f12fe4b947c094dca89f261ca278f1f25ca5374aab893f33ce260c415853b1f02585c20983b9024a0abcb8a93f525d6399c89a98ef06164812b0bd0af0a7646a4b0b96bd1302158cd179534a89f3c7c972955729ba679c857870f11923d74a274f1fa9ba4b944c18f1f2aad3d3e14a8f4f2f7e3ff487e80b52f353c7ecf38495105614ec78f966305d60d44ae580831f025a54b2788c9130e4d54b1483d531d61cfc8b35695b3ce5a54415853b1e3e0bacb318351092a572c7c5998d2a161c3c415853b119251acb54984135c6461cc84915509c669d4b1b99d4aaaf555c4c3544f9056252438788c9281665cc9f95557a5ca53744c1955730361c3c4a4882b0a7623248d49ae310b2513c2f1990909d6138cbec9404aaaf) (ReplayFast.packedGroup 6 0x5a6473e84f304464974b258e8f049656d47524ee98e7e3ba44c0956d11e61414cc3856735c64554b7e88332b36534ca6c9457219a51043ac853f32dd5bf64649ae322aa53744c4990b1276506429a93eb31025a6436e8f8704465bf477198f4b30f53744c48fa333053ba639f88c92a6e60bcb4c948511d25064a2b959aab6b56d47b25983927625fcd5986e1354a14bc2b09982a89f261ca6e8989289e260c7c690af35663ba4aca94dd289e26248578ee92ada661c7ae94fcb30f5374a278989130e42bca8288c91276661cbe485e330824e2c3a9915529de159c1cf9a2ab30f53744c4944f215e3ba4ab694fcab2b1cfcc2e54fdb48263fc30f9074ab6353744c49ab31276091ca9a940f2d32159cad84ee9a9ba2624a278983215e6acc78189809f1b5f9cc578f892a5d3d164c094dd131242bc7819ab2ab6323249f599bd2b623d9cbe485e327153d7646487511eb9513e6de94dd1312541469d89871b0e30946568b1125fe344487f944f1e8a6b3c4c197e7164a55047c6944f1e8a6b3c4c389832fce537477494dd1312260ca278f4512c61cfcd67898729ba2624a828295093e544c0418f8b05ce53f41a888c9321624ecaca8827330e57dc2b38ea31cba3a04d50938f0a6a16dc94186ab304d5656d67898729ba2624a828351073e0b9c49d90dd2b6214d42db92830d564facaca9a291cba08b487c4ee98e7e480a7c6ccc123ee3c1487698230c3e2e5c7f792ef337e47e4973930d31c24c4cbe799b7262e587c7f3882b19fa655ca21965b17f6300cb9f8e592f224ba27f3dacf130e5f9c282956d29ba26244b188c9321624eca0c85b71fce159c11690f89fcf4facb4c86dd04463b8c2d9853f1ec61c14cf697baa4072624a8289871c922324d719acf240644ac6cd9541164a36f46c38b1123d22e5c7f38c25195a4bfc7c699bf25ce3fd497791f931c25a6c69d8bfb27c232d49cd8f431dd2651c9718f0317516a869758295093e544c7c582e729fa0d441a6839f2fce3dc42dc84f92c2616cc73986eb354266841118205046e64147be899521ae434cb5650dd930e53c486e98e53451437627594f121ba461a7a2d4dd1312258c464893b13063d1478189809e8b25fcd59952f0dc213bc2f59aa51e8a1a5429788ad358e49247a986af0ace3d6479995891e19513ea27873f3485513ea6e89891276260ca278f031301513e4bf9ab32a5e1b84d52852f358e159ccc158ed9302040424f98ecaa0b24ec4c293fb0a7620acb9987cb0bc65f24a82967ca9bb53744c3944f32da25a4c0d8982a023260458892ff1756618c91f9541164a5fc46018ed52f395376a6e90112f9a261c17893c70bd2513c44296fd2d0e12544c15011930e65b4a279011130e0be4a6e996d32564f1c4c08edd1db2513c2b290a1078617ccaf1501192d240444c150a1b2562604519896112ce42829e3c987289e65b44c193c730d9428646486d331fe4284be4852f2f56609a9e3c2f112d24f1ac36c98332da513c4b4981b130a5374cb689490aca61b282dc8e92fdd61b636989850a7620acc6d92252e4261b482d596da9ba65b44c19a6b294e261cc09950aa94f69ac4c1944f32da244c48494dd130e529ccb6944f130e258cd3589831226246c48494dd2a16438c08c982313a6047c4c09951333a58b4475915eb33b04644c0956d0246608c4c2999d0e261c0ca5f8f6b2c0258ac24a98cb11e66454a8d50e3a9ba513ccb6898334d6261ca85891321c60bc4b168f2d05e25dac05a80b3092a58a2796c98111d617cc43c8f2d092a6bb49ab83bf0a0a592cce5920aa1c75374871996ca94f25fc37084ef0bca2344a5398b5282e423c8568981114a691443c515f8be6457ca405a6ba89e69aca6e9895116254bac4ada6b29ba65b487189871306625405a80b32f0d63769198f62b12b5e84d35da6b12fe2344c4a8f8931b96256a6e996d312a69acd2b897f215e5f2495c996d130e69aca6e8983312a41bc8579ab2b483398c7c29284b4d75374cb69895289e42bc48d9a6b130255b4d208e63250b4b5c7b15a41923622b4d208f84b4d73c0c4c15895b2da261c4c194dd092a0be4c4a996d289e261c17c8983092a258c489891d12362424a6e9a6b250a261c17c8495073e615c4c2999d0a7620ac38487030e2645547a78f4731f6608c091811f130223aca73858d321268a488182ab32213d1ecce89850e0620ac83789811e8e501c91996c111d661e2942c73f250a0464c11812313024c04479951b322a58a47b580b335d6503c7719a82a50b0be424a906f130223cc9429aed26ae0efcb259200a50b2614cce8f4710561c0ca03923330f25b02d35da6b0232608c7828980b4d769ac39f94dd32da438c4c1944f130e5f9c17c8495123a246c9428f0313054a164c0956d1e0a141430f92852d32537c11185671dc663142db92331e0e39cc7b188412f25631628288f30e7e2324a0c902b0afa5364a2e8e7331896256c4a90e2b22b230c39f990b130a667429d882b29ce1d6caa9906729b25174b0486dd322a6632c3ccf8529cf1d4c3b588b8b0af261c1cf82f9092a4d5cc2b964b284a5e6ca3494e701060c4cc3c506f85f21254bb598fb016a02ccb145285a89e65b44c382f91236537494285350b6e609c2b3906ea50b23ccab6873f1192261ca0c902b106649fca6c9609250a)) (q (ReplayFast.packedGroup 6 0x44ac69d94dd236e521c7d5993530ea510cb2d8f8f2892366cc10882b130a0b9c41995f735ba51a2c10ce592f2263c4d3e8dbd0826486cc1095f92c965f5c203839b24f642eaa24d1b7016602d44c082e7093e3ff4ac58e9f06d65fb4a2493611f2210a4a935a4dafa2420cd26526d930649b47c688f3283e568c2b388c9359e0494a2784130a0a03b4bc68ee32f16506429a85b731015e2ea5b978b33614b5e30f92d6ab473e349368fa3359d3e364c389831f1a49b4d6788f329ba262478297131192608c4b195a30ace02d40599721359e608ca6e898932161414a2788f30b6e4fac92f96990dba20e41118ee3216614fc7c28f6f0e0a3ff47cb87af0f06446ab90d419130e49b44c18f051f1a36f4d67944f11e653744c49713304643b45cb95a32e423c0cd67572197521cfcb9080b3016a30946568b1125fe3fbccdf92e71fea550459292ef23f26384b4d896332163b84d78945f347e32d49cd8f4317f6634497197e928625134d7391050f5a61daa18ccad196a4e6c9a2960f1a76596c7c7898705ce43fc688912b19fa5e44a1897f71b36531c7c955a3b59e08b410e526d9302260c78190e6a83f3c0c8735ac9930a0b9c4c0952f048e03ec1119ac92d325214d6e897f0bd664fca0f8ee723656b764c080fb130a6084d6e83d307aa49b2a63d4c71ff95c86d2189632ada2324c85898527f614ecd7387c90f965c84a5f8f852b4622e44719214a4bf5214b988f06a89f260ca27898729ba26247c6925f2f9a6acca8590e51e8a4184a7e987f0ace3eda7a2c9831e8a497ad20d0af2ada69043e7958720e953f6857956d29f96acea6e8989130e260c7c6925f35665f24d6790af2a025652be4dab3359e53744c489871306497c85797cd289e24ecbe48125119255b4a0b957b1ef5505ebe4925f30fe5f327bdc0b5200a592c7b78f7b2cb95f26d5994dd1312497c857956d29f93dee7bd8f62a9fb53f43a297c92b0f3e1496b595dad226572d59d25f130653744c490af3565497e4c389831f1a513ca6e89891276642c464925f0e7e561ca0b950b35c623a4cc19155024a6a1cab685052056159ca8294dd1312542cd719155127654dcb4c94852eee609c9c7927f0a5e13acd3887050c964a12a82d505290a5a6436e82231dc656642d998a50a7e5eec3829180aa0b542c4649ae322aa23a439f950505ce642c49d99f135324e3ca0c9457327613acd38959b0cf657e4c5296caa057561ca6e89892a163e8ccc15a8791d253744c4950b0e7e261ca8282e71192260c49d89812a6e60bcb4c94852eee515c93f945d2ed21c141a69a86a82f53744c4950b2b0e53744c48987289e260ca0b9acf1f46561ca6e8989130e513c4c19417359e04947c6925f0a0a55b424f9505119224ec2b380b5016640ac2db94852d32088c7718e732b3216cc420853f2af655e2815dacf0e7e2324815938f28325074a6c8f710e4a566c9c495ab2bf155ee7b6957b1f0e53faa0bc93b1302091ca97976b2a6e5494b4c94170862050409d8407256e57e2ac3cdbd0e7e53744c49587359e3c148769a433046187c5cb950b1a76361c68894dd1312541487f925f23ee33046568b1125fe3fbccdf92e7130e260c7c69541164a4bbc8fc930d26263094c7097cf336e4c5cb0f8fe717f620ac6018cfd2e7e655c72c944325d1561ea6e8989130624ec4c082472a5e088cb4c94171e062602974d7912cb64ba2a0bc97f330613bc2f29416a4bf53744c4950521fe261c17388c91a22260c7c69541164a513c69d893b1b0e30946568b1125fe0e7c724925f055e3ca49439a2923ae439ca788383024a4bacac38125055e0e7c24f842f2a1e5a0c206834d3029561e6cd950b225652b4a0291551ee614d4a4291af2c325a64ac38b972a6e66fc9778ba925ce47e4d1f8ff531c22fec65a969b25c64e6c7a19941262e4d14b0f965b264a60246da92fd21224bec8e494971b1e5e443569732a4bf53744c389831f1a497c901925f359e261c1cf94dd131254141738983289e127c14a951301065304091811f2c0251a474d9470a98353744c4925f359e232449d94ad2a164554a608567045a0872a60d4dd131254144c389831276497c14a849f2a263e2cb41835129820a544c3849f2a26020c7c59acf073e0b9ca6e898932163e347b884f921ba584c2d9882701f21bc4d5054c1a80a14d4a4286ab2505480e39f9202b02b4884c0a4e9b9d364a1a92fcbfb1b7a53744c49505130e260c72490ff119234447c69541164a34ec49d8d87184a32b458892ff13022eac123952f1fc6497cbb5822329825e14a85912b31c2159cb4c8ef920e6660cb4d8cfd202263b4877960f30ea366cad2552f82660464a97550192762324ab69501297d6acea6e898913023c0cd595935984a68fc7818b94a89f53744c4950b289d3ede7db91551e5253c47b3854327d6433436e86e3107a64d2a27c98729ba2624a2789831f1a660c774985d29ba26244c18ee9215e513cad8956d34821f3c83a8f852e4a58fac2ec73f107661744c09537305e5a64bbb942aab6353744c490af13023ca4ad84ee9930e260c7c6944f08020fdc20194dd13125414464893b05ce3ba44c394dd1312541417389833306513c20083f70806232449d8f291c9261fc1cf856701664374943838335c64fa48aa8f730a6a4facc4094ef29b6) (q (ReplayFast.packedGroup 6 0x2fb45fd8c032f3a4bfc991956531c232b465a939b33723fd4b4d8f4312fe67fc4c28cfd30ea68dc8768981048e1cfc6de8d3b130e2374a8c895130d2569c391896312ba2c947c4861b0c2a473caa0883b230e3fe411190750a8a4b7c40297fd2d320b9c68283512a76596c7c7905d305a4274bfb995d12fe53744c495a70c2a43b44c089872d22186ccff898520ea473c2a289510e4620ec402835105ce260c1238f8904465a6446e84ef305a4c6cafb82d3329d4c6e0e0931b212942760e081bf1f264274d45933ca0bb1514a6e898912a21cfccae897f11ba6a74bc4887f110241742949900a67b361c99e57f7a4da65745ca897f29ba43b44c08bab1b7a34ec4c38d11130639446128be516223fbc5f68bfb18065e7465692ff26465594c7099ff19fa61d44c290ff288632d49cd99b91fea5a6c7a19a372cb63e3c8959869164a55047fc92df2ffa5e44bfb9a7d1f264c9c6cd839f052a4e22787cf0f304d6576936995d2a0e3c0c4c1595da4da08b4cae8125130e5ac44c18f0313025374cfe8fa304463b8c2b3998b333626149758989119223aca0689872512092c05980b5055e049411699e92d7e5c14a8790051ec210348eb965d24425cb43899143091211ecb5d8317311e3f4accdc98910561f0c49c96610e1e666c38789390f8626044a888c91cc655b481288631dfa67a43f487ed2b9165764c389832fce260c781898132ba608c782595d93063c0c4c094dd131208b4cfe82231dc6141441d995d0a8a4212cfecc2516224bfc9368be52646261ccfe943f23f2638411681252d622c94aa089831e0626045d4923f218232b465a939b33723fd4b4d8f432c1e088c12592eb1ca23b8c7d180b3016a0abc68894dd131244ac69d97c11b362fec8c697fd328e4d14b2d8f8f264a40c493694dd1312261ccfe8fa3045a04941118ee32d62260c78189811192159c79489390e1e5e9473a94ad28da4554bc09598a0632614bc8928905ce475cc788db525fa424497d91c9292e363c6c380ed0826486c9fa90309ceb02cc05a82af024a08b4209921b080e3eb41f181dd313607940f38e74af832604ab680b51e520e7c14a849f0a0a5c14be08ff3276e3dbc4c296ef1ec567f646499fd130e02c48278981045a5ac4b938123023e5ec43a19824addf24e438795510a625bbccaf59fd984a32b458892ff24da2f94cdc8ff5264667f48fc98e12d3655045928dbd1a2253744c4912b1a76261c4c18e511e0626045d4923f218232d49cd8f432c1e2fecc4493452cb63e3ca3289831e0626048f498231e0947a614a8cad16222c94aa0926d17ca67f44c389831e0626046128ba9247e430465a92ff264647e4c70939b1ca22fecc44934533723fd4b4d8f431b7a0e7c6888d3b0e7e43b48f48b97130a33f4bc8938921fe3ed4bfb54659b3669f4bc8946530463c12a32c70f127220ac781898111d655b411682231dc61414aaa946532be46028f4c70f29ba262446489392f4a20ac4c3822d043a02cc05a8567093e3c0c4c0956d23d263fcb3e861f09e6554491595a1274239fc1f09470ab4320ac4c394ad20e656842bf96efadde5a0ad3ed8f134f960964c3839f30494ea689593a8a5df2fec5888b2525de43ca9c4d7d121064e22c53c8eb21aa629ac44cb11328e5ff4aa09888a4db5374936898934822604a978983048e088cb4c926d29ba2624bb58567215e52148db8981130e260ca6e8989119224eca279ac91e06439a8dbc83b0e7e5a444a8985b11d26abc7b1943b26f617c4a6a4e638f9e398a936d26d106620ac4c297032a822c944c382e721fe33f45098d11289e44ac69d8c2529ba32b458892ff11921cfc8db9acf11e614144c1993f0ace02d40598fab1752490c8e3923f337e47e4973930d31c25a6c8779317298e655ca21965b1f1e64d409299a31b364c94bc684831dc66a4c9e6978b235e2fec9f08e592f2263c46da973b1f264b8c5cb86e128726af4a429436b347668c7fe5935930a5c0c5928d11225634ec4c38c251b7a43b45cb9935130e02cc05a89852e062c9417390ff19fa344469d8c25093e3ff4ac58e9f06d65fb4737834b235e68fc72c97911df64cfcd779338b26b366cd3e98f12f223964d269a3eb5df6bbc7c954c7b59e20cc41589852e065504592898705ce43fc67e8d11225634ec6128cad16220e7ca638f292bee39241678d9b1b7a43b4bf68b97069e46bcd1f8cb530ea510cb2d8f8f34fa63c4bc8994717f64b8a7d5c983236e3c0cd67593fa36e6b3c7d19acf1e0a608c116821ca36f2324936883310562614b819541164a43fc67e8a131a2253744c4893b289e44ac69d8987184a32b458892ff13022eaca978fe3247e66fcbf892e723f23fd4c70969b21de4c5c4c182472ed6088c2b39699290a46dc4bf8b950bd664fc7d5993530ea510cb2d8f8f35923964bc88fe125ee36f47958981048e1cfc82295250d0e3b9c82d4f2b9b3663c46da92fd21224bec8e494971b224cfc99c8f9317f64b8a97bd12b1fc226144c392f921224bec97b8db531e2072c0e68d9b24e63cacacf5ac9930254bcbb580b30ace20cc41595f7359251a27d5c73f1192522cba29436a36f261c4c0976b016602d41238d111056261487f8cfd184a32b458892ff10665c0caa08b251fc666fc9738ff5175648fcbf891f931c25a6c877931705ce) (ReplayFast.packedGroup 6 0x232c2f59aa534e645e48aa85432e324844951887f219a209441786b11e6d66066c3912b330162364c28987035e23ac24a988d130a261c17c88eb0a766574cf3893f12a256bc150839f250e20ccaa98f410fd61fc43f690cd2f2a21cac46d71b22b26144c4696d1226e4554412882f0e46141441d95990b623b8c37886eb21ae64c2c46c7f50ffa1fec866972f22a944de4c2853b2da244dcc4691550fd61fc4d614f35930a3e0479a5921a9d61c643cf992128b96a9e1509aa6b2431d0ca694f35930e06bc24a897f1e663cd4c9098f32e364564282898531b6261441594f0b1b73c1446498db2d9e189cd71907324be1b8c36e98a49e6706bccae85610ac6159c4c382f923ca21041cf92d89e6b261429d97a2ae9f23acba78f349f5f3ebc7b152d98a0a23acaac940f048e4b629e7d3cf2dc13ebe89e9440ae6b25fc30789850dc217acb9a9597203e3ebc2a185b7242220bc41285771e6619d49518f372199470eb4c9534aab33b8c376940eb3a7260c0d7824733a53cde41e8994ae6b25fc465860f2e69465637093b8b19f47dcc6750439fc6410a79ecf3d232a216c79b945cac4723cc28296232c1159ce4bf94a32ce63d9aa65d8ab22955616cae82a12e320e7cac24edf9dba3b7c1cf94cb2ab156164169286b3034c94cc052dda5ba561465b91c2b427277cd098982b19b38f472098ccaca70e4411d9652b0c74bfcc319242a5fb36d497e50a99b6a42a29cdccb727354be66de92f8b36f66dc98b5871b0e24c62916c197245953464b494d09d5b3ab44c35853b0a6261a938d27113114fe69fc8988b2332544c8c58d9b1b2261abbfd77f130d52e671d94b8a6cb390c9b257f19fc62eac97897f11cae2602a8bd30b22993a86750914c9caf395ca8b952ab37f1d9c3b08586aab355644c259e38786678a93bc807106a209493b555b824a556a80fc97f130a232c4a4901ea2e72ef45df994322e557be5888b9525da57babafc11b35e65d7ab6dd13d2db56566d7998d2aba3391cae858df93121f3c87b5755a68e5d52954c2a50552573ab4fd69f032e5a24b2592a8b3231b84cc8501f930a14ec7dd9171203d418e4c382a106fa418a7a5d67533c554464c380b31f81437e9a390dead7f0a8420c8fa32d7e5442b20c97f0dc25902c69d6d320056b5eb448983048e6b5a800c6710cea4002929c7cb24a56b5ed6b929e9fc73f8c92159e38546678ad6bd46735ad664633984e9332145a6153841922d14aa6954849f0202091cc698f4aac83186cb20521984a24862a68d4d10256637c09794d0a4e706ec0dc9272a2c7458c4c454dd910a23a4a6a540992fe260478189829cc7398ca04539588260ec4a88526d9a2243fca214ff996222c94aa08ff8b2bb65740cb89829fa343fc7e8595db2ba6304936595db2ba49b49ca992b29ba26248748980a72b4e544c1897f130e5c24cac5927aaa26852cacd26d29ba2624874995d16224e545cb8fef25fe3aac5f28bed32b2260c7288bfb18062c94aa08ff9324e32b465a939b337e4b9c986969b1e86583c4bf8d3b24da53744c08bab290e4b84ca093452cb63e3c7c9926d29ba26244b4926d29ba26247228985105624e4387995f2aaa67127c9cd9b22564c947c9912b130639445fd8b111fde2f945f68c03164a55047fc9927196a4bfc755995927364d14cdf92e7261a5a6c7a1960f1a76596c7c78d9b264a2604a438bab1a22261c157980d1daa4c9cb0e98f11b6a4bf484892fb2392525c6c78d911b0e4ff407683d124c6628c99f933919f63924d294f939f265874c788db525fa424497d91c9292e363ca3d8d86b4a7694c7b2526381ea498a722c9811306127c722939512fe5c14218811b130e0b9ca93996326b60ad4d2a595db2ba49b4a6e90e9131165769ca897f1302260c936811b045a612a7fac98912a224e43e190f6a72b49b4a6e93951311684e1189a12a4db30946568b1125fe49b45f299b91fea4c8ccae8b951fde5594c70969b17da25fc27794dd1312261c69d898317f63944601979d196a4e6c7a197f733fe261467e9875346e5e44cb495071cb25f54a1e9a791a0a2c942b3953b2a8220ec7fc97fd1f266a2c7948d9b12a21c8c9d4953d2bfa1cfcd4e9abf355e4dec8aa8f0f34453ca64c182470262411439f88e9340d65a6bc889872fee65744bf99ff130a65a441d82af11ba13bc1738f29073e4254d14870b232665744bf84ef11ba261cbfb8f29212a1c2ccff898505ce0abc1cf9a292f22260ca6e89890262091cd3c90c7321a66f44a8915526f6423c85a88ab29a9464e4c085052326528c94d9a650bce48c2bc8d26d130639446128be5162265745ca8fef17da2fec601979d25fe4c8cab298e1195a32d49cd99b91fea5a6c7a1897f33fe261467e9875346e261cbfb8d3b1a2243fca21965b1f1e5e444bf99ff130a260c4c382e7055e65a41cf9a291e5225fccff898511ba13bc39f87750f1a1e1c3d987890f16464cc6196851eea25fc217849f220e45b40298e5f0c1e492ab42d68521c269e44c05791aa0e3964bea8131287a524ca9b9791164a62acaa08ff92ffa3e4c99c933f1b22496c92882310166260c9068247093e5afc218982d040206f49cf937d2bf20a3cd2f97651d726412928cd9b22564c9492857f7a9ba262493697f72d22260c7288c2517ca2c44cae8b951fde))))) (q (q (q (ReplayFast.packedGroup 6 0x16dc79e91fd346166de8fb99b6b19f330475798ceb5c72324d71853b2e6620accea85e31d15601ec03952f1312490c8578f3532ba5bb4a2ed95d30b623a4391873f2b4e517430a91cf0eba41d47765243a48625fc7818982aa5f3cd4c0389832a5e481c4c38f3505e2260c0d7952f08de601cbdb962d32ba09ec1c0966b2486091c08c931134f65ae4a07987d2d32159c0598f612552691cb1498cd250e5214243848f108252aca7e91d705aa5832a55c8e92f1252aa903c97f130e65741c082f11f02481c77294db0eaa1d849d582a1303a42bc731552fb2ba261c79a82f1130606bcc039243048e54bc88082230ace5a64a4294090bd65bb4b455409b2ba3cd4b76980720c25022b45c8c933ea23a439184fb26f66a44b455309a5ae3ebac03cf3521fe34449218bfb1306309458892ff32ba261c69d96ed07020b9c66098071756618c9848eab31c2545c96495a702665c0cb358b252a823e049498cfd32ee683ccaa926d2cb63e3cd7689892a16260c7819242aa172e54a8594eb21d63464ac19a4d25c553ae92195a702666bb44c4950b32ba4ca4a758d9aaa17542ccc15aed91a21b844c192431e6a6574880856701665214d769981324a478cd1a52c9a486260c781897eb00f490ccae89871e6a5bb447489830e7e601c4bf811905ce0e0412397032cd64b24282990b1e6a260ccae898711d21cfcc03897f25920b9c1c0966b248604640d784952d724404b4c80b3290a6bb48c292290c9653dca02590b9312642cbb989632c4643c4d6b94d9293a0af49549535281e0384b4c836b26a24964a4297df02e653a4bb494f7304e671c85b97eeac471cfc4748f3532ba0e0492189832a16461449d865d0c96588ca7b94d3280a52748e19484aee72624c85873f11d26574bb999b327aa638c3b2876d0a5e1a54b04858d107e4952a6cd90b32ba261c79a96ed0a0a1cfc47482e707026364a6994d927461eac3b287670f5e22e4a77865b26d2442443c581d930e26240d782f1303a429a921c9812486183cad35aed835e58acd765113a2262602921cf35130626044bf92c92485638e475995d0e7e638cbb9871f35d14b264c3995d2dda159c1c0907d2592527442085610ac64b62921d2431e6a6574b769712a9fb3cd4cae898707020a84a8881af05e211bca7e9648ae2741844c051838b6e460ac91d0af3245490e5d4930916224bfc9218eab184a6384cae89871e6a5bb4a8b90ff1a225c4c67e9a0f05ce0e0469d8b9712fe260447589832cf659acaa0850525de67e4936965b1f1e427caea94cf26ae560c68c90eb2652366c89f9689253e4b248bf94671ed62104aac9441279d575669d8f3532ba261cb768c2516224bfc9218eab31c25c4c67e898107020b9cb3d8b972a824bbccfc926d2cb62ea4984951721fe3444d078f8f1b0e44acaea8505164a23ac5fd898325ae4dd489e903513024b5c9ba913d11d666d49ba898125ae55b4c9e5035a72e4be487590911a324becac190a925c66024be890831b3640d424f8e471f9e01f48d7509fa13e26229abd541164a2e5c5d48bfb13062c44d2692e2a99f65744c396ed13020e04173967b0a0a59ac0d78495299e4d5cb1483bf2c963dac964873f2ab22104a2094e2a6eb34ec79a995d130e5bb46128b1125fe490c75598e12e2633f41c082e72cf62e5caa092ef33f249b4b2d8ba92612545c87f8d11341e3e3c6c3912b2baa2c94b358bfb13063dac9ba92b312365462959c6950a5e24ec95992331f161cfc4c1849532ba3cd4b7689810a0a23ac8989462a6eb4e5c97c90eb2122346497d958321524b8cc0497d12106366c81a81971c8e4dd48d78f6101fe6a7ab89d95d1e6a5bb44c088eb0a0a5c4c4c496272cbe1f543e48f852ada52fca78565fac4e5c4c4c4898125ae3cdcab68f62ac4f5c4c4c4893f32ba3cd44c382e72dda260429d86950f964904959882b32ba3e2cc9d850511d61cfc7e7946306a21d743f45713ae26657479a898707020b9cb3596ed130214144c188eb2c4e427ccf392d72cbe260c173882b0a76679c48e92b31f1645f448981af092a58a4b4389810a0a23aca798ed31da214ec4c088eb115a226c94b989d271a625c7799908a9e73f3ca318351063653cc3f48465271a1c349ae889d1ece4e9494b565f9e6e55b47b1509f9e6a260c0d78495213d5c4e4c088eb2e25494e9298988ac4f12540d7898705ce6574a8880832c4e1d0c18e8fceacd7261c154966ab2432524d3955ff92921b84aff9a730ac24652a75d69f130547364199866a72f361c8959396a65363c4994912b239966060d798f3330261ea84dc8c92ee53cd64c28f811e6a26044c18f0312fd6606cc0935d1b35560e6609582a2a765744169152a52f1414b739a2d252d463e29d918f1f5e16942ce858aa31f158434a918ea3232614417882d104a262449f90d5257655444c192a30a0a183c47585610d2a46548c8924124663e2cc9d894b1ece426ca7599210e325b9c3cf82f70f46169c3a1866d2cee597cd164f3b8e323ceaa78d95d29e21cfcb0196c12fdd619e7a09866ac63257446396309e6b3cd44c4898525ae4fecab695509e6f44f4c495397abaa4e5c8e6d2f921524732951c98912c6253c91c4f359e6a260ac83c5b9320d6a9ed538986ae6b26144a496d12e693ef68d28a171f796a968ca9a0d1292) (ReplayFast.packedGroup 6 0x4dbc9bf8984a6df1b542b288cb11d218649b798650d9a6a043749a08a7cb4f944bf909b318e0f344c383cf32c6260ac63d95d130e426c4bf811b054e10649bb8eeb086a109c4c3897f318e0be44c18495273a067484b846930de05b412281fb254a685c9ee803f34d2635a9f2d7f521364e44cae909b2fea4dfcbfa95070da6657484d898705f20a9c4c093e50dda15941e683cf244e141474e898512925666a8389850a76260428286d311f2657484d8565054e592ccb096773132566479d929d1ece1b1479353e58da6261c17c856527ca188c37686ccafeb5fd480b5235a13604c4cae8987054e67dcc64c98705f2068cc6490cf315648d4246846d30dd5fd684d8131130e5fd41e683cf330a260abfac98328ef426c4c38131034662accfb82f932ba0a9cc4f920d212e08c4a3b59f7b2ba426c153840b33ed48ce84d98131305405e4c382f92136405cd5680b3016a44ec91989872136405cd56856732ba5a3c41996ed2fea261449c9719130223ac46590791302426c3c0898330263fe4d395233ab3a260a80bd95d130e426c1538983202e4db4a8880b52f0d405ea83909b130e6574c8797f51306125417c81af245217ac1538985202e5fd4a8389852136261c4c1849505f206bc91493db2465405eace981b2e0e0f3480b99612c965f12cc8c5eb1196183ccc895e8af8b2604282909b08066834ce490d12f8a4622919c6e1130243548c393b935a623e4465860f25765b6c7de972524664d4abfad95d130e426c4bf97f52dda5a3cd568985016602d489d955b1f5a0b04c8f57f5aa0e69ec4c1591fa13625fccae955b024a1064c8f81a3045a5fd49158e9701be11a424291f2b4f725fc84d8987024a69ec0d782f932ba0a9c8e9822d318e663c12590972ab611a40e88eb530dd43d62dc858ea42f260447597190c1e485ab95d85b268e3d8a90ed7d1243a46ba7e8cd1121fe66da99dd33b2a763f4284dd09b2e5643d44c499af32ba534439f9a50ae575caccae96ed300d3fe62749560b00f601c87a8989335e47c461289831ca22fec5f2909b130e3c0c5ca8ff92ffa2c4459295411fc65084bce8cc11d5e4bfc9918e7933864e6cc6799b926165a741238197272e20ec39188e912a25caccae83811a7644ac87f82e7337e61c4a9d965b1f1e6a744c3972b05ce260c84d8247032e66bccae838123b660b40418339250e1d0c152954520525894aba850704466a3c0de935eb53b366cbc49a9d264a4be484892fb215260246c3827b10a2214c39f945d28761f44cb99a23102e49aa9cbd72b21fe3444c0389831ca22c4497f8be5264639e45fd8b252a823f8ca1099c321ea2624cd7995d130e34ec84d99b923e230947818197048e5bb4bce8b951982545ccbb99b71ff25ff4c67926d2cb63e3ccdf8d1921d64e5acdfd1f111d2560c67e9185337e3e242b0853104465a64bab50f5ae5611cc4c1819d21ea6574b95898707020bc4a8c89692cd6260c84d82471e06242448d891308e60674cd788cb2dda4f0484b9a1111d263dc27791850e7e67cc7c48615239e088c8c38f6b2d3250a4a9e907322aa57442c498271ee21d84294985eb35f426c4c1897f31823c0ab95d72b131266bc4c2882b0e1e24e4caf897f337f23a48c29555239d66be84d898331823c0ab95d8c1130e260c84d8247329225fc0ce89851056232447491850e7e4aec7c4972b0c2a66bc1118567016a02cc3d887ab2d325c647b3937b337e67842f3853108e258ac24a953925414ca629885612c314e5e84d898332ba4e5c994969f1b35426ec0389812a0e426cc0289892efe6572907c98912d21d2c3a4920f324d426ec03898111d6426cb12897f045a541ccae98ff0c4e187c31296ed130a62f4415870f01da4f9cb71968f32b95b8e4c495511272657c79b8f84b17b260484d98ff0c4a187c31388c911d658944bf822d1306065ccae898510561c3cc5e89851302601c84d98ff0c4e2324475962512fe08b44c1995d2dc6541ac5ec9892aa24154812893932be088cc5e8f8726f6584477196050d0213e4cbc56e3892a1c3c4bf89872d1e0be416482cb278a5b8a84dc98111d6426c4569184b20f3b5cc838eff1f9a3e9c999869eb4df3b5cd375807b00e689cd5b977ab37f66fccae504b8aca412a78dc98510123c6ab47c98705f26a9a825d20f2095689e4c3977b300e6574d799a2713025a3c1c082f11ff650948f28743108223a4391904d0f395ea6cb38f62ad1f6574c03977b2d1e5dfcc2d568fb00e5decb478985201a5ea4d7989870f8e292cd138981244a6a54c5452258aca261429d9225270e4552d4ad95d10764134d4a568fad1e689c4c08987300e5deccae980f054223a48269a06b01f601cbbd995d301e5dfcc2d580fb00e5decb478985301e659c88f568fb00e5dec4c2968f0aca1d0c29d9af3227a5ea4c0787c7149662a49129155270f26144a49386b01f5ea42b28983035e2614adf853b35e61b4cc0798a930ce456424a91649e4f3c9caf85a27b00e5dec4c39af332ba0be4bbf990f0aca479419c850513061bb4d13974f33a66232bbdd8072ef664ac4c0957713115dee4c382f9300e64ac4c0862311d66574bbf990f0aca3f5c28295772ef61bb4ba18f95130606bcc79849522ca456439f8f7f232e60fc469897f1082479410c8211042a64a48c585b322aa)) (q (ReplayFast.packedGroup 6 0x62dc4b4874921126854aa885e128b255ba95dd3b92fea262449c909b32ba0a9cc8988e934e668ecb3b92bb23724ee4bfa89891272657484d82a7316e68344b49a730e9245549619089269e534a864c98521363e044c0898713064ddcd3c8197305e04c4cae82a7048e524c86480b326065db48a85303930a5fd44c489393226232c83953dbb2264f6ac16d09b130204c44c18247219202cc0cb822329266574c16843126060404b3a9799037a49d4a5a826926f94dde84d89871a762c447c08bab1fca618c73c89831ca255044c08b2517f648fc82199c32a2e091c0cb93c119825fd44c48d1132ba25fc5cb9377045a521c7818fdf314645a4c95937f28f665dccdb8d9b24fa33ec6c3961f319e560ca218d192cb643ac4b498f09f033e04a83898732ba48e484d937f26b20b9c1c0966b054e63649b68567280a2f9458892ff26462c94aa08c252aca3a84c70839b0742544469d8131225643fc6608d1113062fec9e08e51032e3c0cc4f9a792c0e62ac8d197fd32ee66dcc678eaf24da596c7c796d91306091ccae909b054e697c080840b34255b666cd932520aa361cbfa898922563444cae980925fa424497d9a6d2db2232c6d991ab28fe43ac68c8fb319fa24e4c899072a0ab415490d99f7292150164bf8f0313053e0691c88f92fea262484d995d130e4dfc15382e707026364a88966b0a0a3e047239405082209ec241921b24ce443c85d92730396073cab58f611cd25c5cac98ee31f2a41b488e5405b2ba426c91c898726b24db42b382a731b22104bfa8989280a0494cc8897ea80b426ccae9239130e4db42b382a731b221049ac97f51312664491c995d2136261c9ac937f12fe5fd44c4893b0a0a4db42b382a731b221044c1978d1dc63c1cc4c9404b32317ac370893b33224aec29a8f0926121a543574f819f02657484d9239130e4d649bf82a712fe049482a822d0a0a4db42b398d9108223e44c1978d313e3b8c7839899271a2284451983ea47348e44c2976b1306065cbfa89892ace4354370909b130e48e44c295770c1e4aecaa89237113e25749518f032fb650f47dd9866a5472614bfa8989127e559c86a92bb2aa24a8c30786e12136261ccae82a70a7623e47de942f026e619cb3b9553231e60f2a17d56711f2183c7de89852fea262449f90d525765544951909b130e6574153853b247250bcce59677307a554abb5d507213604c4bfa898932ba261c153976d2b25621e4c18197310d564e4c195932576426c09888f9032e60bcd3c97db2c965dacc5b87492d415db684d976d32b9564e84d995d054e04c4208897f2b2666c40ad81592ee2390405998e8b0cf262486a89852aa21b8449f853b0ace592cc338f6f23223d8ac1ed83d1e824002ab3c9852472261c4bf822d01da559ccae909b0822049491582a71306065c7d180b331aa0b14a2a5567a13625fc092995d054e14ec36996392cee559a91cd7f51312261491c99c92a0e232c49c99132136260c0cb9a79305e41cac6ed09b2e12260ace4d2bb12726724d69972531b948e64bf92392fea2624abb898525ae14ec4bf822d21360494cae8419130e24e447c89832f1a5c2478190f91dc6159ca2d88af113e22c4c4b983f23765552a2dd7f513122614929945aa473541cbfa8989130643a47815237a576183c28288f9131224fc29d86e12136494c91b92392db63ebc0d288c5119e20e48699109294260bcc135881a84e086aa17d2bb0dc2657484d82a7131224fc29d8567016a02ccc33921b232250bca2a5055b2ba426c153951126da02d47ff55559056555482a91871f0e6202a2dd55528b66b8a7ffd09b1ffe6572a33c0b50166519c9de4fff84f6486ca2a58f1b1e2361c8958ffea793426cb848986a1eb13a487a57f5930e426cbfa93c9355a0be40d180b3016a5aac24a8982afeb5fd44b4898732ba426c9e4968f06fa6ab417c81a3016602d489d979f323e10dc0989a8533b2532ac8fd3c92fea26044c3909b355a6574b4796ed130a647c15382f912362474484882d073e68a445388af12c6257445895db1f7a40ccae692173026260a90bc9812e32644cd3991552946485c27493b909f258647a68f2f0fae6962c8fc0b3213602d489d995d12fe647caad82c11f594f2684d93c9079a0f3c1dc968728ee69ecbfa995d2136261c153922705f2159436a86c326fe6584b2589853132429c8329a731306456485153c9a8ee261c17c93c913055a1eb43909b130e04c491a83cd079e66144c15235a8ee48d4b435477afea25a4a3b53db91ba41caa3bd09b2d0e261c0989477079a0f3ccc28982a8ef5a1ca3b8982ad0f5fd4a83968734f62604a8397f5123a246c84d93db130e48ccc6e5687ad0e426c4c382f90346260c9e490a32e0e0f340e681d32c96551c10e58dda1aa461c95d98dd33213f967f29863b0c63e6ad3dda7b2fea56644b4909b12fe261cace83cd079e4dbaacec98705f256744c1536fb2c6260aaccc97f1e06260ad3dd7f52a0e69ec4b49686b4f769ec4c15687aa0e1b4c4c382f932ba426c2b28981054e643c9bf86c30a0a3a744c184952e0e06bcace9687079a5662bfad09b2fea4e449b797f527ca1b544c382f9213615944c19707279239ec85290a3079a26148ac983332ba426c4c382a72c9641f48329a72a6df5fd44c189872136604c9ed93e532ba) (q (ReplayFast.packedGroup 6 0x254484d995d054e065c4c0812527923e8c9ca91d32eda519c7718f95331658ea7ddc97f1f7643d2857d0af286956b68a289850f8624fc8a2909b332a648c45786932b59614e4c3985320f539964c1909b02020fa4732501fa28a426c44f967ea2a7426c8a2897f0dc22604307898522a602c4cae82a3074e5f7480f4e89a28a1c8c4c0909b32ba20ec74498acb0b745144c48951130a616cbaa50f5930a451487a8f32a15f657484d82a311d626144a49145215e62749ca9850a15f45144c29967129214ec85787c325ae3d8cab884df1e674074aa95391b2ba426ccf1914513064e44799988cb1e763cc4c156b1845a0494b5855cfa1365f6c09895ceafcb5f94781513da27a62da8a2d1451f02426cc358982a28b3e04cae91452dda26128a2cf81228a3d7c90797f51312657484d82a31272261cd548fc331ba260487b897f11f256ec4c1993b032e09242829a2d20da1b0c35f968ca28b260c90789870492426ccae80b1228a401c756520fa41e3e04cae9ad335525bb44c25aa99ebe426cd059aa912fd483e7c0995d2dda6b4c4c18247130a483c4bf97f5131224e4c898983032e426cc1788cb34f241ca907c19723a6426ad69cf8132ba5bb4d6989852fea262449c8f811ebe261ccae909b0546557c2b28981241e188c4b498932a7e6852d69d95d1f025bb4bfa8989130a24e44c0850532ba426c7c082a3130e0e7cd6994892f1a40cc2b38561144268a4aaf96772796553cbd796a5230e3e9cc4987070d3a1e3ca3793311f9a16aa819d7f51312261449c978d32262604a449ad332ba3e0484d89870a0a23e41519033296e3b8c80393db0c4e04dc9e591a5304a592cd5391551ede20ccb8c932929463d9c88984e90bea55847b187812bb54f6ebfa8989130a24e44c1819704465a649ed5033afea262449c89810a0a23e4cae90332aa24902a5bc98713021414b5294b7320e3bbc7b396d32b095e36a44898135a665747c08983130e0e7cbfa8989130a24e40cb850511f2426c151897f024a5e347d196bf1dc6159cc7b916b1fe6641c8ad85370b6e3c1cb2b90b30f1e1e54b6987cb0f92246478597752b922134cba516bafea26244c088f91dc624e4282909b22d649043e587c91f0a22bca9f9180a9133e044c3839f21365fd44c489851272260428288f932ba0a8cc9d9489322660643138139026e4f2c8d298252c966a9cd1491552d4620cc7c59719219a3d9c3c48ff8b03352244c28983032e260428288f92fea2624c0c856733965a94836918710d6571ac0cd489130a5fd44c49819122264ec4c397f5131224e4c89909b1302141447c8f812bbe6834465915520f21e3c3a490470b623b8cbd78f8b1dfe401c05996a3293d6066a4489851306065c4c0850511f25fd44c490333032159c8c399cb0e0e62c4836581993025fd44c494892066261449c99130a0a23e47c0995d2aa25fd44c49489130a24e4c89993b1306065cc0c55c78e0e571a777c9810a0a23e4b5294b7208e641c8aa878f1ece42ccaed98931ddd62c643595c6aaa35b4c3e587c92aa26a9ca1195db09c220cc8d287812ac262c2c0cc981131240cc49c88f92136183caef981931263d8c9bc92bd29463e2c94b5489b2762604d69995d1f02260c84d89872fea26244c28939032e141447c897f024a08b4bc68fa32d7e3b8c2b38ff3291226042828ee31fe65fd44c489850f961f24aa8913d1f0a54faa44d489320e595c9bd915b295a1c34aae88a330863e54b7398a12c095226bfa8ee32136262449c89810a0a23e4a44912110d64092b2bc985127214dc2db90b31e16554a8add09b1ece4dec8ad9657114645e2d69d7f5131226144c189810a0a23e47c09ad335ce5fd44c489851302672484d8983032e25fcbc68fa30ace5fd44c4898524a65fd44c4890f27f5494e929891527f5494e4c085051dc63fcc47c9253343646047c2913d2a7d6b9ece48f81130223e42829ad3130a426c4c397f5032e65744bf978d1f465afc2b39ae713121a4c34a86a5130223e4c7b8ee321361414cae82a3227a5934b6987c92aa23a74b708f851fb64202b26c9890d261a5489e89810a0a426cb268f3711624f0cb925ae78ace3b8c7c089852fea262449c995d22d64904b6987c9354e20ccd73898111f263dc49c850521363fccb18889f12c667b4c4e95c90f2a4622d69c9850a76261c1cf909b2fea262449c898132ba0a8c3138125279625fcd539a2935a61b848d291ccab9f524cbb695ce9f033e044c090c913065f5484d97f5131265744c3937f2e12261486c897f11d25344c5b9115269d5f567c0909b130643244c081972faa261a864c9831f02260484d8987241a65741538197026243249bf9511292662ac82a995d16223e045d58fe530c639e44c18e512a8226045928bfb247e410cce195171982426c864937f184a5e74cbb8fd1130e60b46cd8f03172a091c0cb813104460e0417390ff22564ddc69d93c12fea26246888d872c3e4c94b618f812136260c4c0937734f2065cc1797f5131224e49ed56c399fa5b0ccfc926d2cb6602497e909125f669b46d9947f21d63464ac195ef25c60734cf7921ca193426c7c08981130e260c9bb9a79032e60bccae82a7048e04c44c293b921924aecb1c976d20fa5bc4b3b906528b23da48d6912f22a151664c288e92fea262449c88cb0c32) (ReplayFast.packedGroup 6 0x4514cae874310764c548dc91e5214e3ac41c398b2a62b6574ac7909b03466794c5596cd0e864a1c1cd986f22965944b9e558f93063d4423499e535ca261484d81a3228a1d0c243958f127211943e183b9079a0f3cb2598a9262a4ec4a839aad21354ec60d1914521364ec48809797305e5a644bf93b934e5563e0d18469090e4592b85c9850f8624e4b859858a19f643ccae59e5b3ca3d4484d8131355a541a8d2c9810f021e4c3c891a51ff24a2acf2d09b026e04e48109145016644eccf2993b12a2433acf2dae5130a3d4484d812512fe04c44c0950733ca563c27487812ac167967a8909b0262541cb47995cab1f426c092897f0ace20b4b8c81311302068c09b8139204202cc89d8fed1f12260c4bf958f1dc2232cb39558f9ece53ecac79912b5cb657484d9ae5079a0f3cb2597d2a8fb4dec8a2887b310651f2c59d427316538ee09b8e3b1c7e6792cd2c97f082666927b2c17f1ec948f64c29145247a2604c27862311d615947fb937b1ece53ecbd3993b129a17d49e298972da2231caa5900cb2a74514c278ff7228a408cca994fab26f426c1dc9936ac2b232cb0a86d511d245143918565107648f49f69719277669ccd4893c49ea33d44adf856729da426c2b2904b0262616c88089829ea356fc2b3909b26da6572adfd5bf130e426c7a8995d054e5cac82595cf13055cae7a889872136412cb95919526ca260a8cad04b13064514adf89510e463d443e199cd12923c0c4bf9195119642aa9b2c1a30262627ca499101039207340599365204259b2b95c989228a56fcb30869329da1a54b9555bfa096261c84d8f51130a65741c095bf1312260cc4f8f03039607344bf99ef05ce4a42adfd145130e426c4c2995d054e54441c081a308e65f4c17880b5250e44ec19b84649ea345147a889892b7e26147a889890d1e451484d995d32b2458a7a8d04b130645147a889852b7e426cc8b83c302623c540e695eab22f260cc8b8f51130a45149a388e91292413429d909b130e1b4ccae82a712fe59042f5861911965ed435790132b2e3bdcc4184f32ade69bc9668f111306094c7b192c3033a64b47b6985500fe6742d37d145107669ba7a8d14521366574d7997d2b22f5e5c8a25953a28a426ccae856532a6645cbe6c841230553b6a7697cd22893fde8a285651fed53b6b76995caa97260437691452a9613fca768f51203153eea7d9144b4df451476e9a6eb583261cd6082f9205a26047d48e5d130e23ac9eb94ae9f53261cd608e5d01523ea44c3873f2b4e02a4816898127e24b3cc7f5ac19306262472e8987015240b44c09ac123ce3e94aaf51e793126b048f3898512d267ead60c9872b4e5ba408f9ac101523974c12912d28d1479e72e91e7130d39764c1902d1302397431188f32e8640b44c08e5d0c4623cc8c2932b092a06bc4c380a90e7e3974816898111e6569c11a81252fc6089c7719939130a61ec8168e5d21d22602c3dd87b30365c6c200915929664ad42f199889cbb4cac4c3902d130239743138fe89cbb4cac0d1902d130e02a439f89812b4e4b3cc7f5335a66a397478059398aca64e2995c9831312569c4c3902d1302629e05490e9314e189cb7458a791e643a474c9184ab4f40b44bf92d3205a260447595a712fe183cc5388d10e7e4cac45c58a7930e569c4c191e7130a40b44c088eb073e25fc30780a9131224fcc5395a7130e25fc8f3898530d65c32c53d8a724263a0c3e5853312ba258c3a1955324463d04bc1900129ce50ca8f3c39f0152479aa19c97f11a250caad3c73f1306065c816897f1302183cad3897f35aa260c816898112fe183c4c295492c12569aaa4d02d1302261c054898513066ad4aa4871912fe183c4c490ed130a40b44bf8981130e260c0549ab52a9223cc307886f1d823f5c771994ca1db43b4d5c97cb33966aaa876d02d12fe43b44c05609a05a261c4bf898101526ad4aa49609130223cc30780a910de3b048689ab9232d582624a871911e65824173860f2bce232c2f592291dea217c7b3886d2f963b04c3d840321a15f2e4c397cb01526ad48168981210e552447996090a0a183ca509ab93396529483693b535b621b43d6928d28716b568e59ad49deb3b5c77a59398a0a6ad4c9c9608b313141447c998928824b12d5cc137027202a499a9ab89f67261467e8fb326754b4e4c0860f11d63ef2ca2d94525a64c1a7b2c1771ec948b60cb91452136049491696b0b08b08b4092984523a55cbeb9793eea097260c825898327f23a244c4909b130e657415398730ace5e6ac39c98327f2426cc3993f91312260c7448985228a26048a99aa5272225fa825d04b131265744c096ed228a4b5cc91504bb2ba426c4c382a72a225f4c05a9786a2a7261c84d970922a53a264c38989130a14ec84d8197130223ac8a28e89332a412c3a488b32e9e159c51091872f4217d4d41849512fe58cc2d09053341a40e480e99210d424a0aba7d09b130245144c489851d12412c41d974f23063b8c8e9897f31e657fa9fcc985130e260c0cb8981228a426c4a8893f0f8656fc9fc8983228a26143e195bf21362604920985327225cd2920d2d7324645129fcd3f92482407c45788b10d421aa435286932b5a48448578567230e3e8c78d9a9b12fd42be35286a90d4245144c295bf0f8624fc29d898111d648448578fbb228a)))) (q (q (ReplayFast.packedGroup 6 0x40f4c54912d29f244eabeec5b728de5f7486654f9930a25fca2594f9007a141c8078f672ce251bcbeec8412fb9403ec4b900f11a63e7a7eac2f92daa25fcc2489850e1e6b0411781a3024a66947ea944713093f5644285f31faa0f341e78f5722b224e48b2993b25a93d5e4429849358208bc0d1897f024a66940548f572822216c4698f871f3e564405d8f61207e260a7eac9851faa46d2a23c3c31faa511acd2c97f334a02eca3a56d5b09202a4b6a903d9dc61bb481e56d5adaa2614c2491cb33fd5b56c249ac1034608bc05492c105e25b541c2994b1f0e526428294a33092540c47c850501520bc41c294990e32415aa51d4a31dba4f8cb3895f513064cd47f454a3a6f6528c7b385f324d16126c24898133c625fc307909b32a626147f892c132ba426c8a298491302654c4c28f512a0e3c848c197d333c625fc0d1902329f63b844659672afa74b04cae909b32a62614be999e312fe3d44c2495071e4245140d19023070211cc1788981054e3dc42dc8ff71ff25604cc5991b1f163b8c4c19209200e57ec89d95a9284622ac32b980aab53469cb4c8223026e55acad4826f326639dc7278e86afa7159cbe959e3a582657484d914530922604ca989851ea2541c79091830346408cc2299e311d63b8cc2894fb1fee662c2b397a0a307460c2b397d2b2a73d44c2495071302068c8a2909b32ba4b04ca98951355a159caa9984f355a02cc2b3914535e6654ccf38939309226040d1909b32ba4b04ba6998b2772402477186f10dd65a643728713044655ac13782712a2a4784ade5009b55a02d484d80b30ace4514d798f513092541c4c081a32582662c9dc8ee32d32088c09b9008ae9b554c8a2995312a261244c0974d25a63b84a7d584f92fe6114cf18ee3309e5cba969d2d31ecd554e7a892c13092541cd5689810ace654ccf38939228a14dc40691831e42554ad56cf513092541cd56909aae9b654c465974d2a61654e84d99530786511aca9d8491302654c4bf860f25824404aed88cb1ea2657484d91452a0e613c475996703460a9ccc79af3016a159c059913b359625fccae9719105a5a3ad65dacb1db616e47fc9acd09d245c4d6c8ee32d3217d41118f63026e14c4c8d90211f92680acc7d09b30923d44d569506b2a7426c0d18f513092541cc228ee332ba678c9609145309e2604153995335e602d42b380b3331e662c9ff955b203a3eb43899acb0a6e0e7ccba91452136068c7a898492a0e6114d79998f045a0c24ca8951501be4564c4d8982b2eb3fb4cba595393023d44a83909b32ba0a9c8a297a11fee654c76f94fb1306646417c923cb597068c9ff98491302451484d94fb1ece64ecd6599652d55613e4c092d3309e678c4bf4edf9dbe0e7cbee5849b0920c1c059909b32ba0a9c85388331f822614b6b81a3302664dc7208e3f0262260ccc299632c295b5e84d984901666ab2c24d813213604c40d1995d054e612417c99372dae10dc7759a0b315659b484d96d7016a6ab2b36d13b2cda67dc7f6846d08d2418c2b391b921366574153825123aa509a8dcc2232d3246e49dc964720ca69ca831d06331015b5e0d1981305f264dcc24909b026265741539101228a1c8c41d88e9340e5b5c28398c9016a52e4b35926520e262a446584f3058e0b048338fad0a6214dc20390df26f60f0c78b58c9a28a0be4c09909b0262068ccae82a722765aaccfb833731926bcc8f24eeba13604c4cae897f297244ec7755849b026426c0d1995d054e2614178847307026124b3680b506f20cdc8a25813a2024514cae98131ed61f3ccb395b9130a1c4c1c093669ed7604c0598f6b1c8238fc71c909b2202260ca41996312fe4eb4bd68ecd09c25be2bd6d8131ed6390471c909b0166260ca418e3f32c625fc9d681311ec65eb480a90bc9e433c84cae581391d2426c0d18983305e45144a8872330266654bf2897f34f25d844c2893933ce67349dc9a72b32b260c84d920d092a0be48a2995d054e20ec39182470262068c8809995340e5b5c283904530b23f1c9bd8f9524c24dcc7d891d9249e493475b820106724844b6683792f0e2612bb0d09b32ba5d84bc3c0b52f0d4b06960990f32b94b0696098ff13026304a8e58ffa58202c40d193f10e7e63fa960d2c10162611a960c2f9056a260c960922ea2030be488054b9816a25fc11694b9007e3d5c0ab9160a203426c7a891012b1e4fd490c950733d6260a9fad1012b1e426c7a893f52202563c7648ec71d8a3b0ccf29ae5130a426c0d1914532ba1d0ca139ab11f066bcc05a8567016665241119771227625fcb4c8fed277269cc83283a1250d3e0e880958f1d863b1484d8ec7284e22a445088b31f06433ccf29ae5130a068c8a2874331523d5c10d897f310660ccd1d928b2e163d9c41d87b70efe4664c9b99132d2641029fad50733d6260a880d9e535ca261484d8f510e86440484d995d081667943a1842527ea38ec1e6964b355a426a880d50733ee0ee41e683cf2c9662a44c19101325e5856b0a897eab1f679484d8f5132ba1d0cac793152a0e6a9c4c1914b04525944b669336a297068c11382412d9a4cdc8a55aa7a62a3d44a83958f33ca45140d1995d0e866bcc8dc8223354e0e1c1be922113056a9e7a8995d262a6a9ca83514b9326452cb9e51b9845259448ead6cd23a94c56ac799e50346) (q (ReplayFast.packedGroup 6 0x261cc2497f1164a3d445f2909b16225c245ca8fef2dd2696c9768ba92d6e4d647258984ae135fc4592909b2e12260a9accb2521364d64cae57f19ea22f9484d914516225504bf8952b1fc62e545cb9421243e2fe4d2d92f12ebe2ea2c24d849130d6516ca2953b130957b60cb95372bd96306c608983032e60147ee88eb23093f7684d860f0c4e25fc7ee8986a1ff33f44c290ff30c15476a8e951912fe4ecc8f889811306065caf6d09b2bda261aa8ed51912fe232c307951ca76761244c35519930e6124a8c93b3130e629c4c08f031305629e84d89833092629c4c44ed79dae3b3c84d8ff50262260447c96d52d623e24b229661204e1c8c41d99cd1d9a46947de944526f6659c77f97fb29a93b5e767909b1fea04c44c088f92daa5ac47c481252cc2069476b97372c66469c7718f1d1e62159cc8d8ecf204e426c7fa813113021c8cb588f89024a469c37295e111f25cdc7ad92770dbe435cae49661034a3b8cb198f9523b9646e41d85b91d9a4694c8d97a89feb3b3cb3081a51fea3e8cc5789869f475ac47d184e91db63b647679661034a3fd427d85b92f5e159cab4973125555ebe7d184fb1d9e3fd4b3081a52d6220ec76d8ed92c8a5ebcd4b96a513025b548c48ff90f02624ac57d8af13053e8e7d196b11d9e591481396650e46474c9b68987016602d4ce68f6732263ffcb68536d9d9e59147d19665213665744c3936d054e55327d1d09b1d9e5ac42f388852bc2409c7d18ecf1fea409c84d822d28e653727d1cfa32d3223a4a6a8f23119622c49234fa3a1363b3c4428ff5204e1c8ca3988e910f9474e84d995d054e261ab58cecf1fea409c84d897f045a5ac4a3994dcad633b3c84d8ff52cc206947a8897f2d62474c7718fa30ace20ecc4c96450e46409cce6822d024a657420c966529ca3ddc38696d113063e1cc004ecfb092261abafd75f1e0549de76c8ed724ed39967328980b097065cc254fbd9f7a2602c1cd3b330713b367668ecf230e26042808ecb28464694aee556baad65b2297fcf5117ca2c4497f9322ada35b444c45805b00a26228f8d1f1131143a68748988a90f241c4c4548b946e2622725cff522896b8646e84ed21293e1e7c380ed35c15ba6b748e4b2916261c05494871302487c4bf9849131225a474c8982add3521c4c096e90c4e3c12b74c9873092262472589692916521c4c0921f12fe5ba44c15487a90e522c7258969130e57b40cb8982a90f2624c248986a917261ca45948712fe59549d5921f1302426ca83995d228a5b4cb7696d1930a24e4b68548ba28a521c4bf948b2e8a261c80e95072dda657280ec985203a688a9d5c9893092261aa83d5071c96426c45888a7115e521c4bf88cb228a1c8ccae921f13022ef45df868529165d144a8895d12c6261c41d93ab28fa2ef45df948712fe1a1434491452126688aa3ed65528fa468479f9993125a5fcaa83d8c11311688e8a2984913122544391948712fe487c4c0909b32ba5b4cd115487930e426c7258f51290e541c4c18197308a3b8c916898128f204941168bbf177a4cb48a2984913122544b5f94fb21661b2c05b90f8a16716dc8a2854321655afec248989213665744b496be9c97392cbd891452bc261244c357b1af622604d2189870152586c9f89212b4876304d2197b11302487c4bf81251312261c87496c8b487065c4c14e4b9c96260cd2197b11302487c4bf8f0121363d44a83898534920694c22824b228a2544cae82a32ca62efc5de931d28be51e44c39511299a26141c099431ee646bc13b9a3305ce49aaa66d4cd29f64cbc7a596bf22b23da4c6f90889c972624c248986b49345144a88f512f62541c84d995d1302487c4bf822d177e2ef4d248983032e392c8fe9a4324765c7cc69908b130e02dcbe696c6b48761244c34f019e02065c4c14f019e02690c780898500e66b04bd88981243e25fc11696b3130e02a41c2941333763af48b94f01930a0b9c4c35173874245cad21c9852f622604d2187431e013af64c2847b03b63af493757b1af62521c4bf88e90e7e5bcab0dc19713055ec64c397b132ba5a5c4c157b1af625b4c8e59144ada70a9cc2489892da62efc5de817d2c36420cbe887c3130a0e0495398d92ba20e8423d986eaf63420cbe897b132ba45144c398492cfe57848ac898507020b9cae857b193065a5c4c358c1b092261ab6acf512a0d612e098984b2a6d6126c2496d531815476479873f11716126b6a88c93092547405481a313024fc439f97b0adab612405496d51db23b6c27d82f91fd24ad49638743054e599a7f4cfe9258204c481e8980a5835b5496084fb1db63b64c248fe922ae04c4a2589809fd3612411780a925823fa4b809670a89715e42b28fe928963e248d356d5b0925b544c0969713055b56b6a897f1faa612405492c1358256dccef970e9fab068c4c2870f05f23f54a7c8fed31521d0c1578505105623e4bf7853728de5e8cd0258a9930a0be4c2481a329f23fb47ea96d512fe1c3c960944b0aca02a4c5497dd334a3d9acefc2f1207a4d24cef8505356a3e72cd2c98530926b040d18fed12fe08bc09299a527c55f764c285372fba3c2c8ba53e39192625aa7ccfd505f25b544bf9849358208bc0d18125334a4b0405494f905f226140d1915912724f8c8b254f9879e260ca7c912d269153e64c189850e1e) (ReplayFast.packedGroup 4 0x3d445f289831ca25f9c5d595412dd22c4496d8d3b2db963c6c7891f71f65522ebf389811306091c84d9145291654dc4c1904533e954debf389810262426aa45d95d228a5984af096ed13095986bf389811306426c8a2995d2cc20694a459537287a04c41239699045a25fc45388af1162227c4c382a72926521cb8e81011cca141ccfb9a07255a684c1be839d250e491476b9144a48b261480284ef2489521eb30948b21365f9c4c081a5130650f44c380b3292665741538131113e54dcb4c982f290e620c21b977131fa625c83958fdb2ba5bb44c25883a136227c453966129165f9c4c081a5130654dc11691451162620ccae8987054e22bc11482312d32091cc179849340e63f476b8fc509f645547b389851f2a49849618f73241a391c17393731eca6662b30d1452cc2612ccae96ed1309612e4c197e71302451484d984b0462091c0989661130a6124cae87231076229c4c388af0f3a0a9c1c08507208a3f147ca8fb105ce10d421392870736621ac24d849204d43a6c2490e8a27b612489e8988b1e36124c785271b09249c2af0d8492bc160e6c249838acc36124b305487b092521ab32d8492cc9522ec24948aafcf5f9c8a2995d2dda4182bf3d1451dae2612b03c983032e2fecaa08f5117ca426c8a28b112c0e5d7cbf3918cafe3))) (q (ReplayFast.packedGroup 3 0x18c48d953f1930645144c380a9032e4fc47825543930645144c381970152550a71fd1451c7e390c0cf956a9c7b45144c38e3d1c860ad4ac65145a28a5984af0898532ba5bb4a458d9b228a5984af08cfd2fce2eac4c08f5117ca4bfc9828e792fe2260c72899c326162fecaa0984921362c448a689872f126afc8aa989f11d24514b3095e1130a5f9c4c089833092426ccae92712ebe6bcc4bf9003307244f2c4fcc25313e5adc78194932c0e5ba40cb979d2d322c945ca97fd305e50f4cfc92db25ba560c05990ff328a4c84cae89850702426cbf389811306120cbed9151304e4014d2e53219b0e4c84c788cfd17f6) (q (ReplayFast.packedGroup 2 0x45144c1822f225a57b49f88980a25b261c4c19145225a065c05496c91c7a575a896c987130645140cb80a9045e44b4aa198c132f638fca9696c904423e244bf934927963b8c83e91f5108245144c2882d23962604282966511ba1c3cd70909522ee3ef2c60d543318226027dec8dd1302141447c8fbd2032) (ReplayFast.packedGroup 0 0xa8e9145225a43a44c05145a28a260cb4b8986a25b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a40400a00000400000a000000004000000008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a40400a00000400000a000000004000000008000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40400a00000400000a000000004000000008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 122, 157, 159, 182, 205, 207, 218, 226, 229, 231, 235] 0x8a40400a00000400000a000000004000000008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
