import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x104a07) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12a824)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xb4d62234)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11de34270)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x106605262)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd45a1246)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x139e6c280)) (leaf 0x1ee39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x5a034)) (.fork (leaf 0x19a2b44688b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xfb5ef3dc)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11f80e)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x12d653278)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3544e895)) (.fork (leaf 0x1b627c4d88b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x110e1a432)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe05b9370)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145683286)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x13224444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12c8a8)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xbdd742e6)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x125643484)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xee19c2b847)) (.fork (leaf 0x1722844c889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1338b6)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdbdb024a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13f677282)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x12222408809)) (.fork (leaf 0x1a224447889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x130830)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x121892)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13466127c)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a233c668cb)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1368bc)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x149e8c516)) (leaf 0x1ea3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3ec758db)) (.fork (leaf 0x2022043c861) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12b826)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb8d6a236)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x121e3c272)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e27c4b817) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x10960b414)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd7da8248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13be704de)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2402803004003004)) (.fork (leaf 0x11518d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xfe5f525e)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x120810)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13165b27a)) (leaf 0x10f1e3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x63e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x113e2043e)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xe35bf24e)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x147e88288)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 36 7 (by decide))⟩,(bitC h 48 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023c460881)) (.fork (leaf 0x15623445883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xf75e725a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x11e80c)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12964b276)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023e440879)) (.fork (leaf 0x1762744d893) (leaf 0x15687c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10e615266)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12681c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x14267d284)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd0d9a244)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13766727e)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xb0d5a2b2)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1378be)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xe7dc838e)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x14ce92522)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 34 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 0 2 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 15 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2022043f87d) (leaf 0x1478de))) (.fork (.fork (leaf 0xb214424809) (leaf 0xeddd4254)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xb6d66234)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x11fe38270)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x15a29416825)) (.fork (leaf 0x16e27c4b893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x132834)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xd5da4346)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13ae6e4da)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x72064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfcdf225c)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xc758723e)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12f65727a)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2844e89b) (leaf 0x2b9))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x111e1c436)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12789e)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x146685286)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 31 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2023fc78881)) (.fork (leaf 0x19226444809) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf55e3258)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbfd782ee)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x13b846)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x20238440861)) (.fork (leaf 0x13e2744d893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10d613266)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14167b284)) (leaf 0x1f63b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16228448889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1025fd3f8)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xced96242)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x13f84e)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1d239c728e3)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x117e2826c)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xe6dc638a)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x14be9051e)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 4 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(prev h 44 4 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x18622c41803) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf15db256)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xbbd702de)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13a844)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1b22644b889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10a60d418)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xd9dac248)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13de74282)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x11620c05803)) (.fork (leaf 0x19e27c4788b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xff5f73ec)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xcad8e240)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13365f27c)) (leaf 0x1da39452865)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1722dc5a8b3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x114e22442)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xe45c124e)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x148e8a512)) (leaf 0x1fe3bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 18 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 14 7 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x87)) (.fork (leaf 0x15a2444688b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xda14426845) (leaf 0xf95eb25a)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc357f2fc)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x13c8c8)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15787e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10fe18268)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xdf5b736c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x1438d6)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2744c895) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xd259d338)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x13866927e)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb2d5e2ba)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11be3026e)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xe9dcc252)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1468dc)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021fc3783f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xecdd2254)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb5d64234)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11ee36270)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x107607262)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd55a3246)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13a66d4d8)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x6604c)) (.fork (leaf 0x19a2744888d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xfbdf03de)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xc658523e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13d84a)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1422744d895) (leaf 0x2b5))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11161b434)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe0dba372)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x145e84286)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 6 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x110a1f)) (.fork (leaf 0x19224444809) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf45e1258)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11d88a)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x126645274)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10ce12266)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdc5b124a)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x142854)) (leaf 0x1f63bc768eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x15222414809)) (.fork (leaf 0x16224446889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe214427849) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xcdd94242)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x134e6227c)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a8d3)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11762726c)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe65c5388)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x14b68f28a)) (leaf 0x1ee3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 44 3 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x12622c41803) (leaf 0x148860))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf05d9256)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb9d6c236)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x122e3e272)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1622b41882d)) (.fork (leaf 0x1422644b889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x109e0c416)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd8daa248)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1418d2)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19e2444788b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xfedf63ea)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xc9d8c240)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13e8cc)) (leaf 0x1da394628a5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3ac568ab)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x114621440)) (leaf 0x1ae31c4b857))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xe3dc024e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x108175) (leaf 0x148689510)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 7 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x85)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xf85e925a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xc2d7e23c)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12a64d276)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762744d88b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x134838)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xdedb624c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x142e7e284)) (leaf 0x1f63ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1aa2744a893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x109151) (leaf 0x103e003fe)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd1d9c244)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x137e6827e)) (leaf 0x1d239c63867)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb1d5c2b6)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11ae2e26e)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1298a2)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14d693524)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 34 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 0 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x2022043f861) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xee5d53a8)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb7d68236)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1398c2)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xde19c17827)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x108e0a264)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x124818)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13b66f4dc)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x2102202402803004)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12f82e)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xc7d8830e)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13065927a)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2744d88d) (leaf 0x2bd))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe2dbe24e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x144858)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023f460881)) (.fork (leaf 0x11e23445883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x12d82a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xc0d7a2f2)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x128649276)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xee1cc33863)) (.fork (leaf 0x1b627c4e89b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x10de14266)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xdd5b324a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x141e7c284)) (leaf 0x1f63bc758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x13a2340e80d)) (.fork (leaf 0x1a22c448889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x102dfe3fa)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x122814)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x107169) (leaf 0x136e6627e)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1de3ac738e3)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xce19431843) (leaf 0x118e2a26c)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe75c738c)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x14c691520)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x18624c41803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf25dd256)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbcd722e2)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x124e42274)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x20230440841)) (.fork (leaf 0x1722644a889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10ae0e41a)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x12589a)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13e675282)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14620c11803)) (.fork (leaf 0x12223c46889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xffdf83ee)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xcbd9031e)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x133e6027c)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3946a8c5)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x115623444)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x128820)) (leaf 0x1161bd)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x14968b514)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 18 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 43 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x4f01e)) (.fork (leaf 0x15a2744688b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xfadee25c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc4581300)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x12c651278)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17627c4d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x110619430)) (leaf 0x1ea3746a8c5))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdfdb836e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x144e82286)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x105e04262)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x123816)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x140850)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x11a804)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x138840)) (leaf 0x1f637c6d89b))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xeadce252)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x14f69728c)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 5 6 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15069928c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12a8a4)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb5563234)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11e635270)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1422741081d)) (.fork (leaf 0x16e27c4c897) (leaf 0x150870))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x106e06262)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd4da2246)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13a66d280)) (leaf 0x1ce31c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x5b036)) (.fork (leaf 0x15a2744888d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xfbdf025c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11f88e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12de54278)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3545a895)) (.fork (leaf 0x1b627c4d81b) (leaf 0x2b3))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11161b268)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe0dba24c)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x145683504)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x10ea1b)) (.fork (leaf 0x15224444809) (leaf 0x149862))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf3de0258)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x11d80a)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x125e44274)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22844c889) (leaf 0x154878))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10c611266)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdbdb035e)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13f6774ec)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1322240c809)) (.fork (leaf 0x14224446889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1308b0)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xcd593242)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1346614c0)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63ac6d8cb)) (leaf 0x14227c4b81f)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x116e2626c)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xe65c5250)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x14585a)) (leaf 0x1f63dc79873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x20220438861) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12b8a6)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb956b236)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xea19422825) (leaf 0x12263d272)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x13225c4a889) (leaf 0x152874))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x109e0c264)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd85a9248)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x141852)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2444788b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xfedf625e)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x120890)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13e84c)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee39c5b8a7)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11462126a)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x148689288)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x5)) (.fork (leaf 0x15623c45883) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xf7de825a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x11e88c)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x129e4c276)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023f44087d)) (.fork (leaf 0x1b62744d893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10e615428)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12689c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x14267d4f8)) (leaf 0x1f63ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2744a893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x107151) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd159b244)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1376674cc)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xb155b2b4)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11a62d26e)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x129822)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x14d69328a)) (leaf 0x1f23d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 20 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 34 6 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 0 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x112a23)) (.fork (leaf 0x2022043f879) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xee5d5254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11b806)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x139842)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1328b4)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xd65a5348)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13b66f280)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x79072)) (.fork (leaf 0x19a2744680d) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xfcdf23e2)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc758730c)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12fe5827a)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x2bb))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1358ba)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x146685508)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023f478881)) (.fork (leaf 0x1922a444809) (leaf 0x159eac556))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf5de4258)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc05792f0)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x13b8c6)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xea1cc32863)) (.fork (leaf 0x13e2744d88b) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10d613424)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdcdb2362)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x10c16f) (leaf 0x14167b4f4)) (leaf 0x1f63bc758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xba1340e80d)) (.fork (leaf 0x1a228448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x102dfe260)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xcf597242)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x104169) (leaf 0x13666527e)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1da3ac728e3)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11862926c)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xe75c7250)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x14c69128a)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f63cc758db)) (.fork (leaf 0x14624c41803) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf1ddc256)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbc5712e0)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13a8c4)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422644a889) (leaf 0x153876))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10ae0e264)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x12581a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13de744e6)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x12620c09803)) (.fork (leaf 0x19e27c4780f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xcb58f240)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13365f4bc)) (leaf 0x1ca31452865)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba354668c5)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11562326a)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xe45c1380)) (leaf 0x10e1bd)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x14968b288)) (leaf 0x2023c4778e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 14 7 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 43 6 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x4e01c)) (.fork (leaf 0x19a2444688b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x12e8ac)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc3d802fe)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12be50278)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3345688d)) (.fork (leaf 0x1b62744d81b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x110619268)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdfdb824c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x144681286)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1aa2744c895) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x105603262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xd2d9e33a)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1386694d0)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb355f2bc)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11c63126e)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xea5cd252)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x14ee9628c)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14785e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xed5d3254)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb6565234)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11f637270)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xda19416825)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10760740c)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd5da4246)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x13ae6e280)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x6a054)) (.fork (leaf 0x19a2b44888d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfc5f13e0)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xc6d8623e)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13d8ca)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1422744d88d) (leaf 0x2b7))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x111e1c268)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12781e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x145e84506)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 6 4 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x15226444809) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf4de2258)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xbf57723a)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x126e46274)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xee1cc2b853)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10ce12422)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdc5b1360)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x140e7a284)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19222424809)) (.fork (leaf 0x1a224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xce595242)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x134e624c2)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba36c6a8d3)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0x10218428821) (leaf 0x11762744c)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xe6dc6250)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14be9028a)) (leaf 0x1f63cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 4 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 15 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe3ec758db)) (.fork (leaf 0x14622c41803) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf0dda256)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xba56d236)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12363f272)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722644b889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10a60d264)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xd95ab248)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13d673282)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19e27c4888f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xff5f725e)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xca58d240)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x132e5e27c)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63ac5d8ab)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x114e2226a)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xe3dc037e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x148e8a288)) (leaf 0x1de3ac738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x7)) (.fork (leaf 0x13a2444688b) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xf8dea25a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xc357f23c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13c848)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62744d88b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1348b8)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdf5b724c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x142e7e4fa)) (leaf 0x1f63ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x131832)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xd1d9c336)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x137e684ce)) (leaf 0x1d239c53867)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb255d2b8)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11b62f26e)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xe95cb252)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x14685c)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 0 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2022043f841) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xeedd63aa)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb8569236)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x12163b272)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x620bc1682b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x10960b264)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x124898)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13be70280)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x610a212422843084)) (.fork (leaf 0x11218d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12f8ae)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xc8589310)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x130e5a27a)) (leaf 0x3c43c8730e41c630851062)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da394568a5)) (.fork (leaf 0x1422744681d) (leaf 0x2bf))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x113e2026a)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xe2dbe37a)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1448d8)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 36 6 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023e478881)) (.fork (leaf 0x13623445883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x12d8aa)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xc157b2f4)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x128e4a276)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023c440871)) (.fork (leaf 0x13e2744d81b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10de14426)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdd5b3364)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x141e7c4f6)) (leaf 0x1f63bc7586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xda1341680d)) (.fork (leaf 0x340580a012223846010) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1035ff260)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x122894)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x136e664ca)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f63cc758e3)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13783e)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xe7dc8250)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x14ce9228a)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x18628c41803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12c828)) (leaf 0x1111c7))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xbd5732e4)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x125643274)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xde19c27847)) (.fork (leaf 0x1b22644a889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x133836)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xdb5af24a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x13ee76282)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x18620c21803)) (.fork (leaf 0x14224447889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x121812)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x133e604be)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de39c678c7)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x10915f) (leaf 0x13683c)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1288a0)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x149e8c288)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 19 0 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x5702e)) (.fork (leaf 0x19a2744688b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xfb5ef25c)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc4d82302)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x12ce52278)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1b627c4d893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110e1a268)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe05b924c)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x144e82502)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x105e04406)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x123896)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1408d0)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xb4561234)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1388c0)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xeb5cf252)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x14f69752c)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(prev h 45 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ed2217cc15047e305a214cc9f085110b617d83c0885716c44214249849232a2214c249194d109e3c4878710ad1096320865c884716d42d84421895211c220fc535044d107647787b8883731641ac8c5a8833211432e88e10cb5092665182491949105e41e84f1119213ca209c413107510560bf819e82c3058441f441389a623242684411839e089a207c67111c219ba1d6c3ad108d10361a488a106950fd612483f4881708541078220881312044234393843e0e4a202c0fd06850fde116852f0aae14a20d4c1a91132068a1f9c15b107d0fc62e685d310ad0fbe33988df0ced0f7e341867d044d0f7626b883a87a30f9c1e0439d8db60e721dac283050a08821d6c1f50d8e0e7636f8226872f136c41d4393843208821c6c47d108d0e2642183e900ce06321c2c7fd0fde0f221c1c3e907810dfe2ff878b0ec10dde1e0826184fe09f411041f5908e1b0c0fa86c684b7096c130822486df330466842b5856a2c5a1b3c2b516290d9615a8b1286b70ad45884341856a2c3a12bc25714550cce12b8a288663095c513432f84ae2892196c25714450a2e1458a1c86570a2c50d432985162862191c28b142d0c861458a14851f0a3c4ff431f851e27f218ec28f13f50c6e14789f886330a3c4fb4309801627ba183c2a1132d0bb6150899485cf0a844c942e585422642171c28912e90a46148896485b70a444b142938526255a15dc29312a909ae4a382bb04d624e216bc2bb12690b4641c8618859f20d422640e9906603a2025c837009509ee13d8220859314342878856858b08ac23b86a508e10ad6585800116190a660ab883e80db12440368842851f27cc11689f48517284450980ff81fe20fa143ca011112280a132ca2d145e049c41f4257943e08ec510425393be27744d88883136502b64e380ad1391002e00589d9138e272412a800b053a0a844ec8253130e265c4d4800b05420a244ec825313b626fc4e089b1136626944ca82c5130909564cd88811339094e4e489c712fa21dc4bf400b8592095c1508999053a262c14c897b052225ac147825504ca0a1c14582530016333c66688fa8017002c484425384a6245a145c28b12410a1e143892e84cb099449f425584aa253a147c28f12b9095e150829d05120a4414989ad135e266c4ce8997130e26244be897f12ee25944ab82b504d6095c49b89391266249c0858924856b251c4a08943015e0ad2164c2a1053a0a244e189c5136226cc16189a9132e2624162c97512da21cc4b742c3936626c44cd887d13390aee15d89230452249215dc257124d0ad6274883c85432634118898e853b0a2414c897885130a74150828904d6095c4a4894b128624dc49c8933124e042449242a18526256214ec29112cd0a6614c8293051e256a14cc29112d10a4e4a8800312a50a464af822b12c10a3e12a828912990956132825512790996143826512590a1e1458287123d0a2e145828f199a332c47c428f8016241a145c25312290a2612a826b12750956132825512550996143826512390a1e14382891996332447b428980162412143c253122509ae12a825712510956132825512350996132826b1992331c47a426b8016240a132c2531221095e12a891904ae09946628cc311e1099600588fe84af094c486425584aa095c6638cc511e5095e005890084ab243c129c8371215002e41988fc8013002445a800a84a30024459800a84930024458800a84830024457800a847f0024454800a800f002444e800a800b001443380068477001443280068463001443180068007001443080068003000442f8002845b000442e80028457000442d80028453000442c8002844f20e441a8852844b20dc4198850844720d441c884e844320cc41b884c841b002c416800884171f6c00542098e6a002a103c631000d08163178006840718b400341f58c56001a0f8c629000d07be313800683db188c00341e98c42001a0f1c5e7001507862a9800683bf154400341dd8a9e001a0edc52700050766291800283af148400141cf8946001a0dfc49f000d06ce24d8006833b1264003419b892a001a0c5c493000d0616236800682e311ac003416388ce001a0a3c463000d04de2308006826b117c003413388ba001a098c433000504be2188002821710bc0014109885a000a083c00708560012082c00708520012081c007084e0012080c007084a0012078c00708460012073c00708420012070c003083e000206dc003083a000206cc0030836000206ac00308320002069c003082e0002067c003082a0002066c0090822002a065c405001103261f98008818b0fbc00440c185ce002205ec2e3001102ee10680048173082c00240b78412001205ac205000902ce0ef8000813f0764004409d83ae002203dc10b000901e6084800480ef041c0024075820a0012039c103000901c6080800480df036c000406381b20002030c07b0009017e03c800480bb01dc002405b80ea001202cc0730009015e038800480ab01bc002405380b60012028c0590009013e02b80048077014c002402980a20012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xb5e16b832f06460c6c50342d784ca28ca15dc2e50a4a14cc16d82bb05ae1542262c53b108112665fc8bf70e2a211a16cc72f05b220f224bc5b30b6e16e42da85190c1a089c22b86730a1a146a1bbc84b07ca0dda090c84b07d20dda06ec22d024203dc06e427b979a2f3c13d84c488b7000432386130be110861f2845a85df08b417780e301b90a5e3c387890932125a140c22d023e03e406e422b845610820e8c1c503a1017e42582810705015602f8055052d015e02b8061052d135614d8875052d0e5e41d84d511820e5a2d0c1a1112606921e5c8410b46230c2d0410d84760d5c07a816501ca04321e2c84b079622641e2444d889a20f21e4c3c910950f061e0884a8b5f0f2c42545ad8b5e210a2d5c5ab1085167e2cf88408b3b167442045a98b5a210a2d3c5a91085001e00385e88b3700042f84599800a18ca201c2510805134e269883a89a3134441d44a78462129a2c1c6c5108d079600081e48af71b1c42345798cca21122bbc22d01b9155611d85548143028441d40a9815220ea051c0a310750296052883a848b091442245758452009a0aec15d107d090e121884482b3056441f4529845a14a20c7c18f1085093612688448497092c4224247848e21122b5c65d108913e6330884489ef1fa442544f58b3621021e1c3c3109513ce27b883c88e308ac23844f189e220f2203c4f910790c76279883c852713d441e40098012101a12ac31d04aa279c4f489df13ba094c2b5825513ce094c4ee89df13d2141441e89c9139a26dc149899b012a26722b5c83b017e20f44e389cd136e0a4c173c99b0986267212ac56b05ce27244e3825505ce271c2bb856b0aea0a4c4dc899f05ca149429982db0576154416b893110da24ca2bbc2e7138e15ac41d89b3136e15d41494255936226dc12a82928aeb266c03f899c8ae70fac07e828e811b0244046822085eb0bd411045718dd21bc442b45518aa22512173c2e713a114fe29f8c988adf14fc64b456b85ce274a299c53312e1149629289808acf210c03481cd0319159642386010e3a1b0a2b1c65f1089158642085b70b3d098e5be826316fd157e55a85bb156d15765e686e1179d156e00282248aa72bc40e28aee8a432b0c5628ab5156e2aa444d8aa089bb2df43428b7e898b1bac42b44818b4e210a22dc1ff069910d607e834a8093012422d883c87a30f7c290822682bf057c41f439b8dba1b6442b430987a2212a053c47f090220ec054886b014d0bb61cd811506f5072e2ab8559044507160e281cb1086179441e42e3835e0682161c1af03420a860c4818704410a762ad855d04450a3e1d084d8851708a421a4289908a18e43e18664850f21042d188d10b3d095e42087ed015b14c42cd40ab9086150c2da85aa81371a94350822280170a1c2a9825705160a44507828f05da0b8c0058289053a0a844f789dd13e2266c16180ab133a266c4ef89dd12da25bc04d84c5107502ae4ba8989015a26744cd89df13ba25f44bf80ab09ba20f2056c997130a26544d589bf015a2752171c2e3134a0c2412989ba85db0c2412982ed137e275c00589f08aa7099451c4287949629242a982871475154e1488a0b06560ccc18fc265146d0a4618f855305ce275c14882ed1381154e4f682e713a2271c4e489eb13be22144ee42e7852226f44dd82c3052709ac4d0429184d60b8c4d3426b85ce154c2af829105261544135455f8a6625ca2a9c525130515462a8883d1282116c4a14551928201244a1454f95fa001c57f454d966e001459c454b968a19545a345498a9220f460482d9180d1526603872f1811151e2a38c750fa231ca2a3c84518e60e4463a453f992a132c649453d9962094465943079972002465d42ed85c626ac1838525053a261a171c2ed0a7a14cc171453d8a4a2612299c96d108210244b7452796560804594418d831a210a292c97d00d625fa291c9dd13be147428b822682b72ddc5c58b8d16fa2dfc5b888a516d1055e42286430e2e10fc32e4071907e055c038815a83df089c118822483d307bc0f4875c8a4317ec332451f8b6e16d41ef451b8d22215a28cc66f0cf2115c28682270d12215a28ac6790ce607bc22b82268a1b1a1c28645138faa1efc3dc450f8b422102286c68d044d13ee3e287b889df081c0f88760895312a4255822289db18e4273c7c30f7109b613686851089139662c835d18b5138e3b188dd0ec9067641e819d039e13ca270c6c1108d137e2cc884089b709bc133822484f72f345e786f3108d09de13b827a8323064442143c7878e212a26cc1ff0685047608e83810279135e3a087430445133600287a106d1132e3fd8840899320f427a819b098f13fc11344a589b220ea251c6490c9e088a024c049107d0d561aa83570449128604080830441127e3f5849a893b211c36388dd0d91066e41e84f5033613c224dc6c3108d126628c851b10ad125e3c687890f0e1e2c11385130a2a215a24acc590f1e316a249c6ef0dea089a248c8cb0e11121e0e38485822206a2237c1f706aa0d1e1a6888d068d11b638f872910ad11ae31e822288d3222c0ae44678e921d1c1114465850209e4256806c88c7299c53e4461890616b222fc6cb108d117641f8161111a0fca226c18b036613da120cc8304823212224c897034110ce0e0841480db18dc384406b80d601b441e44319742)) (q (ReplayFast.packedGroup 6 0x1604531477d82221d8a3bdcc590f46316a3bcca6102da298a3b5cbcd054e2f3a3b1c2250cbe00c435d475b987a31323a8ca8b15251d3e0e381a28a57072c2954493979a124c5e741bf88be06fc24d474d83fa0d0a2fbc5f70b350e8e1d1883e8e9706bc08881a28e8b312420d862b18a23184375473b9632181458d46e586a61b9239bc6010ed114ae295852889ef23bc27b473585b20b341f7845710791c46311861f0c4a2fbc31383670e211ca62d98728833b06742bd47338a6e1e343ae46bd908616d435e4289908a180414440d7881211fc05140d193be277406880d704491cc60fe83468e5f135c27647298b72215a38fcbc517b51c76092819e882b070c20a47118c5630bc375870d98821bf66288c608de7185c3eb86788de331ec1d18c7c8dd717242a482490ade0c7c21483068dcb0d4442a46e3835e121a370c5b7044d1b7e2db84a68ac7072442a44f98ac6236c27c46dd8ebe077c3b341a5833e22440d2443b88760a2a36cc8450f861b4e30086d18ad6058c2bc46cf888a13fc25246cb8f861ce436146c9908e18043fc849a8d8f20ec23f85d109a506b60d681bd03510fae42183eb01fa159a362c7fd108d11e641d84fd08f20f72361c6710d5116a62d488428acb211c3fc85648d8314dc3d1875c8d7b150c2d646bb827a221c0a146b98bfe1d7235bc43f0515181e41d82970ce2110c1cb45f58bea181c2cd444188820a2a180c74d0602212a359c84708ee1fe42edc8470c02176a211c8430a86108a358c22707be183433c46a98ece1d942fe869f8a6e089a101c76504061d7a349c51f07be1a1629b859c8cf71cec39e822287a30f4442245a9890616dc22dc42b11a616a217ac5f708b505f639d82f481bb05f406e46718f161e3411341919086063c43c819088d320fc23483f285eb17e422d42f385e60bd2042c02b010a044c2ba466b83fa0792334c0e50281018e0378063078119960f5822101c60be40c1866381ee15da330c2ff05fa088209cc139111e04ea32fc16502d2089232ec093059a0ac232dc03302d204fa32cc02d025215d225ec4bd08e1193e3a2863d8c22166a319c715108d187e5ee8bc1174a2eb22edc8470e1e126a1b2cc2917fa0d922e2cbd317cd14962928bc28b832ea45e145bf97522ef22decb83173116c61948b6c8b472d645b6454b96b22dca172c2e50a95153e2a7854a8aa72aec567455195762b522a6ca8f1549151e5478aaa85bb0b7453e40438086296229fca3f14b114f60218a528a7728fc52945338a4e17145ea45278a4a17045df45258a4a16fc5d5452588a216f45cd44518682154c5c24341865215345b7432988a20b941948341164111462938b5a85cb100417285b115cd10061d485a315a10ea6196855115790cb61908547154d0c86190853d15210c8616e853b14fd0b76132832d14d10996021832114a9010e18c82651481009e007800d0452010c205802684cf0b6416e41ef84de1a2c34a826703dd0db6398845085c3202c30f41d59046176a0e9c1d503a501360ea804c85bf0b8416f427585c209d21b5c3a906d909ce1d4827281db0ea4076432b88020daa135c26b06550b5e13589cd05ae14cc4f2431984d60c6429289ce8483090429f45c98b9214fa318cc5718cd18be62a8c668c5b315c632462b98aa3192314cc31188d189e6188c448c4b2fcc28c462397962f82310cbc917c118765e58bde8c332f245ef461597422eda307cba3176918265bc8b8e8c072dec5c745f396f62e422f8c35b16c90ad656d82b48bdf2b7415a45ed95662b1a2f5cab1158d17a65598ac88bcf2a1454d45e5950e2a72005c00b14e90cce0058a728657273418c426b865609ac4d1432b933e26e2183ccab060d0c7e6558cae84ab095452e42db84aa296a005c2550016297a148c2db148509562f2831f06660cac12a82911419179616d8a468ba70b6c5224307995a0c1a124cca1049114fe647853e8adf32342b7424198e209022e4cc6f0481146e636851a8a9331ac28d4519980a14621b3cc0306cd10be600842f0a92303a217c42f183917165dd85c1974e16fe5cb85bd9702154e5b5854d8a4e2d5a1adcb2706b50cc65928330865f2c8c197454b963e0ca2293c3410a96153458e8527165915362a68b3a8a97152c5a442b595da0ad2191caeb06450c6e574831a8a9f2b9417243418b620d042a78ae30aa62bca2a7c54f160116c656685a3957215465518547951a14f653d853b94ca0cb6528832184ca28f218cc9e305ad09962998265065a0c8450289e1063109961328a308a67272c292c99f13690aee49982ba86df24c415d430786de0c1c29e8cb6860f0c1c65f436f86de149429e8cb48a4b0c1c65e4241848232042a38c7884830904644451b8a3631fc2a38c768a37090464345198a3215246094519885e30821b3c3670a9230421b3c42f183d0d961b2854918190d962178c1a86b70d6c1b2852716690d962a68b4286b7152c5a8433186620d6c2938b3286b715345a043318a962d3a197c32f0662149c59843318a9a2cfa197c54b16990ca6194832f0a4e2cba197c54d16790ca62a58b4a856b0ad4194855315f50ca62a78b0886470d9c191855315f10c8e2a78b0686370d9418d855315ed0c6e2a78b0485cb0d6c172855315e90b962a78b0285b70b6c198825514120ca216dc2651469) (ReplayFast.packedGroup 6 0x18d606d888289231c6c24843338666210a2fbc6350bed1efe3ed88408e6b172c3df46ad8b96175c08d81a28c9f0b2c39a45918d5a193a25ec59108ee12f217ac6a105e9196610f8658886b0f9c21a43d38d8a0f4a1fbc0e107ed1aae34584db0d2a1c42272cc5918b6139443046a981061aa227cc4f9108905f6350817c89970ffc26587df078d14fe2e9853e8bc307142f081a88ca3162435544818902210a25dc6530ca2088a248c47f0c021fe436640898e1212440d184bb011220ea34ecbef06cd162e022857488070e3c20141fb8cc207ea27bc84b0d3a1fbc2c584f6914b026411048a18ce214dc3b0489f8a6214a2115c475045522761fb8222912f0bdc17c822090e3210443884f4912b10dc14546ab88ee1aaa1fbc0d901a6161c1fb48938116023c11046258c4a189a136cb5516b909a6134826d10a9224613282dd08c61de4526488b97ae222640a8beb085d221e3cd8c5a910b20ec1ee88b70949030e010801f13be277406880c31076141441e426d96fa09b45bf488389ae17e42cd426996fe2df4134888189ba211243ecb7d114a2dfa2e2c5c506c921e6353884688d7190c23543c390960f0c45383c890ef20f439584f08eff050c43781408d8b1b14420407f80fe12ec4ce82531392271c282807d13620c6203fc83b136601fc4ce877e90eb046408d822090e714e43e2875e90e3236426f40b7816e0892436c843153e157c5548abe90d720ec4d9877e90d31524386c80f0e19219e395883c8fc31f8442346ab8d561234238412b8256003410f802d10c514865628521153e2aa2432c1a710f6067a431c221094215d2430c35f10a9217e55a85c3156d05ee0d7813c82f305e40bd885490bb0af442a485b901e310242cc47b044d214e1cc834290a313143ae484f870220da426c7f100060892424c761119e1d9a41cc0030546089241bc035027520d607c834290671bbc1134797838a16b22ccc7970b3120c60e68298827f131409f407f80fe130c41e482f96d22e1c5c484dd16aa168a416c845006a0e1c122458d8af21b442c6482b908a18043e185790db216361028226830316340c0884280bb028c02e80a48707212c0bf8382898f13f42634075827601d409e4829907a0a4c4628406904f02ec11247fd907612bc1ee47dd805e046c09d477f84a60c6405f89c68883116422047118476089a36fc6df044d1bae42387dd0b050dbe1b78c530c621ff4375449986de12643bf8b8d173e2e1c388474586de1d12412c36f0dd5189624c862486cb1dfc24c8364885f126421745d38de2174a2a7c73b0a9d0ca6378873b05760ca45b9432f8e760cba1d4c6f105760ea456a43318e760cc22f8c73b0be10a46378829080870aec378804284ab1bc412a43418de21cec15d834085cb0aec39d86f105c916c615d86f10e7616c2196c6f105760cb2293c2bb0e761bc4293445185761bc439d8451173114f615d86f10a79100637882bb0801208e15d86f107522b3a16ec6f105760b72132c6f10576099218cc6f105760c62129c6f10576094a190c6f105760c8455545e78016179a2f2c00b0bc91496378873b057614922e4c36f0b9109061b782408a370dbc28d454986de1522314c77f0c51189e3bf862686cf12641b3451989322fd428c48158efe30b2407c77f185d1816302884681f703ec2bb480d83fa0a52405c11f02460882404c0fd031d20162908a891525171e3dd87c110ad170e2e385c3044d17de30985f690072df40f78b7e8fc31c4c3f044098812210210bc217043a0882282c9df0a0a2772400c1250fff07040d347fd98c2318c24a8c4918991fee62c87f118b518ce15d86f1149e0b7212fc63305721c2212ec25d04be215221cc45308720a2a2d5c83f038203f40af44818b4e2364240458d8b1a2102199c5b7090616aa16dc5f90ebd002e378833300161de4526400b85b6002a3bfcc2306023092378ca01098a280a1b7c6f1107d0aee3fd82bb0efe20ec225836e8ff721141b7803905751cee39d8846891312fc24484708fef01f40e3874a8fd3048c0d787e90e951aa608d86a88fe71bd427047f18f461e84113466982ca19a2371c2c10561015e03e86e280ab015402b80a8817f277c05f89dc8fdb07fc165829a8fd712fc26082228fd31aa4015814d0d750fde11184670a8a0fda354c02b0ae9042e085810909e117f6279813509e1081e42282270d5217f4103857889ef212c40284f68d9f1b3c41d47e5908e18143f0c47f09351f76460845e8fb71f2445f8684899320f4113845709911f5641e84fd090613ca3e9c39906f5054e0aa815306951f36244822a8d0b21042da86848f9321042da85370a1d13be22b8459044e088c29884ee8f8f20fc022883f074203f409182988f7f175c08881a283bb13d40ee859e83f707ec0f247bd907a115c3da47b7805e15d2268c17102c613423dac83d091e105a0cec5090a0e215a0c5c18b03391eb622b883f0f4b071c41e479586860d2c0fb807b04491c465ce8bb3178a1c423c9c84507be089c2fe85788e3b070438e41b3883631820c5c1b303160c723c8cc4d18b905ce530817314c51e1607a83570819147e0a786ba88c321042db847d05ad0f2e42085cd0b660f2a16bc8410b3a23342cf426b90860f7c28f846084a709ac12982d6861f0c3c1a5477f86de00dc15d458194c2))) (q (q (ReplayFast.packedGroup 6 0x21c158490f844612f624584bc921b18043e187f90ebd16c62d883410b7a098c5a9490b810e130c480465d8b4616f2293c27905721972221c5870b12088a0cacab5032a2ada15dc2bb0a4e2ee42ae85c4872f110c27f83968b27180427044718b2611c2484c8410ff2241e29c8870920b2104111883f0b0e14c427a8486920717e43b349018c9623fe395870891e7051c1ee48e9908211fc12b40ad8ff202b236fc39d0dbd238642583e50cd6237615083c0891b1b643654471891a11c231ec5f90e8218f244ac5f90c791b2623f86c890731dac11287d5979a0a8c5e744c98faa1322080c10109911fce5e68bcf0ed620e424946958bfe23721d6c6eb0759193e23d87f28b2317e42c844558d2a193a14ec455053a225411148bf910a1294225813a917b23cc11341bb835606ec0d348af8b6216f2232c72b08c9050626281408e1b0f7c38642f58e8e0bd233ac675117a19e2454c7f90f7d224622c86b68f9b16243e6486b8bf21f823a2c68b044d1cee0d581bd03451a2634c87250e1115be2db85b50e521a2411344298ade10a2378c8e30c1f1c4c34c84ad0e4e1c2204ac09510d514ce45488e90c1d0dbe474881506de1d1445f442f91c2025444843659152238404a842e857722a404a88e1115e0d9439d82bb0de214cc5f348fd91d20dba24cc8a911d21262319c8e1012a18ca412c8e9104916f645485bc8653238404a88af06510ea604a88e1075118564548614886322a42184043812a010a172c8e1012a0b922d8c09511c216c2196c09511c20cb2293c8a911c20254457852688a3025445488e108a114f604a853c88030254470840090470254470882285bb025447082dc84cb02541324253812a094a231c8e108c50c8647080950641179e47085e6801723840058a851539149645488e1012a22bc292424991d20922214c8e9085123ee4548b9c91f3238454148f791c22a0247ac8a9173d1b2638d86c891e7183435888bd0ce923ae396885188b219ba1e6c84b079a0f642d746e18b6a1b82013c02f004d01060178040868323844548095068216f4476845083b70d8411887f083b307640ed875e814300d40504761898a1d84475885091e32b04545854c906f15d409e44538f8621142ba87c5106d10ee229843a91df15342a8c55106350b4e01a82d29147228c12142d381c601861c5813a80a3018402880b680130b4c004419186160d3a03dc84301fa064203bc07b00ee050a079c601119d037e07980df0aed23b643e8b6891d3326c1f68c9c8bcb238454185e48a432abc29041958b7606544214117822e20fa331c0e30cc5239642386990e2615ea470ca77030229e2402c84315422ab440248df87d222ae42588ab0781013e02782248c9b216c62846478c8e193411148dd8f161d9a46dc5530a9d23660e188930349064e55a8193156d0c660e1809303490b9e04a831910d502564cd899d05ce025441e48c1952a2aa446048b780d222da46ac7df16e91916423871b08fe138231fc63f0c8a088a468c7c30ecd22ae45583c68b07211c27088e70b050c6618c82530a0a2722467c8470e1e117a466c8e30f7120d633081ff10690a063308280856f12941ee8885007206e409d42b385660ada388c2a30dde1c42465c4c510e1136e5be84db16fd23265c5815b16fa2dfc4618b5d0d16217c463c31b157e2b4a43dcb7d101f1aac5bf480180f208923e8c54b101d07762b081dc885f22bc21786f10e760aec2998bec863722bc18d454f915e153a191c8af064517be45785ee856b22bc15a4341915e0d022d8c8af0b61114645784508e231c4411245758fa20e4442241f383e60792179c2f306fa0dea048c1c1033d010604880410ae901ce0ff842100e60d0a38ec3fb0e391eb6353884683c3080c0f0822680b70a6c02d82948e1b0fbc3d686b08c1f2d745bb815b0be62e7c3078bb10c322f143128bdb0c561a7438688248f2f15745dc4751958614842af875089f3068c2248796888f21141ef83d1088e13e21b0c36106c608922e1c5c310811c76400887b0e39230e5be869516fd23065608a890a9922fe6198c3c909b0d8c42646438fd6088c3218708917720f40dc85ec91731c3c45a43ad875a211a426c36110992166039834c875b21641d644f5837213d2375c8470db61baa45bc1c3031922d6392806c90bb0afc42e48b38a5203fc2a2883f07420d0a458c81b109522be57081b915bd095612a8a4f14ad22a65ca8b930d4e211a162c4b3058922963ae88e90ebd1ae63fc85b70b6a19c435c82269143142c28882268c23184444dc459044510161f3840488eb05ac0b3885488e311d423847f590ae16e43fa859e91070a8444b857690ff28ec29f8a6b14da1de4526853a889311240d141dd83ba089a430cbd717b215745dc85be8dd717fc37542b7856e215227ec83b08f613f425247b5907a1cb43da480f970e098c41745ed834221fc0d345e98bda17a455a8ab7155a2a8444d8a9e8d2720f44e382e704a518a60b88137080d189e34988408a331464314432f8a32189a18dc31b065d095612a8a708c53203c3144815901e310a1adc42f17a62fb2198c3310e760d6c5b347ef86622d8a3efc33116c110be217881486cf2fc41b345d7812e2292257c095095e20f2261c095098620f20dcc8410bae06e441d47db81e222820fdc01503f5) (ReplayFast.packedGroup 6 0x3420c5c18b0dee066a240c06b058a2da4217891d107a015c41f442f94760a4412a85e511f22a2454b85e915960ad442088430abe2a7c5568ac315ae0c8c1988b550fbe2dd42f9884517c62ee441d89b1123a0b9c4e4887f11ee2a4c4368aa915a6232418d88f516ba18545b8842f11f62ecc5e286230c3e1a7428c883f149e24ac3bc854d0aa6153c2d1833f10c2222463483ff06de206c645433f88a216f44ef89dd01862df45bf85170d550b161d0883e80d701ac162833707fa09e440d8382858b01ac0bf833f066e0f9442082c5038622dc1ff8385034a023c03e883b08fe206c1bb811909de15da162c06b02fe0b141ff848104fe09f443a895689030cdc03583ff10360e0a162c83d123a20ea151c5fb0dde233a035c2a300d60ff44208639107e04442408087035e1d2c0a7870f0589120642086c910750b163e186010e72259a151c06b108a0a8c04383fd066e20fc088874b02aa206c05742a3908a01ac1fe8279067a0cdc1f282a300ca250440d83c1030e085c4708041107d0a8e421883b108a01ac19b83a305460e8441f42a390821fe423f883d07fa09e41f28713095a206c395864b0782256c41f8817102206040c384970f7e24dc2cf87f5099102be1fe827907ca0f040c38189126e085c3db88e080d7120441e806b00ae20fa035c48107fe20f441d8713108211fc3258843067a0cfc1f283a30e721fe40be86430e120b6441f80af022220ec389884108fe1624162806b052a09f40fa895d0372252a057c0af0372134c4388531044604bc3dc87550fc102be0e3811107ca24cc24385ed12ba023c0c3827d016e135402d80af02c21274151865e8ceb2ee43f9880317b62e1c34e88fb10b62eb448c88fc8c87210423f87f902fa253a277c5ed098a2542013c08f004d12064218a8910822ee41d1847712e606bc1ff88171022238c40d8481074220fa240c91d0e5626cc04a8497107e0444240870f0bee242c48086430bc2161c2a2842b0b5a13a43c0866e89030e8c421872b107e1fdc4e381110ef228ec14882550bca23e454b85e915960ad454f8aad0abe2b0c56b8323066221fc47b8a9310da2b4c18d87ef16d22dd42f98aa9035e2f8c19b83e5108a2d5401a8b5d119223d430a897504fa257c0e2814f027a1aec0a18575098a1ce43fc817d09c61dd43bb87730f1a19d43378481090613ba4bacb55108a2da46458a9f159628ec63483c5149e24ac2a685530a9e1f442d188fb17662f14311861f0d3a142c28c88611112205447e8c3d18660c5c4a2450b96aa21142de845116fa2dfc4ef89dd0186142c3554973923a20ea246c7f90919149e10b852692e316a435e822692df1f0c30085310ed125b646280aa8feb071439a451f8fea21020cbc111032e147a46cc6e10b59038e0bf88d901ee038a4b5c55f154125a63e187391199254e4a9854e92cf235c4b2c9610ff1258e00288a092c31aec0a184c50ebd257e43281a901060a82071c08b011e224c071888292bb121c2f681871125256e3068675040a07c4366495990ea0682331c10f0cc51a7e34f84e28757212c0bf83fd1155013602683aa92af06bc0d381c1107d06d60b381b492ab205462849118596084448847238e521c8c24b468f96fa1a3c5bf4953924e154a4a8c1b910e1253e26184b3096e2412407c111006a06bc40788648e8f161c3a3442f94761f444a7854f020604142a98523085e15324a7c84514761f445c3854f16fa2dfc2a986ab0a9a030c217474596fa2dfc4618744923b1c4c48e47d196aa1f44422494d88ae20a24a5c8410b1212cc0ee88f391e6134a4a4c83f149e1de419649478d260b9c02b89b0925728ec41f8a4f0ef224aa4a2c1af00c121f625082e2905f23ec43e882e9287021c1714065859a0192152cbcd179e0a7e14f82a510a923c65b484dd11e1018601a806083a307441d347dd87161f72406c2cd1019250608d811904ee24d443a493f97b62eb434e8bc10a32222c1b7493d95ae0c8a49dc09904ee24da1b0cc5906c2316a406c3e5066a24cc33040b787ca0884130880c80a7016c02980b6927329ac47b4937812e175c49ac2170cd507ee20581fa926709fc032447788ee12220fdc26103f60882498cb8711f524be01a817a847708ec450492d859219c2495c53b08c5235e01b80350ad5203e0a7813c891316242444179979a2f3c41c82a5053e05e2032c0650529159e46b87b88a8703dc2b345338a861e3429b85b50aa912665ba85f308622d545dc8b5d0a662dc45e68bcf09321bd45be8b750be610c45aa884517722d742998b710ed6203c24c492988c62a52493c4630a991c465e68bcf0ed61c4243dc5530a9e168c43d85bc924b2d7c5b847118dea1c42491c54d11b524865c388fb1759247e30088d0923b12b4480491b97722ab43a88ad706461f7c5548abf0c062dd45698b8b063623d45ae861511e32dc424c41d3952a23c20e8c1d103a60eaa478ca9f10da2aa44784919987a2f04445491795a60c6a413c29b00b6209a125c24b108921be0fc81e481930f64064829a849b0aa4122424b849a21bc12544018802153a37ec62b10b61bf44124915860213b2489c399107d227e62c81db18b521865d78bc1174a21820dac1b502791d1e2a2889e8bef1d1c2fb41418b3e16740dc81408cc7060c33146cb8ff21b2a488c2790572)) (q (ReplayFast.packedGroup 6 0x242c3fc831b10ee17f422c822309ae161c4b082030d7e15922fac8430be220fa055c83d1086123c40386170de602ac36b8629073917c608887fe8bdf207c02b883e8bcb2e942e045d9874220fa2c8c25305ce27242c7c6f1136513be5ba8b8b08c6186427742af903e238c01483ff10761bc4389883d0c7a1a2426181c3055e210a051c0350572028a2c4c83d11421b8422b831c8acb1b842ce45538c9216422a7c8410b1e02b2293c3e50781145e49880cb1186168c42f88da89df2dc420a8931178a24fa25ac8411512157c49144b196a612a2054c0a9014a10242b244ab978e2f6a254c54b09ba24c2245cc6104de227a238c4b108e1121e5e38ba51759120662c884d18b511de29b8554853b12d4067829c8027004c007883488e7005c00988828503061c009828088cb18ec255889082570044007812a866317bc19842b5856a0cc218fc2b50be10926124831e88c723d430a445191ea2eca20ac8f51761095612a88f886472b6419143a994da23da071c0e308290e9e45f883a80cb019441d43978e2e11920a0c2d702810e0e1cb883a86cb1a6c44a433582061f6a06ac0d50c690c960dc85d886371a9423b431985f2198a172c73d0e8d0b6623987cc85a71b2442340e9898a03a208dc861108d009e08d8026843b23ac48740d193be27744b180d08083087402040ad815a2102089c8230a9d0106089804085a30e6c38c86cc831f063402c818e816302c446042cd8e32171a162c3a906350b063e186010ebd0ace387872702a10abe420847f0ff2253a155c7250de50936157824c854712cc25b82228457122c115429b88c6151a14ac7150939070e0e1817f0349074e1fe81d284af12bc0d241d382fe0c620e8c20f10dd0546471870881f721fc47b40cb971223ea064c3fd122100a640f8028816f06bc08c82d2816325ac55f409d822e233204ac20105a101ae41f8a4f0ef20d02029c053053501a60d7811108de1d8a026c2170f6d00a6014804c80cb131c25484a4809b206c425404b8d260b9c3fb89b0805301a4014804b07fa05fc17e82ff0bae06940e0883e80970ff413c881b070500a603483fd10820e8c42180b70052012c41d8087035e20fc08880570e9620f40a7872b08ee013410081fd081e0b0c22c802b027a15d430084d712c9013603483fd016e00a4025883b010e20fc3a581af0b4221040888189029e013426e8b6915962a2404a887f11ee2a4c4368ad30636210c2af8a9f125615342a9854f16be2dc45c388fb177228ec148825511f22a5c5568ac315ae0c8c3f78b75171623d45d98bc50c3e17942f482b50662182430a862302aa293c4d9806b18d2206c1f2834700ae271c41e81110ef20ff413c8acb177228ec64583c5015e2d4c2d185bd10c20d9c28c836f00ca1b1405d82a3174a08ec1b2406585360aac04288e0809b0c04330802b0f8618043fc8960809700a442086c8805301a413c8845009620f4014804d030e06244a082170cd60a84020883e809b01a41fe804b107a024c0d281c7107d012e014884500d202dc1fe82790746012c014884300d202dc4228279074601340c38189126e250410b866b0e560a843db804900ca0804325866e80cb21140348279030e24dc0c48217128219ac15087b7005e08a40c0884108fe1f341fe806b07ca20fc1ca839f0e7605540a8834703461ab40d8806505821b9442a835f018a1fe426b85af10e2095c09f82230aea240a032c27905620324159404d805201a41fe827907ca206c1e0404b9076021c0d782b9006a029402681870312250410b8527035219ac416886301960554025404d87fa20ec04381af0b4220fa025c09d03a100a6422806904f20f9419a82fd05fe019417e806905fe175c42280b707fa01ac62483a3005221043fc82fd05fe175c180884510860ff41d1847f0f9a012c0c08189054221d410b82290e261cac3db8049107e0554356874b10e214c425182230ce617d426881dc8097141442082eb05fa0bfc2eb8c33064a316419a8a3b052209542f288f915122a5c2f48acb056a210c2af8a9f155a2b0c56b832306622d543ef8b6916ea17cc1fe827907ca2ee463481a5149e02c44e38693107e21fc29d8779022223dc23189431526074c2a389b115a623241728451063623d45af87d10c2a23ec5d98861178a188c30f832f06ce18ac42d8c5118c2209440d8c8a805320ec0d782b9006a029407d8189054221d410b85270d52257c41680490052032c0aa83a7009a012a032c83d00ca203443a8217008220fa07dc3fd05fa0bfc2eb81af0b4220fa058c2cd01620a5205bc3a1107d01a6162817f07ca210441f81110382192c1ff809110ca069c261883b037211fc389891d0e1220f416c806907d6022c04780b70cc203ec217c3851195031e4ef80c713b90b1616286410e1e210c42087c30c021fe441f8111085e1b24420442f907606bc46b8057107a11dc395890107fe0224260814f09ae2582162ca3b052209542f288f915122a5c2f48acb056a2104421855f153e2ab45618ad706460cc45aa87df058a2da45ba85f30902025443f88f715262aa446488f50c2a21b4569831b16ba26cc035842f17c62ee4634883f149e24ac3bc80570a9a20f44e385530a9e1f442d188fb0a162ecc4308bc51112188c30f869d0a320ffc1b7881b191508ee4ef89dd0476) (ReplayFast.packedGroup 6 0x1efc2ce8803098a12420eec83b136211fc19f813303ba271c11781b90cd625720ebc84516a612a420e845102362f14311861f06ce14640eb88890e062f8a0ebc6a319160dbc0eb448b96fa2dfc461848b104912460b2877e835704445e68bcf10720a7c0d5866882631f0c39c829d11a204c43ba866e826b04d433941d7908a190442088e70e721fe436c87c30c0215ac097809b0b0e075c4b7878b0ce21b8423e859c82671efc099448796d2056c5bb85f308c62ee44788ba5093111c622b82c91051117e043874a88930e6441f407f84a601fc0e389c6888b21145a984dd16ba2e2c23188f0885705c4414413f8d7604fc27a408b8312022c0d2441d96d2137432e44178d0e15ba1e3c8450c021c6c42287c30f7215ac21f84d6876b0c0427641d9830222ac1e383c10d8a0c0430087c303b20ed2208c91507810efe549886c876b18fc273439d810a22c21c4ca9f096a210a115c07d04550d96241842a86771c4c12442c58aa225ac1624309862e16ba0dfc1bf0b1a117a183c3df0d62115c1f742d197ae0d9a159c7ef16e90abe3b884f88457130c115429d844619ec12bc5310ebd092625688fe8457219c3844085922602120c1c84307d2060c2a1421d8a8e02c20bdc53708210556124830682832df45bf88c30f7e1a2c3708133900605940a0411993620b9c4958a890a99045e3df84c880ff0b9c03f874b1361021640f8084815321b448b40a393be22844ee409d96be13ba042c0850f860e8c01483ff0146210c04e8117010e06bc32080a8822f021441d82d3108102a6224817f022e04643dc841d053a0c04184409d82fe0e8c04e81c300fa20ec1698840813b20f4378809d1075028e042802907fe05540bd822b0146015c41f40a3907a123c4208181035e021c30087c30e0e1bfc37c87050ca2235c051883d091e21043fc860109221efc1ce84450c52199a051c0a902661024051856b107e04443a5814f0bc208744b34133907a123c42087f90c021b3434286db073a228431488290266199a115c17b02aa02141ff8943022e1f0c1d18641083a1ee418081d2843b042c26b417b82f602120d1c33b066e0f020bdc83b05a621020aac0850c021f0c1d1802907fe238c387815511ae06bc42087f902f6055402b883e82f720f4159831b0986130426b88cd022e068c4b0814f107d02763e182b30986130425f82e309ae02720aac70f1076055425788b482ab1f0c408881711c61c3c0aa883b0de220f40d281c7107d055641d8601030221043fc849108fe1efc1ce84450cce1a5c26885cf0735021640f808481571d041b2408d84a614ea042c845015602341ff817b0312061c10b8087006a20fc088874b02aa021443183b50cc219aa0bdc1af010e168441f40af97161052046c08d030220ec055884500520ffc0c481871082085c23f817b107a08ac41f8111015e0bf433085d704521edc0aa8735043902be014808d10760ffc055817b107e04440c0883d045621140c38189042e210405783bf0aa624ec12b40af80520234420883b07fe02ac0bd883d107e04440c0822b08fe21140c38189042e09e449d80af11c2055411486ad0439095e33582a104521edc11181550e6a23a210ec0ad094618f4111417b908a06240bd8661008220fa0bdc845030e062410b883f00820a841da866a811b20ec055802907460ffc0bd808d107a1cb412b884108fe0b4440e85cb097a153c41f84a3111a18f410e82230c2208a40e986610daa0abc1c442d184ae210c05583ff05a20bf417f85d7034a070441f42d187fe02ac40d81d2855f071420b429d85060a142eb895884af00a4046883d107602ac1ff884105b2095c18082fd05fe207c157425784ae20740e94257907620f442087f9091e1cb40e987e70fc61efc12b860b05390abe420847f0ff220fc41e85d7034a16840e281b90f6a21c422c8531090d0a7636d86d684af11fc41e848f098e1b7c41e872d0f7a115c0e282571051074e13c8526811b02ac01483ff053a074c180883b074621043fc847f011a206440984710b9616142a784a310e20a1c2b385b30b721eec3aa82d10b8d023617e82ff011a06940e3883e83a7210c40f81d2853b02ac1ff851f107600a41578819102611c442087f908fe172c2c2829c8a3f210c0e9881d04f20c22243c22309460d9214ec7c90a9e167c25185b30c7a088c14e81dd073a182c2ff86cd0e32147c2b78598855f0ffc0558093034a071c41f417b874220fa055c0290bb21c945b48a3b0b2214fc40f82af1596206c64588e317c62d542ae8c6907fe0a4412a800b0bde20f44e386f1136605ec0c0817f10822a244218a9f0abe2a5c41f85eb155a1de418f8ac3127224f454987df155221b45ba89170be623245ae846316e2121c2618a4f1256153446d85a30a16032c5d78451178e18745ed869d0a3202ac1b7888917ae2e942e0448796aa2b2c0bf8841151228ec29f877912722a4c436891716ba2dc4421855f153e0a4412a8a97155a2b0c49e87df001617ac18f8b750be62aa446484631366211401a8c8b0e96293c0cb892b1866153446d85a30a16032c5d78451090e18745ed86250d3a216c47e8c3d111217945eb417b80520ffc15785ef103e06bc2fa883d0e4a238c31e881f035e211401a848f107e04440d381c5029e1dfc0bd84c50aea168435d88410986)))) (q (q (q (ReplayFast.packedGroup 6 0xbec429416f94c2298c41f817302dd013e35d8075009d08260b4803f08d107b631f80d50445019e033811883c70dfc11341dd837a158a0ecc6d31089075e247884283ab19c43b28695083d05be0b7822483570d7c1ae8854834708042cd418d844a096c01f825882b7312420d879080e70f9403941478c0e0a5c23d88848283221c62c413b8872088a09ac3e110a904763c387891259046e3fc829c8233210c1f380fd0319032e42183e7101102f6387846b0e11027e1c082ec80270f94009409d95122a4c10e8840812b068c6244085926a088203fcb7517721112025c0350572029201bc45b108500a61d1881f006e0ffc4218841107e0e6401440379086210441f83a1073201fc3258029010a1a9c35186990d421a9447383e5006e02540428703006e3124421883f0732210401480850d320f945dc86a319161a9c1d08acb0abe2a7c51d829104aa2a2454b8aad158624f43bc804b0a7e24e4549886d122e1fbc00585eb06622da45ba85f3155231a41cf839500fe2f8c3fc8811102e0274042807f107e0e641d0864b1086210401486a70d461a6401b8c4917c61bec38083e50d4a1a840888a9f035e1fdc01a883d013e0bac1848060813f30cc08e80bd0c961a9438086fb0fee20f408e8b55102e204442087f90d46322c34c8c6908fe04d404d84d70b0e23342ba87bf0fee20f401a81af15121de451d804b0a7e24e454988410abe0a4412a8a97155a2b0c00585eb159624f41988b69022224bc09d809f02d2131448d859d18b2316c44f85b70b7216cc3cd85150d1a215a05ec0bd0aea233426b84590cde19cc145882903da05c40a082ce817b00d43fb81af07ca0e7c1d08111101e24bc09d8075030e05a40a780e912be03bc17e81fd0e620b7c4138267057a02f4121409d907611fc065883b07ca322c56588410abe28ec148825515122a5c5568ac3127a1fbc00585eb06622dd42f9811105d622ac1c585af174a06041e78317013e196c08c81ab11b60272065cc330196192c38088410ff21a645dc86a31916239c3528acb1086157c54f8a3b052209545448a97155a2b0c49e8779009614fc49c8a9310da245c3f7800b0bd60cc45b48b750be631a408884dd0e5e07643e1860108ca1adc21f8b8b0f7e24ac41e80490cce118c1ef8389038e11741188b5f02d20d8447840cb96aa2d744648b7108c6032c2d1892b0711025642283b503b210442d786c5078e0a2436c872f0f86180438086fb102220ec33e822908321fdc1508109107a1cc42078829061a1b0404a87930c3611f42b0850703aa0c92065cc49019611445e286230c3e189434e836f10b62224628811b0c62122c2de4141812a0b842274135907a116414584cf1051047639784590ce6195c1454037907e01fc09a8085006e1c0c5f14037908620fc1cc88410052021435386a30d320f9419b85af0d8a068c0c0833d1772322c47383a11596157c54f8a3b052209545448a97155a2b0c49e8779009614fc49c8a9310da245c3f7800b0bd60cc45b48b750be62aa4634807f022200dc41f839900fe25a201bcb5516ba23245b884630e720b94466809b0e021bec40888170aea1eec08e87390c9621043fb883d08b2125c1458673006e20a208ec83b08fe027c4988451178a188c30f869d0a3205043628841062e1d643ab82b70b3a04742c141419866216c47e8c3d1112046c2de85a312560e2209ac399108a25a208ec2090e510216421883f073221040428029909613dc3518028806f051c01b84cf035e044432b82cf06da177409a81af02220dc41ba811d03ca053c4af4135919a15d43e08453101e13140c0850f03c60c9200ec01b003200743b141339716118a098c8db0abe210204fc84116fe230c347856f026501fe03f88431082027c35183ff1095043626e8b54813f0dcc1ff84f7005101fe565883f0ef228ec03f853f1272210c54f829104aa2a645568751127a0e7449588c1122e1fbc34c8bb9089231a400585e906620e245af815b16ee17cc23183a103ae0e743818acb107e1de451d807f0a7e24e454f839d1256230448b838916be0e845b48b71073e0e54421829104aa2a645568751127a1fbc0ad800b0bd20cc45bb85f308c62a24420855f149e1a8c645884b0d322ee4353844918d204445f1814117c62b2c41f8779147601fc29f8939153e0e7435286a11256230448b838916be0e845b48b710c961a64351839f072a210c148825515322ab43a8893d0fde056c00585e906622ddc2f984631082322c5dc844918d213744988451178a188c30f869d0a321fe430081310c0221043fc84dd16d21a64351884b07ca322c5dc88e70d4e31a408882eb071622ac5d285af03020f3c18b89450cb620ec23f8645013e20ec3df87010df60adc0e786b10c4e04d204fc4ef179a20e414f810d013e19a2098cc3303ba192c37d813083bb31244788c5918b61dec1b18ba50ce905065aa85a3019611445e286230c3e1a7428c87f903ba21043fc884b07ca322c08882eb071622ac5d285af03022eb41e783171782251432d883b08fe06ac5eb8889102a23f461f85c50b7e05042de41dd9866216c47e8c3d1112046c2de8b7d16fe230c345826f0dc2227c2438c49066e068c0c081dd108216f45bf8b7d0d16230c37087f90abe2a240888acb0ef228ec0d787f7107a271c28589b308fe) (ReplayFast.packedGroup 6 0x124652b849089731de4494448586be12143bc89290971046e300811a89732a8455484b9064512fe5aa84be899f2d7420a44bf803e0dbc2c08926803f2d544228b7106de24c400f8926853724a414d44bd87ca0bac2d7441588d6105225cca89124d095e3fc86a50136135c12b437b87260dea1a6c3e50cc20d3208cc8410ff20a1c16b81190b390a7e3eb829e88df0bac23744b587fa067a174cb5f0a9504a610f812905d10d2635386a307810d161a288ad069101f603e874e896331643cf8c5a84370e0410d44a989b62202251c1330896118a20ac0af082a112e4768b70880b0854110436390960fa41b143a982fe101201cc44b00710b9e17383a9149e03ea0cfc093038e067a24dca890936210224fc4c5046e04e224dc8c708b6157c5508926827f0e2c09f4119837204621f1c3c1060213ea1edc3db07c60972038c83f008e071c0384499907a271c282853c89231de449c448b8ef2249a243c7cf0e6d033e067864710a11216229880488f703ec4934417882e1b82223c6010e1e15e2167c84108fe1fe4167425384a60ea4527808c873b111c49442b58bce0e720f9c00b08a617a40bb82b48167004430281f30166126c362832080870d7c0214415971a1052228cb8d08a1118e5c6846288e72e2c22844458fde1112235c7ef16ed11a63ef844486472b04191445b9582245a12ac255152d114e12a8a988017095400544398c66151a20cc63315290b9e173853e86fb0b9c2e9425384a614fa177c01508b50386070843885d30ba41be426788161062058c0b104cd00ee01d884285c3114c42341d7838e075a10ac21505c1036607080d8821f043c17744358a7224321cec5e907390ad649e82b4873b10d415a435f84a6174a0bcc2fb06bd05de4218a9f0abe0e72072c38b01c905d60bc817502ee0a92232c1490819116e330866a865b25b413542ef81f20bba089c32d0225096e12d884482632da45b88432822704c408942e589d613a433741cd8186031c2ad852280bf1a8c02f418d831a109a01dc83f038205fc092803a82b320fc1d080fd05ca0734023815888a71fe42c9444f87ca1362224c8dd109504de09b866e888f1de441f4433905e24c20dfc6dd037d100e26184b9033d06de15f81b708050b9641f8047074210ca017c221005e0b921fcc73909f501b6395806c8437086c1fc837a852720ec28085cf052500ee41f8843073200ea21ac2df127907860f084e2880b206c42542499016024205ac21b0491005e00b801110960bf41bb403b907e10d420280b5007511162f9860311da2dd221cc72b0c26191c33740fb85ce14ea04ec09d107e207c4a3409d81f624ac04e4433907e03f441843bf95960efc48b442d94ae24e21e7c3bf064502764208a89013a05fc1e741e5843207921fac17f0be106ae42a81ab07e9013e052805d009d004e1d08012881f1c4c344439d955a2b0a1b6c7990f3a215a02cc7c300b10cde261869911710a7610e829c8203039c08042459096074c1f2884707821c4c3d68150820303c4080420d866e0e720c6c20d0a0e04720afc40f1095051605d818c8233131409c40cb88ae051202cc36d0aea0914422403b908603f401d80cb023201640af4033806605a409e44258ec221243b385750271107e2ba8381119904de09b8678848b228c12243958b86137a122c57506da09121bec37d0fa50dce41f816906e50ade15b839510890a4e23f87fc8517194c145417183360a4c0b8822680cf019c421436f96e20656498836f16fd064e0ca8192883b1bb41134419912e088413081eb10dd1046262852f00c1103e1f2842c8327157c42f88430006064c11243f388fa129a135c5a90d7a09ac45e42e1810600b417043dd8396119c46643d98fae128c3dc43bf82fe210454483be82bf057c07a8224879f210c54f855f11dd03ce41580f2878f0e041c9835e828b1a0c1f740e582ca03940a242038a721f1410143b590ea0b8a1d3c80b0865007e00f880283af20f40e281c103ae13c21cec33905310dbe49885170d162df2055c649015500e601c8844826b0f6409a435f822a1f4a05fc105020602fc051883c85bb14d43d1876884ef1dc43b6840e834306e42e581a083bf1b440ef426784ce2102042c2770109036606c836e81630b7405842e180220b82109c2dd06bd0826104883e8097012c41d409f8426027a0e9c1d3109508ae043822a81e703cc4234281801e11ca0ddc00f050105be0bf81ba803f008c00f816e872b0f740dc83a6871312c442241f38c0a127c4234147828e20ea0afc15f007620020f3c1e703e50dce01f83f286e316d42c4436f8a8214aa01dc15f00760a620acc88f02b10db63e1803510890d9e1c0892e86c7212c13c83aa84931954124436190b20d0a1afc0b1122d0d765ec8888867f1da41008359068d0cf64228601108a1f0c2124325908a18dc223432190960f9433083c4861306e40d784d285db06bc24242e58442102c170c80b0b150b7e5498805155e1d42050c83b035e0282167c8410ba2241a162c83b08fe1c4c1ee429f8e4a192c30b866e80b70b2c0ff805a81630b9c2e98a5712722a5419080b110810a5e0b48794806305a4018896084df20f4338811d08ae0a4a0efc75f0ece077c1e8407f96d21fbc03f4267865a0b12089caa10225096e5a9841c843b211c35286b282e7)) (q (ReplayFast.packedGroup 6 0x202c43281c7038a09e435384eb0636238c40b88110e5604a440f800307fe005c1f282eb07920c5c0dd84a1035e1682094c2d709c6080c43981cb10fa08b43f5813b0446240437084590e161afc26f818b0b9a086a06cc00307fe005c1f2881f00c612840d785a08013072400440d588b20a2a052c189030e10ca051c2170dc5015644c8be30c4a18ac192815505de1524630864d0d3a1c7c2558bb9175a1bc449889b316e20b9c1df8b5c800705fc42184eb0006156402a84d70636211a02ac0030aae15643e2853902fe210c1f284eb108e0c6c3fc809b039612ec16b85f901aa0bac19f400382fe210c0c3889903020f942758003108e0c6c3fc846100aa0c043a0873f0e86135c1cd82290fe2098418f4055903e05fc4218847059e26cc0c087f908c214e41e584eb0636000c3e28a8906be09540bb855f153e0d94565893d066206240c3889907ca312409482eb05f60eec17e83d70cc230cc16b820318d22334250880b108a2d54114802d035e082c03e840508d2088c52789c716d2036424887d911aa028c3a283bf102209ec29e813316ba029424584bf06222ee41f688db065e19745d78bc105a21934317816318b20c14193805482c70ef42794129830205fc42188470ff21184275831b00061f1429c83e502520e840ff842111660d643f882d7073504a60c0817f1086211c3fc846109d60c6c3e283e50c9607b440f85390006211c0bf884309d60c6c3fc81af0e56192c0c084610f8a0f940b183e506b21d4c09481a3068d058e16b821d0f461e6c3cf87f108ae0e6c29480ff02c608041a18173030908760c48187113206041f2873109420a84405895f0452054c11186590a52233407f822483db211410e8601014e0b7406c8347013607b218fc731089107b610081ec830b0e8c46641638f8a14e409b86770fb20614286816307e215fa112c3a30819068e35081a28007206c42387f9103e05fc42184eb06361f1429c8189030e22640c083e500060c043a0874309ae0e6c3f5822904c211240fe8731078a0c7c3ae86e10c0a167435a86bf0452192c0538845010a2402001c18102fe210c23082cf0f8a06240c3889907ca121c2718769108a11bc2ff85f9035e04a41ab830d06a20d4c069827d04c21284405895f045200b411180d9044e000c112805d057a0afc0ee412985d622640c083e50e620a8411481290446233427d852886bf0d7c02b89c689a30c9461e8155189a0bbc6318548891f120c268444d8b6e1132220c15f004210d6634854887af0c041758434873712ec09d437187ee12ec0e5813a863b0ff44a142db8bbe178c42b42d78e820b6a14acc330eb509061eb85af018a0d1a053c4c10881008612084f4803724c4010801a814b0b3c29c83cb0ff2118405584eb0636072c40b86990c96123c396881f0352178405281d70446135c06c8513044e0e6c22b8295063a228405340a58bc2029406b837105ad075e39684c108b2075a09dc7eb02750ac615c82b089f703fc1d1834a8563085c15844eb903e015c41e4473823e061c432435585662d741f68b710c4a24c4315831109d509b6239826d06a913b609984a304db137413643c5878a0c341a341b3987e055425881b309d913de31584f2885b1de421644ef864a13ba27ac2ef02a9010e3bc804282b709040ad81550a360bba269c6190e3e189426944f3864a3184277c4ed02a913ae192869d09d60552276c54905dd13ae43482ee889730f4225410d96d21824086846886b72f5c1ad44bd902a18b2258c81518a511b642d862c8897216c6294439978e2f72214cbc50c4110665e28bdc86cb179c2f5400b801617a2192cc8b0b910906645824085df322c21440b3802a02ca031c0631095039608880e484cb112c41f423b86ca210a069c4bd1095033e06980ce81c309f417740db81b60382103c207087108560068214840f0b9c20c4043808624e20cac6dd040d006e4988195003608ec132431f8bfe1e843ae42c98a621672061c187021d00164ef89dd0186001210ec8450f9608720a0c14109620b2426c421d908a1c3c19241bf908a087442386010ff21c3c3e184d704ae06fa148c141096211b203fc84509ba2da45a98a3b0522002c22985e9063e1824645884b07822a2404e82df127a01fa246c48d1089129e54f895288a31fe434a86710d3d112e00988430ae607040bf82fd0f8e019c1104433842a099a188cbb908650c0e18883030b5d03d607a8077068910ce30f835517890fb65dc8621178a2e94267426584ca122a1aac47308961142187c9df0a3a277206fc2ff01bd031e4ef89dd018e1474388430598b2316c0a084810f3e16dc23e84830ae20674253403d807a1172083cb690566139a034c305061d0016288806907da1e140d78111003a210c1aa877d081a001407f88d8820b20dc4b040f196be2dc421940e5835e00d40724023821a22ba010c023004212a2073c0e701e21d1200dc105020e1d1200cc019003612a2273c0af021a133a223c4471089136e18d817d04451136226859c89b3316462d81410ff602fe3cf819c80d7293c4d9883b01f601ac49380c3017e21ea1b2c5b706c9134e34e8c8b0df912e617d83c680c30c5c030439988fa16dc08c411587320bec08a436d89722aa210dc36d044d045608a821a89a30674279404d809a1982031c0630375) (ReplayFast.packedGroup 6 0x13aa06dc4eb103e001c03f8089017e211c30087c30ff2015c0d783f510860f940ff83470d82032638786d90f86111c261872b0cda0f44414847d039e0b8205fc7c3108e18043fc881f000606bc1fa8843022213ac17682e30bc2060438786d911ae03241f281ff051e0d1c07f81490476050c3f887608113000c0d780d3108e1c3c1f2808880ff001c40f8003035e0fd442188471476015c4e3825309d6036c0438083066e2f8c387872b098608ac408881700fe211c001811680ff1fe430087c30512095c33f8459105201fc39c818d123d01fe36c84d905121a043e1860118662b2c62483e500fe112463487310f66077c05f891e822f1c3c0d783e501a6022206dc007103e06bc1fa8843108e044427582e30bc2060438780db000606bc423870f07ca034c04440db819213ac40f8057035e0fd442181110bc2211c3fc870f000e0a2433e87c30c021cac1f281bf0452130422c82c302e21b0439840c98b52123205ec72b095a045a044c60106061f0c18b80da809f090406281fd02a6218a007c61d1116189461e862f189a318c2774007908e207c00181af022213ac3878007001e1cac6348367009e1a9c13c827d04560224161814d0255013e40f8003035e0444003800f18d2213c262884707ea04ec3628163010602043d982c1016e0c4c1c9802905e5001e423881f000604440d783f5108613ac18d8035042a03240c286a704fe229c13e8261009e0b0c1508811102e08b400984c3070a02f430087c30e72176c39088a512ca247c2ca8597084e06340b68006830b207c10a8847000606bc1fa884309d6044418d8035030a02040d1804f0ff218043e18739114a25942628139047a07444af84a10542032a0d1c4eb0006044442384c30102085401a81af00260f9419081ff03f6099c36283470c0a08f40198139098a1d8448681db09ae1ec421d4185903e08540018035108e06bc08882ed05c60b0c05281d10c0a08f43fc87c3125e04e40a78149098a229422740cb829215da027c0b704cd003e423881f000604443878035035e0fd442184eb0e56068c353827f114e09e413e8397011208ac48082c3076a204440b81c50982060400787d7019617dc13585a9092e1fac46986cb0e1a00dc20886bb05ca05b43b88554801f003c423881f000606bc1fa884309d60c6c0c28035035e0444237838b009e08d43f441858ff2135c0c241a389d6207c3958ba5108e1c3c0d783f51086015c09d86c502c6021c0418337098608ac5f18bb90d42204440b81a30fae032c24b81cb09d6207c00181110e56211c04186c5035e0fd401a8945016e1aec0c884c5062612840b6802907ca0ddc0fe8181069e167407f847d005a0c1c3b9855483971b2c30087c308fa0a7417084590395068e36284eb103e000c088872b15960d7c51d8057138e094c22981af07ea05dc49e81f3021a10c401a8843108e31241f2834908920274398810700ee064461986010f861b0412b87f308b2068c26941cb839e20a20d1c14110510646185894482c71b14275881f000604443958035035e0fd44218847035a0bb417185e1039206040b187d7019616a418386cb0b6a0f344a286bb098a05ac2ce885d01ad058e001881f02220b8c1d78189030e06040d784eb07ea210c2f082ed0d8a1cac423831b0092058c30087c3030a135c114845905861cc436083df0f5619ca0c2c7c3108e18040018035035e04444b282c1029e05340a484c50e9a04e411b886282c700d40d78111128a1aec0cb830b08c904ee1f285ae824f16a44218739053e0aac40384570ce225c40f8842482471934085cc6909e5036e46b813881ab0b6c09440c389420b0a053c3bd05fe0bf443e407d8e5612b42644049908608c42db823b071a03fc2ce84c50efe053c14b402d8196058c183401b96d2207c565801a8007192c1ff881f005a07040bf8865024611cc13081270e3a0fa4001881b0fae0f8a016c049103600b2024c0031086211c275881f0e7214e43fc87c505ae138c3c3878906360dc40ea86b9035e012409283fb00fa120c44e81cb07ee1fac39580d508b2042c41488110a120b6a024c84309060c6c0e583f70976205c3c4878707f220443b6876f033a169c1f986e905b5006600c871109a500b61ff802d108601242758003108e029c42282150185001e2ef800681870f941d081ff05d60ddc0dd80f903220f22024c847000613ac05280a7108900b640f884300060fdc42384eb0fae036c09283fb0636029c42280490186061c0c483930059012639582f10fae000413e81eb0092079206dc00309d6211c421831b0275012644e8201019d00b60c481870542202c114802d0446218c02480da814f0c6c17a864b0396029c44e4163865a210a06ac3f7113a1fac06a413b8c961f5c0be81cb07f100261d2800882531e243c3848f04dd036642185a9035e1782001c81b0006207c1ff8129038211cc432812304c20362094c00307fe005c42383e5103e13ac421812906020e141e081d307920d2413f880b10ca07140e387a70f621eac180831b11c6205c40883e50a721d0c3a084d702761fac1148261002606ec18b872b12021164067818b051613c4339820103d2089c20b83470d821e8c35f8685121216942b684768253210c09440c3818621f2094c7c5108e1fe429c881f07fe000c00b80d904fe))) (q (q (ReplayFast.packedGroup 6 0xd7c51d8057138e094c22981af07ea05dc49e8b6911aa13ac3958847000e1fe46198843063607cc2348035078211240318181013a000439883c709da01dc634804900aa01b40248003000a21140278387071e2da45aa83e5078202745ae8b71103e00740408063078e31a40d780350222020c224873100ee16bc0628acb06be28ec02b89c704a60fd40f9845302ee24f423488d509da2a240c08c4909d6021c4238be3000e1fe461988430abe2a7c3bc8ba507a6133c1ea836b099a02f44d9801b175a12ac34e864d001e01ac2e04061819e088a019cb55108a06bc088877914762b2c019883900e90156226819b0a62226a024c005108a000c40f801d01020f9403183c718d206bc01a811101061124398807715960d7c51d8057138e094c1fa81f308a605dc49e8b5508d22da446a83c1013a13b45ae8a89189213ac0438847102e20445f1800718662a7c42187790bbe293c046892706de09b402a806d00060f941e0809d000a2d5440f8acb06be28ec02b89c704a6114c0d783f502ee24f45b488d5153e1de442184eb108a013c1c3838f003a020403183c718d200d4088808308921cc403b85af018a07cc23484ed1892021c40b8811000e0f4c1ea80ed04e60dac0748061009101b63b5855d090212a41aa406182d21dfa02ac1030462200c3f983050c3a2e9402a404f96d200145aa800307ca0f0404e8b5d16e2211440f801d0102018c1e38c69035e00d4088808308921cc403b85af018a2b2c1af8a3b00ae271c12983f503e6114c0bb893d08d223542768a89030231242758087108e205c4088be3000e1fe461988430abe2a7c3bc8033125e04e441c816b01d203bc07582750656133402480bd1366006c1368ba5175a12ac34e864d001e01ac2e0404996ba2a245f18b691866157c2ef8a4f011a249c46d836f04da012405c83690f461e7c3cd81ef10ae08fc138404996fa19745d784ab0d3a19340078ba50b810076275881f035e001c0888005108a211c1fa88430bc20b8c0c0801d0b521f5c39c88170e5601241c88451102204dc24b87810f0616b2024c4eb103e000c0d78007022200144228035108e1fe41fa88430bc20b8c0c0801d0b521f5c39c88170e5624bc09c816d098a14cc1bf822708ae04dc1f787810f061dd434884f90eca1f04391401d96d200145aa8003103e0444171809d16ba2dc4565835f1476015c4e38253035e0fd40f9845302ee24f423488d509da2a240c4818703020bb40e484eb108617840d68847000e1fe46198845006a157c54f877918920f941e3804918d20074353827907660cec5f18ba5036e26cc267801b175a013c5b48b55108a1de40ba8074809f04f41c382a500e9007608882e3030e21140c483c718d20f9404e8181035e0fd442185e105da06b4619803516aa015c51d85af00c20f942d78035035e044415c82170146007409e838f070e013c0ee406180da0e1c1c78c49030207242f081ad16d20a9403083e50b5e31240c481870392033412080c509ca2e940fe8153099e218c30e822f16fa0152030c85d04d201fc62c8c5b09021e84030407f96d223545ae8b71126209b430e8ba500a901d603584ab0b8200b2036c1c9006a06bc0888033125e01d409c816b029e05240748795069603ac062832b10ba1334030c0bd00b900760a7814d02921d344314007800a211440f8003035e02dc00380a5042a16840408266800f001440f8003108a02dc00e808304c212840f584eb035e0fd40038843102e1f5c3958811092e0f3400181af0222211401a86bb02d60e2c0da884700c20f0c2d781b703020f8409a811910ba102423f80a10182090a00ecb69103e13ac0018005159606bc1fa8a3b00ae271c1298a89152602a41af845302ee24f45aa8b5d08d607cc23484a3000e044442280350d7605b400e80e510720e2c05b88430abe2a7c423877905da0b8c2f081970302062452785a9011a249c1b7826d0c3a0dec634806d0d4e09e419d8be3174a26cc0358bad0b8212ac168888b0a32125429984bd01a21d1419282bb036501b6423881f000606bc0028845006a044435d816b071606d417681c9079a217406b82e3030213ac1fa80070fae1cac42188170232204424b4069895600ac016c69d0c9a003a015cbc10a4a163c5dc4007908a001c1f280b70222020c25082610e6206440694007908a04441f281af006a1aec4a282ed05c6065c0a48068800b206c42384eb000e01fc35382790e1e01b403f88470e1e1a9c1158007103e000c0d783f500fe044413e895f038a211c353884309d60b8c161818100561aec0cb816d0292001422785a90e1e1fe429980f2800b207c0018111035e007403f827d058600ac35d81651072001c5a98acb06be28ec02b89c704a6114c1fa8177127a2e945448a930152133c5ae88430abe2a7c3bc895f149e023449388db07122eb425581f308d210c430e827917c61a7428c816d05c6065c1148181108e13ac38788171022071418d86a716d2096c26e872b12020e5c2e089b3111600142fb85a90fae088c0168307092e151429684230aaa13a413b4005903e2a2400181af07ea210c2af8a9f108e015c4e38779147613ac5658c49000a106c31589550576318461f815a80db06fc260806c80ff01fc0448847103e001c05f80db0ff206bc30087c30e660fd442180570192) (ReplayFast.packedGroup 6 0x5fc40d884a80ab00dc42286411082210c4238181107611fc422871b0ff218043e182d305c2111c36c81570136081437082c880a320f462c8c5b0ef6227c3d0807d038a0dca027c41b052901363bc847a806f00dc40d884a809712b43d28402805b00b441e4049838201ea01bc81f103600da022c111038e12d42018688806f01141ff8017006e00fc41f40379076211431c8037108101161ff83e5107621044228639107a0e5c4558036807f043c01e40058222001201ec893038e069201bc8450e2e211c0df843f067900d63278846806700cc41f401986aa039c5d2884717720d542678018806705a401f815c80630074245402d89fe2532015c84301fa07041f3818e80470444108804501321eda010cbc10059007e1878710803b26c424c883a803703c45d6400d939220f44d8883b0e3e10645e08bad01e2031c0894009987e12c2003cb6900460d02001c0031036212a002c169038e00f2001c64b000a207c0d78111000607040d4808301021982001c3ff108e207c0018005000e211400687c30e1e076418087f90c0206bc0888031123e076c48684c511ae050c0ca82310cbe006c275801d0106002200ec0d903020b8a00dc2ff05fa07dc25082ed029e05241a2400d85d60012003c81f035e001c1ff83f4800f0ffc00382150013001400480810cc10026002881f02220bf4161400787fe00140068005000e020c0408660800f000c00d816502da002442185331006207c565835f1476015c4e3825308a605dc49e81f3021a2da42758847000a0c04088800700922d5446a813301a2206c24a816910722f8c3fc8c330abe2a7c01a81af0ef217841718a8903020274527812716ba02341f6801f124e189418888db0d3a19742368baf0056222c61e84b118c200842a482fb18d1003617f8003003605a40b2883909d6207c088872b15960d7c51d8057138e094c2298177127a07cc0868b69000e2f8c42380090ff230cc421855f153e00d40028301035e1de462482fb05fa029c63484a1018621f44af85e1001a060404e814d15120acc2768a4f10c6023449388db16be04c4136801d16aa00cc2af8a89011a249c46d8be30ff208bc1198b7d01ae19743428baf01a201a2019c033095a183c0808bb9006d00ce5aa8c4902ca2da43bc8a3b159601ac5d78ba5006501260be87d7102e1cac3fc831b123e0b043e183070f121e1c298811b09061fac22c8811033a101a01bc89f09a5007624f82c0803713ac40f800302221cac565835f1476015c4e3825308a605dc49e81f3021a2da40038be3108e00243fc8c33153e210c01a8005060206bc1b3813d028604146348391071e0e1c262806f0c0217fc2fc876516aa235400d88170fae1e243c388110e460074261804f0252035422888c50dd214241f9401d8e56210c0d785e105c604a40c087eb006e151415782e4803713ac40f800302222da442387f90abe001402b89c7035e1de451d8acb18920bf405384a110fa257c0d685e1030202740e482a5151202f45ae84ed00d626cc5b8801b04da2ebc255869d0c9a003c5d285c0800f211c004881f0006044401a8005060206bc02b84eb07fa021c13c845f063a0ae40d68007039206040c381890762028c06b82b1042e06dc00e814d0099007642185e10ff204f40a1810507220e1c26286050c0217fc3b2859d0052092c05e85b70b76078402581ab08aa014414680f480130bac002400787720edc2d0400587fe192c40d800700121ce4275881f000604440028845035e0fd44218817003a085442387f9006a015c395804902221cac39c8817042a00d40d780570302061c0c482a104c2102c0fc81d103ce181421281050f161e3c32f82310ce2115c02a84c31052204408e405582d6059c0888035035e015c17685e10292053c05e805d057a0afc09a834e809321942d081c50986204409484250c0a0124353826104be01643b284c501961dfa024c3e50781002640f8005108a00740018215000e015c0d783f5022200d4421884709d6004c1f281ff074209841bb80090b5e1124147834704820d840c0820f03a21814024838f04720f4c1ea80ed01d21dfc0a58475058e0962024c92f036a05ac0a4885d03521cac12384c304ba094440b87f902720e643b0879f0fe21e6c238401d908e001c3fc881f000604440028845035e0fd4421805709d61cac00e80830986012439c87d7009e0154353827d04c2257c11681c509b61164067818b0c1a114411385750a6605b4497405580aa13ac40f8057035e0fd44218005108a1cac00e84c30092013c4238811102e1f5c24b80070e721fe40c080610722114423e859d0a62136c06787810f060cca030c181108e1fe40018035035e04444978139073205b4262853303c501561f283c0809f115c21583ee8093207c0018111000a13ac395801d010e211c261881710222f8c0418b69000e1fe40d783f510860c6c565835f1476015c4e3825303e6114c0bb893d16aa11a42af8a9f18920f9402486a704fa098419d895f05422e9411680f90376037c4d984311512131454980a916ba133c5b8801b175a013c63487af02e61ea410082d700c1013e0de81c90e5630cc42289c700660e441c7838705ae0a94111845903ae20a45dc814109a501261f28c49103e00740438be3000604440028845098602040418b551596)) (q (ReplayFast.packedGroup 6 0x2f3c5e086f512420ba45aa87c30d9e1b0a024c77914762b2c54480488033012400c401f8092007c44540499772222c1ae8bcd179e1f542df86ef032601c2021c1870312099a01dc84b0cc2091200dcb69003500c641d884708fe003c39c8451059a00ae42387f90e72089c22885ff0b8e1b9c270402980720c2200ecc33092a00a2004c0090215006622580868027211c2c183350839003e030801305f6003c01d4015907617441c14013803220f4030800f00a220fc420881f04ca1cac4d8837d107614144e3804308a6002c4028a4f003a01b402a8b69108605fc0e08067009200ac5658bb9103612b4550801301fa31240278be307fe091400b830105d61984124880b004a069c14c816103720e7c03c8a89095200c422d82b3108e2e943fc805709ce28ec0408779036205d40898014809f0ff40274051803220f441d806100a20ff4378884680a301840078843107e206c028881f009d014641d8019107a1bc4423404f82fe013c1428283055a0922027c1c102fe0f9c1e0806305fa175c0d2401380860db2007c81b002600dc044800f00c20bec04f883e805318ac0914015810a02bc38f869d0a3224944908bc11116013a009c83f00a2006441e883b108e1bc401b800f00461c0c41d88470e260184009809d002a210423f802880a3211c41d82cf177200dc00782630032293c00e89b1107620f428289c700860df4229883f0ef201d402d881f159624f451d8213174a211c5448113010a002c1988445015e02045f1806100e60bac61986251082157c08884ad07420224624872b005a0144315808302aa0bbc043864d0d3a1c7c20c8711178208244908a9f013101ce01b800f04c60064527801d136220ec41e8505138e010c1be845300ea207c565893d04262a24089808500160cc42228ba5015e0204420855f107e0e84423808900c23124039857301422a7c0c0809900d624843f98bc10e3e0b444458519009f25543178083009e0552050c83b003220f4256872b0489016e0078061107e00dc13c805b05fa027600780610026022400c883d006e20ec256811100462104150806881130ffc030404f85de021c027808880b70e8416581ff07ca108403983a104221fb402d8144801f211c030800f003220f401b883b107e0274007883f00c2045401b409d8e5612b4389809d02a221e41f2815f00c6062425c409d87f6018204cc0b102262d7c194408d86fa10b441f408998c610d2043cc61086902165af846a810731a41924081826610a203fc463085101f6218842880f7118c30e407592521482038c5b1000d01b6021848480d722a442040498092210a018c031107d003e40d800e80ab0cc4086400f9076006441e84ad0e5600b44d8837d138e14140218453149e14f41ce8521107e31a45b4800b00c231244238ba50e260ffc007818102fe0f3c4208a89059e2a7c198810d0abe1fe44548a3b013a10c42498779020e187420080f1175a12ac02a86990759003e0308019107a20ec256872b108e0ffc389802d107e2104010847f0ff20444007881f0d32239437583ad00de1efc0dc844303ae069a007c9b106fa00644e3883b107a14140218453149e14f41ce852100162a2442382cf1476081c4a483230662043441f877901622da415984ed174a041c088884100c212b439583ff0e2600b46348c491772207c00b824508522b2c17582ff022630cc5af8131175a0c445e0832f00d22f8c480869d0c9a003c31784930ef63184353844080ab293c5dc881f17822b2c16880070a3216fc1ad895500aa18bc61984d080d3211c3fc883b08fe1c4c38185d70af607d40d0806e80bb210c0bf83ea800b001441f405380e211740298258808b02ac3fc864b081e11fc4a7403580ba20ea014c221016607ea010c8470ff21a84435401980c20ffc41d884700d60b3c4d8837d1512095451d82e705be018402283e51772206c03588410abe20ec423847f174a312401b80190d4e1a84352883f103e071c08880631596022c15a893d0ff2253c03b8181013a05fc3428445153e10c403d801105fa1cc40fe8321078e13540148c691866293c02680fb11b601a45af80350c0a1abc0368085179e04c45f18bad0956008201ac0bb1076211c38980370b0601d401a82a711e6213432f81b90ec21dfa03dc2a1112608a44824077802e00f203ac8470e26160c01a883280530c5418680290699006642088470ff226c41be8a8904aa28ec17382df108220fc40f8acb127a0ad403081c70116044441d8847006e1c4c23f806b174a1f842bd87e503ea0b4c2fc8b5508d210c403a809d030e01b45b4894f00de1cd4047889301c2198410c8c69107621041698b55108e0114030871308fe07d42bd81c707ca206c0358c4900de173c2ea87350126023c4498be302a2098439882910b5e0c34619801880eb20ec20185ed037201ba01fc017007d01be41d8713108211fc43882c511e605ea022c8470d320112034c83f0ef2041c20a8159094e2d7a022c83f1076211c420847f00d60184389881f0c9601140c08069038e1cd405587f9015a1a141d682a311e501b601381fa80d7210c030817f07d620fa034c093095e192c20740619036212a02ec43d0d8d010e021883e80b31cac0164057907611fc29c820307060e5202ac955083613da026c83f149e013201bc055006e) (ReplayFast.packedGroup 6 0x10820004001883e8003000440d884a80030f9441f881f000a000409283fb006e20ec4238009043e0864150804b000e0de41a44009800200dc1c0883f07f605e2003c841108e1fe441d847f0e26000401b81f50af602d445d806e800b00040028379107e207c421800107f6049401b800507ea07040bf837500ce16ac1c9812d01b90016000883f07f600dc1c081788003210440f883b108e00040028843059d00160058005000220fc003883b0ba2211c23f80088017206c425400987d205fc40d88210012060c08f82f901ee10bc140400987d205fc455827f04fa224c1d34007908e204441d85d1001e1ce43fc87c50a7200843b28007096612dc3eb83dc800f003c41d88470e26205c0a34005801e211c41d883d095a000400a85d10e2611e423f84130afa001401a8569107612b4389800f0fae206c466874908ce026c16c890106c6210a002c73908a100064108001001e1ce2000c81b107e00440028001107a212c01b8027008600fa000c0170302004c4218037000a0e2c40d884b107e0444008883d1076211c389847f0ff200844a7800102ca19a4014813e8003211c52789b1147603ec046837d08a620fc3bc807500162b2c49e83311036212c008883d15120a6c24d844500262a7c02688430abe236c0428ba5020e2da44928051107600040228bb9001a2f8c34e851900362f0400b818100d6003c24a89c9039a1fcc00380490b7e12f42e28008802f20fc40d8011107a00fc0024013800a20fc008883d1036212c08883a901220c64071808f05ee0482002c81b1096005c01b8011107a0014013883f038e004c04581870816211c0008261107e044441d804507ca00aa002cacb149e26c451d80fb011a0df4229883f0ef201d449e881b1096004441e8a890536126c009855f002e05fc54f804d11b6021400784951866002c1988445139200045f18ba5108e20ec5b48107003601144928bb900a200345e086250d3a11b40418155000a0bbc043801f0895005e41d881b1096211c010883f0222004441e80130bda06e402d86a707ca018c03b4013907e206c008883d00ba212a008c81b109620fc423803700461a9c009838b002e210c00c8181030e062400e8043002200bc0cc87dd062e034a00ec00f102e20ec256871308fe1f5c325872b1022125c08c87f900d600e42ce84a50a62131c04d860d019d0066423881b00461a9c00988ab07ca212a00bc84b0752237a009c81b1096211c01186a7000220ec378883f022200dc0128017002606040c3818908160f940158018802700dc00b8263004a157c00784951866206c425884700461a9c000883b0de22ee4256850517c6293c4d88a3b01f602341be8453107e1de403a800b159624f419881110e262e94544801305362a7c463804d088a236c04280af00fa0074312809507ca018c03b8349138e0ce404c803312422f0421c869d08da020c0aa82ef010e112c44580590e2100ae0ff883f0742071c02382d500a50066395883b108e01ac00788170ff21a84256871308fe00b4018802b0b3a1a5429884c700ca026c0848828802f003c0128817108e1fe401186a1107612b441f81110e2611fc01b87d70c961cac4088497002e0604035859d098a14c404d80cf0c1a131c03282b7025e107a00bc9b106fa293c0468453001628ec07d883f0ef201d4565893d00aa2da4012855f001e1254619881b1096211c01186a7000220ec3788bb90a0a2f8c5d28a890536231c083807d0c4a004c54f804d11b6006c5e084390d3a11b404183e5002e018c0aa803d05de271c00c4013801e205c42387f9107612b4088871308fe02441fa8293037211e43fe88f310e2140c22887550026171a012c023108e206c41f811110860ea40e0809100be20ec256884b107e003c3958067041a009401d4023800220ec42384ad0e262402000c81b109620fc088883b006e010401180010e06013a000c83d038e024c0e1819f0e6a210c15080010e06016a015c5751076211c035800f102e1fe4256871308fe00c408c82870b3a00e42e7875509fa004c01540318b6a16e42d985b70061013e01b8041107e206c02788431096018401182a10002060441d84ad108e1c4c23f87f903ea01ac26384a50912206c425872b00ae1b84016843701262412030c83f1036010402788431076211c23f87130ff207d4088872b095a127401b802300de068404b803a80a301ec3cb807e809f20ec2568037004608444258111108e1c4c23f83a901220fd40b78097055a0aa40dc81b1061211e44798039009e0e2c02883aa809f20ec4238713001e114436587f9009d014633283db049d010640d884b107e044441d803700821c0c0284041907a071c04981c30082067c39a884305420004381805b9076211c389847f0ff212740fa894f00dd014641f881b00a2210c007881710221f5c395864b092e016c0c0805680b720fc40d8051108620ec2568111109609e400b83e500c601a202bc83b108e11fc24484ad0e26003c3fc806b0fc207d42ce84c70a621d5425284db025e0f62028c83b108e12b442581110e2611fc1d4809107ea06e4184847911e600e415688470752212c41d8713001e0d8c1f486cb08a2132c027c5750fca093200ec83b108e11fc5d2800f18661ce43fc8625003a1a7438f8419179a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800082008008000000040000000000000000080009000000810200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800082008008000000040000000000000000080009000000810200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800082008008000000040000000000000000080009000000810200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 59, 84, 87, 103, 174, 207, 219, 229, 235, 251] 0x800082008008000000040000000000000000080009000000810200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
