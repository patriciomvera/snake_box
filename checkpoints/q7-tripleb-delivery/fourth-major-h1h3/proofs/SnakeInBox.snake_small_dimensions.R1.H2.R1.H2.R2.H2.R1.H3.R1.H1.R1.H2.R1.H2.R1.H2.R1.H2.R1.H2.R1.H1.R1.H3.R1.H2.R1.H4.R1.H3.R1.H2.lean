import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1622bc568ab)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe35bf24e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x120810)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xba1540e815)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15a2744680d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8d6a236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x5)) (.fork (leaf 0x14227c4c821) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12b826)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd7da8248)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2b45288d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x109e0c264)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb0d5a2b2)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xe7dc838e)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae2644b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x108153) (leaf 0xd0d9a244)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22c454889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x1035ff3fc)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x14224447889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11e80c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2402803004003004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xf75e725a)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3946686d)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12681c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17a2d44e895)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x10e615428)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f636c698cb)) (.fork (leaf 0x15224444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe5dc4250)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x121892)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x130830)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be35c6785f)) (.fork (leaf 0x19e27c4888f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba13425845) (leaf 0xbdd742e6)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x5b036)) (.fork (leaf 0x1c22844e891) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12c8a8)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d81b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdbdb024a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2444688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb4d62234)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x12a824)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd45a1246)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x20230440841)) (.fork (leaf 0x1762b45588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x106605262)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a22c448889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11f80e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef25c)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de39c678af)) (.fork (leaf 0x1422744d895) (leaf 0x148689288))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe05b9370)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2ec4f89b)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x11161b268)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f637c6e8db)) (.fork (leaf 0x14624c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ba354668c5)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe45c124e)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2744a893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xff5f73ec)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be36c6789f)) (.fork (leaf 0x11718d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbbd702de)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x4e01c)) (.fork (leaf 0x1822844e899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xf15db256)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd9dac248)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10ae0e264)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15626c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb2d5e2ba)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1488e0))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xe9dcc252)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd259d338)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762bc568ab) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x10416f) (leaf 0x1318b2)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x16224446889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x11620c05803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf95eb25a)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23bc738af)) (.fork (leaf 0x17627c4d81b) (leaf 0x146685286))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdf5b736c)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1be35c4f897)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x110619268)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1922a444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1b235c6a8d3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e2844f897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe6dc638a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3a473867)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xced96242)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x15a29416825)) (.fork (leaf 0x1622a452889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1025fd3f8)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x7506a)) (.fork (leaf 0x15629c51883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xf55e3258)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3345688d)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x10d613424)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1121dd)) (.fork (leaf 0x15a2744888d) (leaf 0x139842))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb6d66234)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1c22844f89d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xeddd4254)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644b889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd5da4346)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xa213c2684b)) (.fork (leaf 0x1da2b45588d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x1328b4)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239462865)) (.fork (leaf 0x13625c49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc758723e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d452825) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xfc5f13e0)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x114a27)) (.fork (leaf 0x1422744a81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12789e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3945a8a5)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x1358ba)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23646a899)) (.fork (leaf 0x14622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1722dc5a8b3)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe3dc024e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x150870))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xfedf63ea)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb9d6c236)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf05d9256)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22e44c889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd8daa248)) (leaf 0x3783f0600bd1742b04e03c))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xda1ac32863)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 5 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb1d5c2b6)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1298a2)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x154878))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x103e003fe)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce39471863)) (.fork (leaf 0x1a224447889) (leaf 0x13c848))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf85e925a)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3345686d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdedb624c)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3545a895)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x1348b8)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15226444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ba36c668cb)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe65c5388)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1de3a473867)) (.fork (leaf 0x16a2744a815) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcdd94242)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a453889) (leaf 0x152874))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x101dfc260)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023846e8d9)) (.fork (leaf 0x15e27c4788b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x11d88a)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x72064)) (.fork (leaf 0x14e29451883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf45e1258)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62744d893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdc5b124a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x10ce12422)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2744688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb5d64234)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023f4768dd)) (.fork (leaf 0x14227c4e891) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xecdd2254)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13225c4a889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd55a3246)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0xda19426845)) (.fork (leaf 0x1762bc5588b) (leaf 0x185703604))) (.fork (.fork (leaf 0xf61d439853) (leaf 0x107607262)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12e25449883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc658523e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xfbdf025c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1422744d81d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe0dba372)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x17a2d4568a5)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x111e1c268)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63746d8cb)) (.fork (leaf 0x18628c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1be35c678c7)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ea3945a875)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x128820)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239c718a7)) (.fork (leaf 0x16a2744c895) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xffdf83ee)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15e2444788b) (leaf 0x125643274))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xbcd722e2)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x5602c)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf25dd256)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17627c4e89b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12589a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x133836)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1388c0))) (.fork (.fork (leaf 0x109147) (leaf 0x11a804)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10d1fb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xeadce252)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x123816)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2b45582b) (leaf 0x15587a))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x105e04262)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d239471865)) (.fork (leaf 0x16228448889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc4581300)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12e8ac)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144858))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdfdb836e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x14227c4e89b)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x110e1a268)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 13 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13623445883) (leaf 0x13783e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1be36c6b8d3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e27c4d897) (leaf 0x1478de))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xe75c738c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d239c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x122814)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x153876))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x102dfe3fa)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x202384688a1)) (.fork (leaf 0x19e2bc4780f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x2102202402803004)) (.fork (leaf 0x1c629c51883) (leaf 0x14c868))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12d82a)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x143856))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdd5b324a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be33c4f88f)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x10de14426)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1181dd)) (.fork (leaf 0x19a2b44888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f899) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xee5d53a8)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c72869)) (.fork (leaf 0x1722644a889) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x124818)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2c45688d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10960b264)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da39462865)) (.fork (leaf 0x1a625c49883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xc7d8830e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xfcdf23e2)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe2dbe24e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c578a7)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x104a07) (leaf 0x113e2026a)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235464859)) (.fork (leaf 0x12622c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17e2ec578ab)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe35bf37c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x120890)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xfedf625e)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2744680d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x85)) (.fork (leaf 0x1822844f891) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12b8a6)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b22844c889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd85a9248)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x20238440861)) (.fork (leaf 0x1da2b44682d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x109e0c416)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c23746d89d)) (.fork (leaf 0x13623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x107145) (leaf 0xb155b2b4)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x112a23)) (.fork (leaf 0x17e27c4781f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x129822)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ce38c63867)) (.fork (leaf 0x16e27c4c897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd159b244)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22e454889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x103e00260)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0x16224447889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3945686d)) (.fork (leaf 0x17627c4d88b) (leaf 0x145683504))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12689c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ba3544e895)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x134838)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1a233c668cb)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5250)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xcd593242)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1422741081d)) (.fork (leaf 0x15229c52889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1308b0)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x126645274))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x11d80a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x6a054)) (.fork (leaf 0x14227448821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xf3de0258)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239454869)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xdbdb035e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x10ce12266)) (leaf 0x1b235c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb5563234)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023f47d8dd)) (.fork (leaf 0x14227c4e899) (leaf 0x149862))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12a8a4)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd4da2246)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xba15426845)) (.fork (leaf 0x1762bc558a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xee1d439853) (leaf 0x106e06262)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ca38c62865)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11f88e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xfb5ef3dc)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de39c6786f)) (.fork (leaf 0x17a2844e89b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe0dba24c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f636c5d89b)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x11161b434)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63746d8d3)) (.fork (leaf 0x18624c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe45c1380)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xffdf825e)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13e2444788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xbc5712e0)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x4f01e)) (.fork (leaf 0x1c22844e899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf1ddc256)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a472869)) (.fork (leaf 0x13e2744d88b) (leaf 0x142854))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12581a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf61cc35863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 14 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1962ac45883) (leaf 0x138840))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xb355f2bc)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xea5cd252)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2b45588b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x108a0f) (leaf 0x105603262)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10d1e3)) (.fork (leaf 0x1a224446889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12e82c)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b627c4d81b) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdfdb824c)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee35c5b897)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x110619430)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x11e23445883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ba36c6a8d3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14785e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xe75c7250)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d239c63867)) (.fork (leaf 0x111195) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xcf597242)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xee19c1b827)) (.fork (leaf 0x1722a452889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x102dfe260)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023846c8a1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x128649276))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xc05792f0)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x79072)) (.fork (leaf 0x16629c51883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xf5de4258)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x17e2bc4f88f)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x10de14266)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1141dd)) (.fork (leaf 0x19a2744888d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11b806)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x14227c4e821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xee5d5254)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644b889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd65a5348)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b45288d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x108e0a264)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3b472865)) (.fork (leaf 0x16625c49883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc758730c)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xfcdf225c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe25bd24e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x17e2dc578a7)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x102a03) (leaf 0x11361f26a)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b23544c859)) (.fork (leaf 0x18622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x17e2ec5b8b3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2744681d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xe3dc037e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2744a893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xff5f725e)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x11318d) (leaf 0x13a844))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba56d236)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x87)) (.fork (leaf 0x14227c48821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xf0dda256)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d239c64869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd95ab248)) (leaf 0x10e1bd))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10a60d418)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19623c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb255d2b8)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148860))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xe95cb252)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd1d9c336)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x131832)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce38c51863)) (.fork (leaf 0x14224446889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf8dea25a)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdf5b724c)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17e2dc4f897)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x10fe18268)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19226444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1be36c678cb)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4d897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc6250)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xce595242)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xda19416825)) (.fork (leaf 0x1722a453889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1025fd260)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023846e8d1)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x73066)) (.fork (leaf 0x1c629451883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xf4de2258)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdc5b1360)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x10d613266)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(finish h)⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19a2b44688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb6565234)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f89d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xed5d3254)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd5da4246)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xea1942a845)) (.fork (leaf 0x1762bc5582b) (leaf 0x15687c))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x132834)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a625449883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc6d8623e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x19222424809)) (.fork (leaf 0x16a2b452825) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744a88d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12781e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da394568a5)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x111e1c436)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13224444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c678c7)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14685c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1288a0)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c71867)) (.fork (leaf 0x1aa2744c895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x121812)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e2bc53827) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1005f93f0)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be35c6789f)) (.fork (leaf 0x15e27c4888f) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xbd5732e4)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5a034)) (.fork (leaf 0x1822844e891) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12c828)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a472869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdb5af24a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023e440879)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15a2444688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb4561234)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x10ea1b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xeb5cf252)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x123896)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762b4558a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x105e04406)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da39471865)) (.fork (leaf 0x1a228448889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xc4d82302)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x18620c21803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfadee25c)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe05b924c)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ba36c4e89b)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x110e1a432)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15623445883) (leaf 0x1378be))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1d239c728e3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1be2fc4f897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe7dc8250)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de39c71867)) (.fork (leaf 0x16e2644b893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x103153) (leaf 0x122894)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722c454889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1035ff260)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x12223c46889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x610a212422843084)) (.fork (leaf 0x1c62cc51883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x12d8aa)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da394668ad)) (.fork (leaf 0x17627c4d893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de33c5788f)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x10e615266)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f899) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xeedd63aa)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x124898)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2c45688d) (leaf 0x15787e))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10960b414)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc8589310)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14585a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe2dbe37a)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c5b8a7)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x113e2043e)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e567928b449e473c8c5974f939e462cb27c8cf2316553e3e7918b289f1b3c8c5934f8b9e922c7a7c4cf31158d3e1e7988ac49f0b3cc45614f839e622b027c0cf3d15493cde79b8a949eff3cdc5494f399e722a1a796cf3915093d0e53b8f431e5a29a27becf4314c93dee4a1870a9ef3250c24c4f77928611127bac94504553dce4a082209ee325140914f6f9282043a7b6c94102193dae4a2807e9ed325040394f67843e1c244aa4f65902a285c40c4f63847e0dba7b0c84110253d7e2fd89df0bf13d764a4803d016d3d6e1cc83a512ae3d662c185f89eaf17fc2b785cc9eab150c2a289669ea73c2424587a708fd3d4661c8f0d18753d3e598857716653d3603580689bf3098c6fc826a9e9725342e689d50b9539ae54e8a9f1e5312544a74f2396463c2c5924f2596822d0c799c58f0b22254409089569e5f2cc44cc8b329e572d745af8f27828616b44a64f35969e3c4c5a84f47961e2c34570899315c53d0657b80c515f13d267a48b0915ee2be479d8f491e7e3cc45848f41156e2b1c56c8f491e623cf45848f4116162bbc5788ae115c62b545628f4715693cee565899115993d0657c8af7155a261c5574f499e923d047988ac91e7e2aec79d8aab1e6e2a6c79a8f271e563cbc7998f251e4637546e98a2a9e473c8c51c4f259e4a291a799cf3314a13cbe7978a5e9e573cac5374f279e4e29fa79acf3515193d067988f3f1e7a3cdc79c8add15be2b2c5668ac7156e2ae45568aaf154e2a545438f411e5a3ca45338a6914c6295c7358a549e8329dc5388a7301923d027a4cf311e7e3cf45798af515c22b8c7a28ad9158e2ae47a3caa5153a260c54f4f4595c62b84565898d15993d0e7a18a531e0e29527a1cf2914ad3d0628d894a9e632af47888abe9e7f3cf479d8aa89e7b3cf479f8f311e5a3ca453c8a7b14e6299c5348a6314ae39a452a4f3f9e722a2279ecf37152d3cee79d8f391e6a2a2a79dcf3715313ce65408f0f15053cde5478f0915213cd67938f3114f93c9e7958f2714d93cae7978f2b14b93cbe7998f2f149d3cce7998f351ba637445144f359e4628da799cf2514893cc67938f2d14d53c9e7958f2714b53cae7978f2b14993cbe7978f311ba2373c5134f319e4628d2797cf2514853cb67938f2914b13c9e7958f2714953cae7958f2d1b9e37345124f2d9e4628ca795cf2514813ca67938a491e523cac6e58dc914413cae7918a2e9e533c9451e4f279e4e3ca46e68dcb14453ca67918a309e4f28fc792c94514753c8e4a08a2c9e4300244e9800a9e3f00244e8800a9e3b00244e7800a9e3700244e6800a9e3300244e1800a9e2f00244d8800a9e2b00144bb80069e2700144ba80069e2300144b980069e1f00144b880069e1b00044b780029e1700044b680029e1300044b580029e0f00044b480029e0b251c4a189629e0725144a089609e03250c4a3895e9dff25044a2895c9dfb24f40054efb9276002a77cc93900153bde49a800a9deb24cc0054ef39262002a778c8fd00153bbe47d800a9ddb21740054eeb90b6002a774c85900153b9e42b800a9dcb21540054ee38e6a001a770c733000d3b7e39880069dbb1cbc0034edb8e5a001a76cc72b000d3b5e39480069dab1c9c0034ed38e4a001a768c723000d3b3e37880029d9b1bbc0014ecb8dd6002a764c6e900153b1e2d180069d8b16840034ec38b3e001a760c59d000d3afe2cd80069d7b16640034ebb8b2e001a75cc595000d3ade2c980069d6b157c0014eb38aba000a758c55b00053abe2ac80029d5b155c0014eab8aaa000a754c4c5000d3a9e26180069d4b13040034ea3897e001a750c4bd000d3a7e25d80069d3b12e40034e9b896e001a74cc4b5000d3a5e23e80029d2b11ec0014e9388f2000a748c47700053a3e23a80029d1b11c40034e8b88de001a744c46d000d3a1e23580069d0b11a40034e8388ce001a740c465000d39fe23180069cfb11840034e7b88be001a73cc42b000539de21480029ceb109c0014e73884a000a738c423000539be21080029cdb107c0014e6b883a000a734c41b0005399e00384190009399600384170009398e00384150009398600384130009397e003841100093976003840f0009396e001840d00013966001840b0001395e00184090001395600184070001394e00184050001394600184030001393e20080089c9b0fb40044e4b87d60022724c3af0011391e1d680089c8b0b6c0044e4385b20022720c239000938fe11b80049c7b08d40024e3b8466001271cc231000938de11780049c6b08240004e33840e0002718c205000138be10180009c5b08040044e2b82620012714c12f0009389e09680049c4b04ac0024e2382520012710c1270009387e07f80009c3b03f40004e1b81f6000270cc08f0009385e04680049c2b022c0024e1381120012708c0870009383e04280049c1b020c0024e0b80ce0002704c0650001381e03180009c0b01840004e0380be0002700c05d000137fe02d80009bfb01640004dfb80aa00126fcc053000937de02880049beb013c0024df3805200026f8c027000137be0028025000d37b60028023000d37ae0028021000d37a6002801f000d379e002801d000d3796002801b000d378e00080170005378600080150005377e00080130005377600080110005376e000800f00053766000800d0005) (ReplayFast.packedGroup 6 0x451e7c28ad0a28b3e147c38ad69f0b3e148a291471e6e3ce48a18f42a28f39ac5515145a2562aca8a1ca7108ba29ca8a0cc2b1e2e30b289fcc651e2a319a89ecc730e8e31d289ccd1d108e346a89dd13b227225546ba88e31aed44ee4a68d75071e35da89ccd75217e35da877c95b1b2e43bc6ca4f819b6e3c7c6dc51379b7e3c846e04f899f0e2b6c7c4912b1e7e2ada7c3cf87226e39ac7c05137a2562ad2735ca9d129e2a7c7359011129144d662b872118b144ce0d08950a263255416f900ea25f15d431c512d92a21634369865ea2572ab480e8aaea2532c3458785530a9a3c12893cca3196a32dc6548cab193a26fc64a51258866142a891cf0522433c44781511f8e8a40da88ec4390b9d446e2c185f6a23319a43338ff4a22f1e5c4b351158eea1dfc228910f1e0a1e3c4b3510f8f1a443a889c63f129d44462ba863ea21f1e4c782510d92aa3b8476c8882a217132c219842ca2133ccc80e86530341441e6ae83471abd44162fa90fb1d1a3c12881c955110a282c4435101a1f219e481750ff8f8a254a87ec637129d43ee2f88eb90be943e633e86811fe943de14a828f1e0543d636e85870be143ce5f18be50d0a253a7b8c951034e06847108f70a1e306ac4a84f6392b20e647b150ef87a6438c4aa50ed8786256a875c94b09ce43a636b8524a1cf25340a0838302c543962e4894ca1c724344a750e1929614a474d90df8a6a3c1271fc26b1bf2255418a830f1c7e389c78150dd86ea0dfc4b250db8e3e1fa286cc5111291435e08e81a0a1ab0d041a18f02a1a7026404d8efea1a30c0417f8efea19f254c3e58a0b0f993a6e4a585291d361492866c7c712a5432e4408954a0471fa481187dea193153c2a88966a18f22ec45b88b511723c142a4854b12cd43166ae88bd1abd430e40188071e09430640d89f3103942fe1be8958a17b092c1b550bb92b20db44de83669ef7254c7de87c71ece3dea85cc1f7026a3ffa85bc3b9076a072a85ac0d51e0a3c547e350b38c32185c4b350b18e7e3c02857c5891e0142b6338866f12cd42ae3fe87fb1e0942a65cb8baca14f169c80150a58fd227a43f150a381a6252a850c95905e60e64848509f8f9e254a748c4ab1d223ff2810c71f11e24082831c2e120c542764ac82f30736424284dc7e913d61f9a84cc8ab141e22ba755ceaf1d55425e4a581f701a942562b58560a12725641b289c506d13d6e1d18f5aa1230d944ac4f1b9b0a3c6c6c3508f93520732846c94b03e20352811ce9f2045422e17383c6a1130a6c843c73b103542166ae8d5f118e23247825083929607f406a508181aa252a83fcf050e021f3a83ec8451ff941ee1708954a0f3252c4c280cea06b40d44ac501da03a12c44a55077998e336283acd271e3234a2835cda120d541ce4e083c4a0e319844a8506f85ce0efa836c9570e363b348304f1d9e3a36aa835cf1d1b5141468288952a0d322dc45a8966a0cf133c28650658dba1b5c372903912a1418e1e883c6a0c322b44ab505f8a56276c296505d92a2066c4a786670cc1416682c894ca0b7132423f50599d8a3b042e250578ae23c1282ac7130fcd414e3128560a08b24748225051856a26dc15b50259d464092827c5a90d9618042fc504d8c0218144b3504b9aba0d146af504991ee0d92823c77f13be1df278ecda51e3a369a820d041129541162c68656a0873aec78250418a4a27b4293502da05a252281fc019010140f62c38f00a07721043f35039831e072a755ceab0b8d40de2678849102d40d646f88e512aa0b9c1b350339d4a3afc78250318be228042f9502f8f0a1e1c4b3502d8a1627b4284502b9d4e3c12814c94d0b8e28042e250278e321dd2812cedb1e09408e7718f04a0431ddc5098774a02f252435790169fc33f844a9501f91de259a80ec07d0966254280dc2e712b540661e0895aa02f252441784db0a154056120823d1dfd404e7828ff50e261df2808c071092e254a807c955061e0c5471383411e053f661228fd8a01b0e6c1ce85f0a017253421e86030b9d40263ef8ed50fc9401e08f8332a00b184430b8fdea00716242f850018e3a1f7a7ffc1d5135a073a7fec7e714221f927fdc6771fe93fe635986bb12cd3fde3bc8a0f0ef93fd63c487831e093fce1fa819702a6072a767cecf1e02219c431895b12aa0f441df4ff18a1e25227f7c2f31fdb0f8c1de4feb907e210c4b34fe987ce24844a84fe7924e3f927efc7ef1fbd3f96413881f12cd3f8e4ab89110e2e230c4544fe19f7a1f2c7efc7f31e093f7628989489fb717d47e7895705e60e741b74fb99f6e3ee47ecc2431dfd3f5e03686389fab25441f18fd380f606827e8c48d09223ed44a94fcf8bf627f42fa4fcd87c60f9432e4fcb85e6255c173830312aa242c7e14fc992a2256c1de8e0503413f1e06c80db1e053f1648783c49f871c1445c88829f831e7c3d08f009f7f25440d5899b034d3ef64a987c71db61f2a7ddc3d50c713ee64a48fb705963bfc10782629f6f2524165806b016d3ed64a482cb00e202da7d9c299052e3bfa7b0c79d1ec13ec63ce88189f5f0a141458f029f5b371c6eb4f519ea231127d5cf5118853ea67a88c409f4f3d4461f4fa59ea230f279acf3516b53e8e79a8b589f433cd45ab4f9f9e6a2d527cecf3516a53c967928b4c9f373c945a54f999e4a2d227cbcf25168d)) (q (ReplayFast.packedGroup 6 0x362a7becf7d1b0244ec6bc4f7d9e363622796cf2d22723492796d0751a613dfe7bf91391a453dfe83a8d2e9cd739ac89c8d1e9cd741d46954f8f9f1e39ac89a8c629cd744fc6384f8fa27a31fa7cbcf971f1e44d46304f8fa27e31ba7cbd13d18f93e667cc8f97226a317a7cbd13f18d93e6689e8c7a9f433e847cc913518b93e6689f8c6a9f4344f463c4f519ea23e848b58c289f43450461b4fab9f563e848b58c269f43450461a4fa99f523e848b58c249f4345046194fa79f4e3e848b58c229f4345046184f9f9f3e3e847c88b391f313e7e7958b64a25744ac7cf8f971f1e2cda895cf2b16c53e0e7c1912b1cd63dfc7968f7d2285499e2bc894ea4cb110401e8948a4c70be44ab82ed10ca2552930cd7d22be35fa88bcd111a1e445c68782cd1a21445e4158952a22b1994334866b0cce445438a8f0508a21de48879116a16b12bc4a5901d094e42d2765c94b0da214a476585f2a4bf0f8c1f390db12ad3d76704882b1c0220a47ae525d9e16052408c8100a4b73c343a1871b0de549660a08f8aa4af3c24242847ea23717fc88d52559e160b940828100a23b2534301911ca18f3c24048807b00d1422e4ad83d12115442e783910aa12b3c2c84a50c9916a22dc86490c6a0b73c2482d505d831e41727abcf571299494e4a8832b065e06827f7cfef12b549463068187161e2c342a0853b22de03bc4a45155a2aa25627a9c4ed0c4e3d4a927c9490a1a278c7ee524d929e19044f2863ea497256c1e389ad07813aae755894ca0f341e48515249878a256a923c3bd12b549161e3895aa4870ccc4ab52418cbe254291fc65b12a148f631e894ea47718ec4a752398c82253a91bc65d12a148d632c89509e2f3c5c37652338b9e2532918c2b112a548be78686f2a45b220c4aa522b9152255a914c8b112ad489e4558956a44b3c5439b5223914e255a910c8af12ad3c7e78f83fea43f02ec4a4521d8a16252290dc509129148662868948a42f3c4426352158f9a254a909c7c912a53dae80e8f6aa4233c34105520f8f96254a906cf0f08e5482e78c885ea4130c3c4aa52079e160402902c2af12a5480e1598952a4030ad44a951ff8572254a8fecf1905b947ee15b8952a3f33c4c2d251f79e1201a28fac0b5129147ce05f8948a3e302dc4a451ef817225228f6c0bd129147ae783802aa3d33c5411d51e7862a25528f2c31312a9478e1888954a3c30cec4ab51df8672255a8eec33712ad476e0b1894ca3b33c3c02b51d782ca25328eac1671299474e1b68958a3a30d9c4ac51cf86d625628e6c36912b1472e7858560a39306944a851c7834e25428e2c1a312a1470e0d48950a3830dbc4ac51bf910a25528dec88712a946ee2e5894ca37317144a651b78b9a25328dac5c7129946ce4448954a3633c7c49b4f219e4224fa8d7c639129d46b643f8954a35703344a551a98196252a8d3c3bf12b54696295894aa3473c2423f519f8a5e252a8d0c5251295451e296894a9e77149c4a551818a52252a7c8cf9123022c5c58c8b0f161a3d1c79d9181162e3d1c5868b0f163214ec4a58af915fa2b9c8a38acb01462b3279dc94901c2252c57b8afd15ce451c79bcacb09d62b328c0d1811e6e2be457b8f3b1e6e2bdc8d09181233e451c5748acf1f0644ac7358f7f1e5a450c7be8a6112fa298a8d0cf3715ee46044a48ae315ce467c8a34f3b95c22b9c79d9146a33f2b2c04b8acca33b33b48558ceea33705844a651999052136c7b25197848e092477f519592921aac2498ff0a327186c7ef51919026285440c516192b20db41b5892922c1463e5c8860717254636424873b0ef9462e1758efea31303444a54f598bfe3d628c3cfcf21f6180c78251858ffe20144b35143a28629d279bcf37160143be8778d9aa30743bc6cc51819e6e2c0a735ce6b154144ae8958ab09bf700e46fd8264a2ff253c248917d929e19a431e517b99520a34655517997c619b45f2517792b20dec8af82df06d945d64a786670ade19028b9cced0fea33ba71cc2631c7209928b8c6d7089e17ea8b7c60f03123c148b6cf151e0545ae60f8f43183945a65f88bf317c62f945eb89af179d459e654878b1955459632b8950a2c7252405b8989016945863a38812a2bf23cc1ce8956a2bb047c19c515b84d625ec133515992b20bdc8abc39b22ab0db44dd8364a2a71fc43f68966a2a31e8c7f6cfed12b5453e2498497229b252405f897b0175452e4aa821b07a20c3a8a4c3a302720dc27a1c1f503f62544370894a9f1707740e64f4183ba07347a2c199032e3bfa798c4af0a493cfe2c685f09e7b0afc3fa89529e9325541738379061d3e1e19a89569f133c1c2164f23929e19044fc863c9c6b15b431c4e1f9c3e38d477f4f2592a21614333865a9e6b1e9c3d28f009e5f205c50d8812a28b45147978f351e4a3e4c59f8f231f123e1c7a48f3d1e7e3cc458f8b0d16422b2c7a28f41159a2b2c5878b0d153a2a7c05284f112913d065528ab91e822b345658b0f161a2ab455780c30a2e252a7a0cac7156a2b1456d8aef1e822c127c3cf8715aa3e2c7a38aea9f133e2c7a38f8915de2c1c7a48b209e5f3cac5b4514596fa2dec8a28b6b1e5e2db28a2cf9316763e6c7d18f399e562d9a7c9cf931e723cdc58391451f122bc279ccb1d1e6e2c0457b8af916362c3c4ca8b0c9e6f45145768aeb1e8a) (q (ReplayFast.packedGroup 6 0x1fa476f877ea7674eac7ef87e4a76307c481c53af9fea3c149d6c7130efd4eae4f584a726ed4ea68da8e85236d4e9e4fa90e4a74b351c9d1cd551ac53cf679e8f02a74349cc89c8f1d23063e8c8358f90a73f15d48dc539d867a25929cdc1dd21714e660c7895126da27ac82e53978cd23c129cac669242d4e4e0f8894aa723169c2d58f00a71f2f045eb538da37246ec0f18f271ffd4ba69748958a717122c8d1538992b20e6c9ac53878aea46b29c2cee30fcd4e0e22d9020a703252c25787e5201240ac8d2537f8cd248da9bec4910fa14dee2b791aea6f319a42539236a6eb252c4279374a6ef3f7c78287130fd14dd64a584af08b646829b9c48723454dc60e5899d03a14dbe2188f88a6db25442c0866724814dae8cf89e9230141fe4a98fe11fbe124483f5369887614d486c536792b205049b2c95906f642ea9b1c94b0a6612948d2505d831e41744a8536192a61c1c48590cca6a74d4c4ac535f8956468a9aec949106610fc9adc94909261ae490e535992b205348485357889e17d47449180a6ab122c91d5353829a0e8c848535183b607ac0e8505d8b0241729a7c9510b1a12bc48e9164a69b1abc994534b9e0a3b8476c91aca1c7243c8718952a6933a2c7439218a68f46bc7509112a68b1e643ca8966a6872524299848d1fe14bfe4aa92ef25fd4d064aa8383129a15d447191bca5eb4bd44a8533fa2be473299ecf67043a254a99dc823106241a299cd15f07461dd299bc6ff24b54cd64aa91bd25de3a0c74491b8a6670e0c01d8262a6633c0498e8f88a65f1614920532d82f6448a995c6a9265316a43525327a2be0e643ba53258e0a46b2991c0f901ee2592990c4a30a6614c298fc8f11e7d4c762da85b31e014c6e2db91d0a63304f477f5317929243249778439249d4c564aa896720d2235c8df531391d618142fa53118d9a1b6c834530f9d36460474592eea13342644ab530d8eea1de47699104a61716c42d78f00a61310dc7c453078236481a982c265136a09a2967c9530916242c96750958b5e4252967c9530e0e4b3a981c949091e14cc7f853019e0a3fd438a877ea5ff25548d991bd0e064bf62b98f049dbb46f476e90ca9ef315cc91d52ed92a64bb47bc52fb90c2218c78052f98df648ba97bc953092248f4754920ea5eb128c33492f3a0e227fc91b52f18df2496a975c86125d54bbe45c88bb1e094bb60388f299e522522975c6fd24b54ba68e889a12381462e174918aa5cf083c9085063a0c6256a972c6a5031e1b544a852e3832a064c77f52e180664b6a96fc119240d4b760bd817f1e054b6e10d838b04c54b660f781dd026a075a871d0e307b2255296bc031029e47aa96ac4df23454b4e38c922ea5a320ac1668952a59f254c41290cca59b0de44ac82df1ec547ce4a491f3130247ba965c379047e473a964c06f243d39ae69b8d131cd54b1e6788d00a58b333c67152c3999e337a960ccad19814afe89e8c98a57b321464c513f990a327a8a0d141227d4aee5f48bfca5732fa460152b7a2862f4a934cbbd17a549c65de8bd89f1b3e345d64f2b9e562e227d2cb7117113e867958b829f4f2dc45c1516ba26a45ac6575135a27a44d464d513da27a3e9c7d08fa5189d44f689e8c869f4f49bc7d39271182949be936926f17fd49b6935926d17d549ae8a1926b17a9450e8a19269177d450e7c69143175d3e367ca8f8d17313e567958f9517093d367848ddf1f663d32795cf9d1e562dca95acddb1bb23c1c02490150055448e14a87910f360a3c891516f8c1a061c8b750538b66218c78585890ada414a959c6e708914ac647c8446a55f248c24d52ad925e1c32955c92f0d8d43be16b822c9f030eac111513b87fa0ea27c2c3fb03693e4e7c98f84a2573e4c57e912b22762c527cecf931f3a3e0457f4f1b9e3643ba93acf1b24e949ce9399274a553356c6b452a79ab235a2952cd5b1acd4a8e6ac8d66a54334f46a6529f9a7a352a94ecd0b1e594a6e6758cfca53333a467e529799d633ea94acce919f54a4e6638cdaa523332466c528f994a32e2946cca719714a2e6528cbaa513329c65d52879f1e32427a8cc091ea14a166058f50a5072f845fa528197be2fd293fcbe117ed49f65da8bc8a28b45145d2527ba28a2e8a7c2cafd1f393e4e7c98f8515a53e4e5678ae89f5b36bc7d64f919b5a3eb27cdcdaf1b653e8e6d68db2a4f349e45c64f39a4f22e2a8a2d279228a2e3a7cfcf9f16e949e693c8f391f463e6c7c88f93167949e67cf8b78a4ef3e7c5bb4fad9b623eb278ecda31e3943be6c990eea4eb364487751839b1e460a78dcd731e3549ce6b88f1a9efb35bc7be51399ada3df2796cd191e593dfe68b8f7ea0eb345483a91391a4141d683a8d2ca2d7325c89ad13d19053e3e62a8f8e9f2f314c7cb4f9998a23e6289fcc4d1f4144f67d2913d227e312c89a8c5aa27f44fc634513da27a31da7a8cc1b1ea13eae60c8faa9f53305c7d4514198263e9a7d2d2711f4a4504608916b184145068a08c2ea4e32fec937cbe724db2f44935cbbb24d32eac8a1cb951f1b2e047cacf2b16dd3e76589912a9e5744ec7958f9d1f2a2cd45888f8c9e573cac5b0513b95f63e065678ae49f07298c7c1513794c23e0a7d6cfad226e3e046de5137a26e37127d6cfad22763e046dd513ba26e370a78dcf1b1b0644ec6bd4f1b9e36) (ReplayFast.packedGroup 6 0x3c129afc4e126bd520ea41819112a138468f88e1123dd50863689420aa032e445c9818703123c0a86fc53321bd53fe8cd8e2523b553f64a5918113ce451aa7dc73b105e205aa7ccf330b1a3e1aa7bc45b230153d606e80df12c953ce7208f029eff25341bc89550aea238c8da53e38dae4caa94fc8e3047e4732837c95b07a241ba94ec033027e466a89bcf931f3a51d457b4f8d84c226ec1344fa19092139c40954159e263c129cad3951e095076475878727d149864a9945b24254e869d0926128394e864aa92611aae4aa4a5293a09f073e0c5bf8949282a2b8c7d090a928f63e3288bd261222e44dc651928920ee4a5494e929f27c6351c69d8f7f1a0e33dc6728cd5224e3312a78d26127c553be93093a0a27b445c94e4e6ba26e445c7355075a22e41d293bcf8324ed45069e09140a90f3e0c9e09487227a327a7ccd3c11f3149b67c1948724da300a7cbd3c11f2d4a1e9e092869e733e0c79c4f9f9f063e7a795d4871f063caa93ccf8324f144d67c193c1290e44d295fd4871f064f0495f52b79f06521c95b526b9f06521c935516ba90e3e0c9e0916b198153b6a438f831f4149be7c1948724dd53aea438f8324da2ff2a74cf83290e3e327cacf83290e3e527cecf83290e3e727c9cf83290e3e4a8a1cf83290e450c5ec527da4f649f2939d26124e53c6e9308f1aa4eb498493a4f7da4c23df289cd26122714a8689b92a0a9cf44dc94f54e5a22e3dfa796d1171a1a3cb2a71d1371a71538689b8d3aa9bf134c26b8f00a9bb047490354db828e052c77f54d9823e470aa6bc2df12ad53560a981551dfd534e8e789a3238153468b48bb7178143864a58e61089e4382a5ec94d223a10e430194bca99f1a0c33f8f04a99b253c30e94cb8cd23c8aa64c9571e0a4bbc38a9060a98f25340ee8141233553164799090a98747b44bc921ea983484c504920ea97f253491994bd93ee4392a5dcca9224632aaa5cc9590746053c848545d90525172a5bc45b11e21dd2a5ac28b006e09a2808d011129d52ce25387e2a963253c248868121f952be587853b161952b607680eb21b952ae36b85faa9530534a53c1ef03a552966b18d65218a35446a954a3929a10cca50c6b92369527e6ae94771abd52760f8809503a1526e6ae8d5f1196233c7f55499a90e3e0c7ca918f2151525e1c18141292b47444e391cca9274b4440d5491850e0a244b2548f889610bc7c4548d92b20e0c09c91cea91748d45029164a28b1ce439e8f00a907188c4a75489917a0d344ab527b9f0649eca448b7f1e9e520c8a254899e7245127a7d40d16d544de4ac8d3324c634d27c1cb311f062cc459991371e9e253a89bc10b12993e0e4aa9267166549869308958a90f521c7c19265226d521e4a69137007e3e0aa42cdb51f59520e7cf9278a903138425491a2a7cf02540fb93e6a8ff0504a3ec39906e14c262728455261151ee8c78b6ca8f3078ca0b91aea8ef234c4688f04a73702549cd5475961e03845865473808e21244a5547189c21394780546f9dbe3b4c3f05379a6f22542a36c04928cd51ae4909244a8d33b7c76987e8a8cf00bc8f55465a34a39f48d053859dae4e12a31c9490a6a3a1c86c5369929214d421d936928c3278490c537f92a2128c9bf545f8a6e14e44b35369a6d225227b3c9531ece517624990cca8b7278c84f54599dbe3b649095457a8a227847bc545592963c1422890e0a8a70e6c1b8505b8952416a7bcc94f0cce3de2a28c94f0cce15cc889544f8e3e22caa26c8e12891512e4a688df0aea40a2a24d0bf12a9511e1099442a88b04fc4a64ebfa35e3afc91e537b929e1ae49bd5443844e4842a20c2cd106a254aa1fc03323d550f67458e87243550ee4a584af208150e629f853d12cd50de0ee8141039d50d64ac814128670dec8e8543183ee252aa17c5ff0b023d7aa16d15f0ef150ae2578662a85325342ff856f1eae2764919542786e625929ddc1ef277550962ff8f04a8471f7c9da87e91d3e3c12a10c6010be9507e25787dea83b355c95493a12837358c6b2904b1a9e354aa0ccbe30ce62f92895c94f0cd212447a3c94f247627d491e4f939f263d1c895541783ba4f444a75415a26e00f47c1541399123272a08cb910c2a2e4aa07cd5d11a6357a6fad21f1bea47c2a06cb9103062e4aa05c4531e094f869f08950a8133f7c8528ffd0e2e129478254078b06488476285f8a80b116c427930d28071fcc25287e4a803350c6a953ff9f463e429eacf3f0b1a4f529fecb910c1e2e4a9fdcbb917814fe64a885810bf23b0c83853f792a216049208ec30bf14fd65f1867517c9430e67690c319dd4fce74f8e99241d3a867548ea1241d4fc691b8ebb22c94fbe84f8ea321994fb60c5818d1dfd4fae0f681cea7d31de4506877aa7cf077409a81cea7cb2e443068b92a7c7255c6a8904b254635546b193a0a7c3129c3f28ea9246d4e7619f939ca7bf1fa474f87dea7bb2f8c33f8be4a7b707840ed8964a7b33f1c8f753d78ac6472a9eace7f0bf14f1e33293c6a7a7116c4a5532f92a2199c99753d18aea25329e7c1dd129a078c888894ea79b404424991f0a7972c3c58680ef01ea3c0a9e4cec122254f1e3358966a78b33549e1cce519ed4f06623933d18914efe7848efea77b07dc9ddc14d03954ee61cc91c0a76f08a4908538d929a4e9c9c653b58e26)))) (q (q (ReplayFast.packedGroup 6 0x2dfc7d3560f9e8607c49e985f4a11f423c0e7560d92a620ac907560b92323c82b04d17f2c0f3afc782560588b657eab01c94d0bfe15c48db56018e0a4982affcfdf1e0a1c5c3f455fd9d4e486aafcd5f9129157ee36e8f3eabf3123c29990d8a877252c427943aa4ff07344c781d2a5074a0c93f8be317ca2f6c5e789af17993e3ead383d124953e660c7949ca14f23c4853530f92962bdc79b8f92a65b3a2c7409146a64b255430286010b7617fc7f28f05119a4c92933c575129a499c2b9932d23ad4c464a59311261d53864aa906912ce240491650bfa17e25526fbc95523ca47548cd8df721a93cb679694e0a9cf3cb4a734fa99f523e6279ccf39173d4a8693c8ba0a9c3538495053c1a9c2352283ad07519e234127cbcf9727823e3c64955f79f2e323aa71cf97191941d683a94e2a9cb3424a7255f5a2be2562af9c0a309a2252aaf8c92107d22542af7c0a309d6252aaf6d5ed129e1b040f48948abdb253435e894eabd7028c274894aa697253c4aa894d0aea238c9a391b722263a34761934aab63397cad855898e225622af4c94901b655048f65407a80e255a9ccd48327314bde97b894ea6bf1e74245935eaa7754ec4ac4f7f87063dfa984c5ab2611579e0ee81e3282e46da870ce5f21c151b6049946ca9af256447b88f129ae4702a4bd49712b157960ee81e3282e46d2a2bd457129d511e1719446a88b1aac36086b9288a073a99bc861266d4d061bc9340a5ab189c24592d4a5e31e9497852cba596256296bc24525ad45764ab83e322b93f0e7e189549e9b37647a65443848e510aa33c04728cd557617d955caa931eb49af54158f2243dc3cd9414a20f35746af91072a914c1e17b9306a98353044a954d3a9a62562af1c6210906127c8d1545b9db2254c76f945b28b1578631285690b5e472aaefc627093a120c96a52eb8f4a4baa966d2cd12b15776a418f270d2e072a7b9d33d1ee53da68088f689f4b49dc7d255db9052133c40c52c9a5922522aafc6212abd56aead58950abb33d0c0f8948ba9162542a26c94d087e40a446f944d12aa462c85d55d785ea0bdc77f55d5813e47da86dd1c71f7e255c48f90daaba7256c86891a6aba3414c4a755cf92b60fd48d355cda1a24842ae5c569235d57261798956ab8f206c86081cf09ba02744a455c592b23f64ae1c37923a1510e17a9442ab83341ca7255bf88b617c2ad8d5b112a956f63d084ab1ff956ee0a595b9809647aaadbc09501463ec44a455b58da64c32ad9c459261956c69778573245956be2b691caa44f255c45c8717244d56b630185f6ab5707c47df55a3923a568c4ab53d78af64f5a85fd1e323ce542485f91b4ab5347b44c591f4ab4f0bbc1788efeaaef253cabb91aeab4b253c35e85752aee51e2ad1c92124960b844ad555f8916557a7d8c8291f61568604f80a11dfd44f689e94e6ab1732046445467812604dca335587ab0e562c4b2559f9f2a53a4854940d16fd5296a52917312a546264a5918912fe4202acec7430e8a564aacdccf32b33538c6819074ab2f232c6af559592923fc44ea90d8a84b180ca12519397222e4ca089192ab2718ac3148f00ab233b1478254a599da0b1467754859bda37ac5878b0d2796038c4a494af12954aa64aa8d3f1a86355c95492731e3a52148359183294a44e2ac7c7af10824642ac6d04b210a255aac5cca9052632aaac4d2fb0dee48baac3ccab052232a2735cca9137e32aa963d2c71cd556163d78812ab0724744ab50b18e8242c2ac0c84908b61de29d6c841275955fe4a58849234155f6070854d129144de91b89fb247d438e871894ea6e718842569372aa0f541c26e8acd1f262be457b94af012a2b847ce550792922b8ca838acd226d55ee26a84870c42557aabcc13b027e3bfaa61d4c3129155de50290fcaaeb38f4781557392a22f348bc957197ae2fb2a50c94d087e5282ab7c94915c644da9d2d4e1274955b66b19138aad721244a55569903a27bc409545da8ba254a71bd2431c6e477aab3c58311e217cc50185f6aacb253c35c9174aac717fc2c085f8a08b41144a855618f561eb4780555f8f5a12b48d1555d852e556e107823d288555664a48095018e47caaabc1551bb20914018954eaaab00c4131542786ee509a8b4cbf322d22f345eb555383a6262c0e5505fa0be252aaa8c0a123d5553e77f90d323d5553622c85ab2a9710cc7c453f5a8324fd4782554986922592aa3cbe3299e2f92aa2c94d03ba476aaa1c26713660992a84d5090aee2532aa0c09101263bfa6fdc2c712c938e671c8dfb1e0554fea708d46a3631ab446d91b0aa7b123c782553b87464b2aa9cc9570736490aa9bc34b117a255aa9ac4ef09da3c02a99c9530432480a8d5d1a9131246aa983c149260d54c64a78105020e2534a97c6a9235d54b642087deaa571224a94c6fd1e01549e3a18fa0a407254c8ff89812405549636a9164aa3f547c4aa552392ae48a44fe9226aa431aac4a74f298d56124c90e5011a0223ca2a8ec94d07065472a8fd22d13ee46caa8ec03b2335546e75d85f6aa33255410d8e3eaa2f1c74917551590824082a89c951238626148e4551185964cca97cc73f25f1543e4a48037059647b2a86c84121b5542e2d491b6a02f252421f9016aa13042c9338954aa0f025c275894aaa0b32546588cb322ce320495e55039dbe) (ReplayFast.packedGroup 6 0x5d96b8a8bb0ade75c8c6625763aec65bcc13557639066110c90e576190664d82ba2c4930d565d14741921cae8b1aac8ca9745249d5d7ea1e8776aebb213cbadc4570ee948f6791923caeb350f47ef8f051db24852817d1e7063249127fdc71f245144068808ffb205d5d5e02091eaaeab256c92289ab234d5d4e48f9612aea3133486f8514ae9f09dc83c57199f7a5c62b79d4412de55d363ec9614ae97255c2c18ec72d555d264ab858311765aaa9cbc667272d5d1e01992b4ae8b4994ba1d44104c559660829206a47b48f492690e32cb13b064ab916b21fa3b0475b96aaae83252c266884f26c65152819c6ab1052136c819516b9d763b1c8305135ae2a5c8c79b913525825c9c8b5573fad0a3c44a3b573d97de2ee4934573b88b63a6c9865739a4d24ae695c8fa8ae6f253401d894d020a5cd61c5919aae67252c42494f6ae6338ac781572f89525c22b96ce9b2d1d5cae38396bcae530e2c13057279cd63252b92d72512ae367448f8d9eae4b3674af88d9eae4732f43d78cbeae432f748b450439cbe399c75b894f0d5646bc889848d20855c7e98e86d70d495c767f889d71fb94f2676393c8ae3719b40d88950a06718cc8ca921d1d0640cab8cd1af206648f2b8bc10525bd483e4a9879d1052483ab8acba729062ea2b89c95907064ba2a68c951179e2f6ca685711a30213ec7c456a19aa633ccb50570f80720a2caa1570d9022203484f570baa7e3552b84c7430e8a3c02b72ce651cc24bbc463895506f25b92b83d26504c55c167f2909eaaab0b2caaa56df929e18b4b6f570392aa22e48d956ef85965bbab80c95504363d2298cc14526315bfe41487d0adfb4af4b7dd2bb22815bd64aa821b2de94996932803f12995be6302945eadef07c4ad09370adeb0f448f356f3807e4872b78c21b04d55bbe01b826caa9b13643a2954caddb462ca6a91d0add723c438a874508b21deab74c9551172547ab73c7150ef55b961e8821b05ce479ab71cf37231e2534a8094852b3d5b865f181af17c95b7e5db8be5178255c2b6ec94900de0b2ca6156db83e205040ee809507ea075ab6cc9570e2e548c77190a4adaf3cdc4a58af928ea3e52b6ac7e3143a1f82b69c38523995b467809561245d55be79b894b15ee52bc7ca4f9d9e6e3e74ab74f3795962b3479b80a3129559be5e18bd72cdd5b3e22d884f0f015b36a718ca0a1ff254c419849321fd5b2e1e882e720de26ac92256c98f5e41bab63d4f520f15b1634e8bf8ad8718943138f00ad8325641fa96b49f3b3e747c994af15f15afe4ac82e707ea4d9ab5ec953104a427ab5dd4832b9d4c263a09308ad7312bc3f556b792b20de417394d2ad6b0504b59c38323995ac6a7a932323015abe7ef87d70fb25192a95c95324c254ac86756ada246411ab55d061142248829a7c9510dba4d3ab54cca921ee32aab53ccb5224e32a4655967119121e44aa396a59f522fb460056a39952505465556a1ab32350a70bce171e055a7e4aa82e122955a664149698ac0f45f4b03569d820a4822b4dc45d00921dea70ad2311c2a47fab4cc4930fa15a5e30685f2ad2b047492a4fa9a4f23ea28a0d27922813eae93c8faaa50b49e49424f51a4f23d4289ad27922694afe93c92bea2d749e48b5569392aa0f4417091e6a7b32524a7f93d8ad230de44ac542d873250b2b47c84926195a361e78f1ea9530fd4a544e0786f6473a701ce031c0e44cab45cff708a64c029d2c3a321254a466448ca3224e4a24662929119aa4a54672913d19ee4a8cae093a529dd5a264a6803b298d5a1e26686ab0d494fee5f8916922f24feab42d53729123c0a931d26312b156b622995acad073fa41f1922aad03533c4a7567f923a12b4b09567d870a0de488153f792b20e0c0a091d0a95352a44c593baa7f325449fc89eb27ed56ce3a295b2acf7254436995931e02161c83856799722186c5c956778e261fbc84d5675a7ba253ab39c45b0dae43eab38cca90f3632aab37cbef176e49a298dcd3f1a8558d64ac85a92c6a4c6ab36c38506f246b2ac8d3a92b2246da9bad3750dba252ab35c74508b21dd2b34c9572446287c9155667904a1cec860566588a61e6c3bb56639a9e0c7c6a856618dba597e2c68662acbb25649dc899f2141596e91989d9236d59669049509aa12253ab2bc8d7237559564129632aca7500c9bb56518d4e1ac44b3564f88a6180c2fa564da5a22094999553daa7a254ab25c6010c0a3faab24c94d0c0610bca5f564792a207c48e38e21226559167ef95ff094e3ff2b21c9551e920de4b20ce2723cd58fe25591a0ac7b57b4b1dcf4303a554f6a9e8fe0ac03254c3f79600ac731c5c914563792b20e0c0a090baac6b0e0c4a6553992ae047ca9c56339082421ab18c0792311495e2509256ac5f15bc33385ff23f137ee1688dfaa7274e4c9b855f9929257e44ea9302a4f3303caf68c0ca5434a8493c962d170d49e693c8b9eac5b2e445c989a716fd58ae4aa85750e0e58a68d69627943e432ab12c8bb12a64bbc2478fe0ac4715042a38f04abeb57d48485621895e5192803c95707c6401ab0fc8eb0f2e1dda9b7c74126dd4ee617993b8a8db0514a36561d92920b2c01d9162ac3755047a6561989be138c7805617830205f44b256158912468ab09c7df14321f82ad3cf452b4e481ab08cb6d1f4a25345cd8b9d281a)) (q (ReplayFast.packedGroup 6 0x61ee0f8818f26e161e65db94eab0ef04147d958759de6454ac39c94b108a41f482f87ef21bd61c622a85f0b0df1c5c3829224b0db254448e84af0dba4a462c6948aa78b5bcc9e295c0a3ab47544bc91d6ac235844bb2576999665da29ced39d25215cde4a681dd02765cdac35d85717d94c3e9878f9d27ce2b82c34d3cd2199619e7fa9580b0cb391c1305291a522478ac31cb0f01ca2c32928d0a924a22e4a8f1c95523ce265c8f1574781425d1ac30d0e307a24332c2fc1f703ad61768428d4129dd5fbe58680e72fdd616e87183d12e31616697a932f1e09615e8bc8bcea4a32db4928894ca5774aec8a051219aba357c842835506a64482c2ac90b12a9614e78a9622b0a3554c7ff809b1e89613e04f80a12b420414ad3584da17249fc0cb95a09dc3255c38a8ee12451612e5f18be52f3b06bcbce584992ae22e438a9228ae2f04ccb8b52fda5fa440ac23c1fd235161167338e611cca5322c21cbe317ca551c0d881af22d961065f18be5036206bc7d7583fa7823552c1ec1d903ad60ee654879519555c563c8828f22825fd495dd2c125755f8e30f97e2b0432b845b6982121523c54b8a5839995232acb38976eb06f1c6ca5b583588a253f2c19c94f0c421354a82d6072f5b5eb490e539ba61e3e749cd8ae0ae6b25340ee97349f17434c7c54e6baed239aca825831961e03e45864ed7a9c65c8ab9ac94d00765cd2770cee11dad60be7898f02a4a342a479b9251172160b667b8cd12b823384796959b274160ae6028faaad0b3574b428d5eb0533634b9158278e0a1f42c12cb9b2ec9608e18e8316b0432b844a48b6d129a42a479b93e52251607e8b78b92b03b122ca40581b99625da2c0cc03b2a89605e7aa92eeb02b09e413f915ab0273e9c854581184825daac07d4e31f525c8aa40c621290160366659722afdb5fb46af580b8cce47e2c04d0a91785601e43e887b2199601636b95bea58342a493456fdadfa4b02c01d2bd30035a8c96057ff99163272bfed2692df55fee658976919a15fe622785f2afef4bbc83057f597222e4ca808f112f255cf65e1973ca53b4a744a6573d979a55cc5eb973cafe730047d457f1a1522f0c5eb57ef81d22592937d26f228153be951953f27474e8ca7757ed86a60d5478157eb8da650bab9fcd5d2e7e357abf4c5ff0ae246eabf3c79127595f964a683c92522585c0f291daafc7162cad75101808e024c96b571783265c5a87cd0f922015f864ab8585119248aabefc56f24994ad601892b4a357252c83c91ab1c9e53d29b7c44d26dd5f7678092d589564b52bedd409280639848c357d9a7aa4bbabebd2bd25815f5630f86211e015f4e72e8fdf094a41f2be8c7f329815f3e8d5894aa25f253c485912eaf9b2f8cb8d8be49c5b072c71681ccaf87255c38b97c2a5ef3a2490d537b929e1ae49bd92f71e095f2e22d90a6a68b32a49a28caaaf9310e429a924eaf8f11449a48776af8b161c8e55609a54641dcb045653909e594a8c3cf591e0a113c8c357c3918e48aabe0c7150f221ddabdfc71721495ef633d8966af7725342ff856f246552ce3f994b2ac2b18acb0a57b99222259abdbc94f12165ed62ba9576af672534301843921c95ec67f78956ac134a5489e4e8389b6133c9d8894aaf3327fcbcc571d929e124cb8e921d1d065822bd2cb7f2f495ebe424881aaf5b3a0c7f857ab892638d64858e34a72b59dc9d58fdf27295ea6af6923caf4f3a2c73e8776ac2b12b4b0a57a5a9da5e6abd1cfdf091e433abd0c4591f115e7e3ce93b2a5a71bf4969576189265d82bced71b1e055e6e854947b1e6d3c864298f20af33398473290989efb32546459127193a5bcca828cd51ef95c0e4aa87052e055e5e37e871b245d559e3069566af2b5804a9e4ed79dae5de2bc9c60d0c1e3c12a8dd0fd1d86546abc8c94b0dae5d02870d0df21c2113c4f4919ea133255c977922921321c54bc7c5851e093df6672976919ee33447be578da1be3fc2bc5c6fd2d855e2673e8e890be95d0e7888f04ae3b493c932971d2e863fc2bc3c6bf0d6a259abc2cfbd1d423c12babc02d2ead5e0e0ec81eb03a54afe95f92c0af0339f490d577f918223144b3577d88b643d2bbdc4d9086a4872b45cff52d155de63bd89dd0efd416e310905aaeef438c7e2831923cd5dd630791daaee71bf4a2e5771918e3c12bb7c7911e095db63ce884110354fae0ec93eaa0d71c7c835576b806647ac13b8266ab3f19a433393c70f1e3c12835c84f095e2474b0953ff814e4cca7becce12b8233cca9f95991aaa350c6b18d5324ea358478e8f7d27fe460e8c1906aa63720a43ce9724a9e3256c1e483dd24914a461e483cd12c95c9626796e3908a206aaedc79d108a576ab8ad7152dc55c8eb91972525214e86b9293c1274253c498d4f37ae2a3cdcacf52a9ae4a4aa2a43d7252741445eb919725222d3e0e79b97151f055266b8a8f37293153beb9294eea5835c8c9605279ae2a3cdc93c9486a4db3cdcb8a926ca5275c8c9495077ae4641da795cf371e554afe79b9715257d4ade79b9715256d49ae79b971524d553b679b94eca4df3cdcb8a926ea9d73cdcb8a94eaa9d33cdcb8a94e89f2b3cdc7ca4f939e6e3e4a854d7152151450eb8a8f37228549f6b8a927ca4f75c5493d8bb517953c76b928f1ca0d75c948355769ae46330abb3d7151765) (q (ReplayFast.packedGroup 6 0x386e4a693f7129220a44a68243048a3d147c8976c9c8f25340a082ff138e0c041ad82e71c8d61460ee803b02820e0c8af93f72c6e09141218f411e8a3e2cc2895ef012a386c7a1816b1296212422d97332b02206ca49957f1d361dd474584ff04c240747698f05282a5e4c07785f323ea160c2c08e1312ae25441f191c89cdb3b0c7ef583392ae0504ad096f724fe4ef49b889512bda3d0cbcc921d2aee60cc2b68f011cda62c2bbac957129a05041c195ef099e136474184d51296254478097990ada187c2c59577247657b49cb81cd039e42e42298f451e8617cc01997749f2320a4249890b028257bc26c8e8309aa07344a895ed2aee15cc2b68f010dfa4bac3e8895710823f7c38c8453264d3e8e7d18f90b203255c2c698d8b207640c4ac9901129e1d1c4a68383319625248ad9815138e498c8af89570e3e1d143a196c3142e6344b32938ab197632cc8189593202271c1ae9263129e242c3a3894d0706457c24986ab09b620a4ba2803b266654448ad93ff015a02cca2e8fbd2a3a476ca7f86fd2a1260444e3895706ba1d1c1c1915f07465dacba78faf21a21b5c78890531e125e4c780931d308960463a28a172d86190c7509810ae8b20a4c8184db129e1aac24989593202271c9318747129a0e0c8af8f292e8a5d8c73787432d86136c9c5581192ae1c7c8b5976f22461ddc73e8e7b0a29611673a85f4a717255c82997492e124e2cbb758cbb2062564c8089c7129e457cc658950af33255cbcc9844b197255cc6598d91d5e5f8ac81c9593202271c1ae82e706020bfc931894f12161d1c4a6915f31c2391c4a484933206063cb7b8e831296252441489572e922114c088f4303a657b47f8851930e560469b190e11fbe609c7824e47929a0e0c8af803b22b6077486996891e825514723985129fe3db4c0881711c9d640e4ac915f3202271cc8159058c3e1884b8458f9a15263e2727ce4f022244ec1d354459e865112c81c95712a21634c6c5901b1c225343a393f6b1ff160c91558fd8e2e59a2c65c74331965c22c7dc03321a163e693496fcae2b3204c0d9769195232acb8a92bcae5f252cb97957eb1ef63a467253c5a9c64a54650913d196a4f14c4258f59296255cba488452d5643849b192eeaf135e2478258f3a0e227ac9b658f1aae65fcab11cb0f2c462c32c77c6090c16259ac76c32b064a491ac69c9c9234d5eae4a786250d565eaac2fc1dd026a617a7f4cd8d22e6491c8d38fe906564de49b69839305a332c1e798d2b0cb0e1cc3258eb9f263e9ac74ccb52ecd639e66e92c2b1cb01ec8fb54a7826a529ac16cca1196a5bcc94a982ca6472c3c9918b0cb1c7606cbb49671257a551cb7d543b9296116c36e943ab05b3274bb3981b19ca60b2bfec94f176e45e4bfe58e187ea2562ba7c2752e9d637e6798d552b324f02c68d05331a16376bab8efeb1b72104b3358d992ae247438f9668b1af1c84b3458d5808a47629ced39d12a9634e4a482a7055a0f2ca7a94c2b1a34baca9a58cf99ce33dab5ec8252d7a63364f29214b19754d4aaf58c98fe61f9ac63ce631cba54f2b0ac4d32c29607ec0f8b90b18b55e47ff58c3aaba3edc77f580d9f666032949c44f0be93e5e5db9134a64b16fc7429324ab4f378c6ef95a6ac37377c6f0961aab13395472c9588aaaf37746ed9556a50b4a147cb4f519ea23e5a943d285250d3e6e7a892869e3b3c747cd4fa39e3a3e8ab79d6f325256306b798cd6aecf5bcc66a4f399e725d9a950d2a12ecd3eae6038faaaecb2e74bb257e5879a5f92c3bd87712a960cec198948a6f73ef49bd5759aeb2254a7edc3851fb55bb6b768958a17f478c85f5895b12a256a819d03312913e3e7c7895aa5cb520c97257c9af922522bcbc8612f2d5fa6bf4894ca5a71e7c969577baef62522741d5ef1d055b6e0c796daad975b2c4ad56b5ad6a25629dcd3b912b156c673195b0ac1f07bcb0758bfabda1b12c5ed26310d160763d3981cae2f0bc4b8b57e390c65f8a82dc48720b54ad604992b4aec35d844a956abad56255a9ebc5a727ad62ee31488630b1642527b6d5091ed93dd63908f749edf54247b75747827e5d1ac08c13f3021450601a80db02fe010c8ec5879b0f24502c5cc34f06a23f1ac5bce9b1fe962d64a8861d12a2247484d964522a61b2499758b3aeba5f72c58c4591e7d62be4a8862b095a1b4c82258ad979e5344b37980f980a30047d5980eb157113c8c053cb8b165492c29cb0f161a614c9e5577faefe357aa92c951095e5492c2ecd4f12ae4bbcc2e58a9923a162ca1558a792ae22ec2bf96aab14b08949084e359c6a253ac51cfdf24bd62864ab96ab2452247c88454eba9d64502bb1d76312915fb6bf68d5cb13f23046af580d99ba6032948c951123a1b4c948589d8da6626e30e86a4a71712849c5576faede61babb1d76304cd62665f692b8b0d761acb37589799ba3382c37cfdf25de61bc78250e1929639848704fa98dea4852936d26d1f513ca67948948b12b0f447d99754b1274bbc91458919e1a623e26a84d91e0162362c28fde9ce739cc780588b894e1faac44c4a5242d621e3c484530f015ef65f18be521e65ef2762cec5245562166a7895712aa34fc86294eea7474a8c9d1587792b60f44baa98772411620e8549270b1032104b35587f90560b2c86757d39cc65f4ac3ec90b2d31) (ReplayFast.packedGroup 6 0x5f9c4aa82e706f63c44c6d8e4f028263840ee8df72a1204144a681dd129e25443348491094e1fcc90b88410e7620948e88e332c662074ae38f8b09ea3d0ca419237247648e448d89091d9224acc5f92ab125948f64a4957b2c6613cc26c923d2906187cbbb9906b0e75ccc333987332126112c39c949092655eca1d91d11c6658ccaf784d930e6253c249948327323d14a22923cb0e75ddc93f98732bda3c0487e86f92a126184904588792ae35ac8e890bb0e8e32549c1963322ce210438f894b15f257bcc4390471f264ec43c18fa7179a551cbb28bdb17822fc4c159285251e622ac84d5ef012a4dd2c83cf010df24df27c8c4931291393e4a698db02822fe44128b6d1f3e2dfc5c392a124f65f9c4aa82e706f62edc5e2928322be63847278141104a1cec4208f9127b22524741881a9f23210439d895505ce0dec4a793ff104a254440d95ef1f2261144a484932af61364c398f010df261848174f9192aa0b9c4a793ff0732457c7c883d1205d393e4ab8d6b23a242ec3a38c952706459c420894b15f23e4c7d3976517822f748b4982b250a4a3cc45987b2bde206ac45c74712ae1c7cc43895505ce253c82387832a8e459c64a917317f22edc6a08951179a55cc48e858d2fe648acafb8ca1196a5bccc458e6327ca5f8485491e324d20f44b7d8ccb19165d9c64e9297303633446738cf729ce33fcae0985d9b1a6172c45d88731165ccac39c94f0cce187c2b2923ab08b4964a1b8f4327315d3e9238199032e5712b2fc91d2cbd5dae0c99694b16f252c36b98b6b02350d4c5ac199316962de39d894b09ce2124ac0845b316d63ce4a886d30c3a63ca7c8d7d11fea3e429ffd0e3205d4cce25491a0afdf5fbc5875383909e4e0aba2c71f109e52dac2bd2b930ae49b29c5cfab2509634622d8e9ab1971b5c2d9931d2c3258fac58d6812a255f4624897d09f234fa44128f90a2ff4bbc97d88b2a1c3397c8704fe990921b5497a8ff5260211447fb51c999e65392c45cfdf3115617e04a985ea8335064894572d92961b5c424972cb0e31b5cc3856eb9fea5bac7825903abee3282978ccf529c95f9ebf3895925e2640cc70894d31b64722726c195218d4f660a081dd2db655ac84751c98282077484795ef2ca962ce0f3968cb1e725442c0866731e55f9e4a897e712b2457cc8057e792b225340a0990331b6640c4ac83990e7625444a7890b25e22094383915f31c22534bf3894d03ba253c485870724fe0254a1b8f4331655f9e4a586dd1092206caf798b324b162d60cb8fd8b1671cec412884127325ccc9bec7f326f95cce7fa93af08a64fa2bcbcf0921a15e6e7618f049da7414c78056898da616d422a8f3eac17249c425960aaeeb27ac8384f9188a641fa97cd2fb25f23c02910d2ef25f64882978d2f131b6640a978c95932066384978894d129220943a3894f048a090c7a28f912c654bc64a689591292640c412915f31c24fdca4b926305fe255c978894f1216124cbba9632aad757bcab557af899e5eba70dd5ef2b4255aeab5881ab20725648af98e13206386cb44894f1da60d6c1af979b07360e541d09797129a00ec1c182611056210486052679e8a07740eb5797847e255cbcb894d10821c7c86087750efe209c4148e8124ce3c2cb9998b31ec2252c49387990e3e5b6cc5a5267847e21044ab871f0efe0a44147894d070600ec93387751d025f9c12682431fb23c248e4894d2a824f64af681e503ce25948fa895103fa01ec0ca83dd238e393492451c9929621044ab871f0efe1dd4740979708ae5f4cc5992fb314e5dba8fac61d272e4932bc9c71f1082414cbc94e27a4e261aab4dd31d2d363c02bcdc94d2d1200ec4ac83831c36640c769823f10824304968826106be0d6c4a7915f2f364b54ac0845b0dae1dd4390871f0e32255c98e900d2ce617d4a028f33224657c47c381871c4d5e6ec818e1b129a2564b448ed3047e63846b5894f16da3e7c5bf8b870076210486092d130ca0e0c130882915c63e747d38cdd129651d457c979b25425d945e38bc317ba45a4640927b25064a1c8fa8f0b06be457c48591c9129a00ec78588412bde54d438c877f051e07749ec51c9a39218747f48719012a45fa7f4d66521361ed47f451c9adb62542709c4530f364fa2713ce2723ad3fa67bc8fdea2ff210430e955f0da64c7478084592b664fa48bf828f2bda4f62a0ac1931fdd47d6bb28bc3047e2104121835b1902457c7ec8f09176e49c4c358fab29c647d464a8ca125125d945e1803b1082430496888292a822edc938986b1902505470081dd23e1505642090c1105233fc1cb9415176e32544a88bcd0c3a45e43699269257232240cc8fe8a3eb255cbcb90530e3e5e4eb358f00a82b06547f74ed3929a2564b448e1b3206593442090c0ad3711643698f3eae6713bc276953525f653fe37e9516a53b4bec914571d8c3a4e5c321583388a61dd2723c56723955a264a48e1b09b620a4c81976c9c37640c4ac894d070663840a08e1b00765a24aa28e4730a1386e4a789490926242c4a689590282640c1c1915f31c220a470d926305fe271c180835b12ae5e5cbba98332906063c7a2895100665e64a2b82672e3a57b494e94ff2a12448c91d93972e66554438f969aae67252c42490df306960ce4ab9797129220a4249890b22be60cc4a588491035))))) (q (q (q (ReplayFast.packedGroup 6 0x58ae4aa88df2c55622e8c08e9b302d3cee8a389f11e75618639096129fa707f47e954458fda3f7c859c43d2165603e943980eab4f040c08a95a6b08b5424303965aa6fb1e749be566d92aa547c45b9314ac4f589cb36590790925c24797555f89da557a736d24d236e4ea47364e078272381a955d7091ec162fe42284e72321405e4a48493202d572e31295cab19b41fc7ef98ccafbb3ccca924fc19f825f72709c14f1c2548fe1c291cea193184c8a9587392a207f4c394e899ad644e2927c439249e3a24a5f5317a62e43242479594a16742cc8725235a46a48fc5038950ab2f565c6ae50dd87ba43727b3c90b1ecd3b262578fdf0e2e24743f54df7a91e3c0298ac955262a23744aa9315120a432a91ec4ab0fbd59ee8008f00a7574a7c8655817916a22dcc0b56b382725acac2ec2a90546469ac39c95107c6047c899582992aa1ecc7ef8571235953664a883e329b1598e41290b1103555c6ab897f2a2930e0c8a4569fa5f662828f2cfa5231e6092bbbc6d51e6158c64a580d92c6152ce47191c0b0430e8ca5c8e132121627ec4f8d5c9c27052477f53f585ce4702713cbb71782389c4a758ed9a9e63b46a8528b992a4a3c9458ca9195659c4650879129c64fd48b4cbed1f554e7691489ff20c15d3eba78958a797254448e93ca9c8b5224a5d576b9cbe15ccb8e51d79f3a475a979d2f312a13b5e7d58ed6ae9f256c3ce98e09fd31cec4a8861d1fd1457e8af8958b11b252457196d6a7b3520c9b850ff943243fab9accb52de542e6b7d9179129d4ade4a792b721715ea68b38c80a17345e4b7d51d79f4a6092c0cd819129948763838762b09f0b9c9b257e585ce5712a1bc095286d38a68719456ae5f49640cb81991c35567e3c6959ea1eb1b4c4a584e708b643d4b97972c9c9f397486158f7b1ee33da9f3d0a92ff9386e4ac8fd927ed61365e095729f5b1d1ca4b57fd979a5ff44a853d3a7a655faab5c0952ad541c62519070a4a3252c57b92509e3b3c747d65887abde4dd2c70d7e712aa63844a682e706f6621c09c92e90e8e613470d98e1129a621c09c93e72fce25541cd82e7309a5c5cae2837b25d21d1c1d18243048a255c8af803b1c9e38a438f88410efe4ce4860845d25a2098414790f700ee5d144a581fd2fc9386e9ff8948afcb55047e39080b09b2534c4397e712aa63841bd82e725d21d1c12182450272253cc2689512fce2554c43839b27ce63844a6837b05ce4ba412182450e8e255c1d183a1072a04e48af803b1c9e38a438f8841123a1dfc86092d104c2448c14897e12fca478ac26c949092620a4bd7894b309a252441484db2ed96136c268f452bda4ef4af98e1b309e4874082816924ca475a9f3d8e1129a5f9c4aa837b05ce621c974874702724f9c4a493ff129a5f9c4aa82e706f6253c9f3894909266384c43839b25d21d1c4ab83a322be2544c6d871f2caa4c6c42095ef12961dfc9de90b92232520cbd453e7b1c22534bf3895506f60b9cc4392e927ce636cb9a53e7b10e0e8c1cd89570e3e63844a697e712aa0dec17392e90e8e253c8af8951123a636c9f393d912963d0c42784af2ef2522c3f58789311961967a2985eae6b07bc9ecc1392aa606640cb8fd8ae2b4074be75887929a0504c43894d2fce2554173837b31c2474485d874710825c549ec93ff129200ecb9a90c125a26194130974f129200ec4aa82e7072e5dacae28e091c0247c4a6181e503ce39149ce53d9b10e32045b68f9f254249ec4a697e712aa0b9c1bd8bb7178a4a0c5bf8b8731c247443a390bb27b23e9cbb28bc117ba45a4943884119fe3254121824522e635ac4a7915f1a8225445e6957317ae3eaca718ca1251233747099677129220a4249931b2876430457c8bf930423d14bf996a724d249fc64496f32bda327494a98e3227a63046728cf72b8252cc4a78d4112aa412cbbb95772a124794b4f9663199660a2b8ac94d2fce2554173837b31c247443a390bb2e2a4ffc4a4974f31c25f9c4aa82e72e2a61cc7f6574f92ae5d14b6d894aa7ff20a4741976cae2b621c6408b6d1f3e4a8493d894d2fce2554173837b176e2f149418b7f170e63848e8874721764f647d3976517822f748b49287108233fc64a8243048a45cc6b5894f22be35044a88bcd2ae645e45eb8fab29c632849448cdd1c2625244148493287643045fc8f452fe65a9c93f8c892de657b464e92952e2a44f4c608ce519ee5704a5997e731c225344aa837b05ce47443a3894f1082384c4a488292182254412182451e8a50ec93f95ed09264ffcabb950923ca0c64ba754b392ae247438f858d29661dfc915943d30b9384ec7097e712aa0b9cc43894d06f642ec8e8884112a259dc3a3894f22be00ecb9a8e2931e6430496882611c265ab4891939727561c649f48f5308b259ea714c955129a04248f28e2923ad61ce0ca81932b894f667c98f9d15f22b8cc28c8292f5d5cd64a6803b06f60b9c0a093f72e6a55143a398509c9f25347a0973721a5621e5b68f9f16fe2e1c950927b129a5f9c4aa82e706f62edc5e29283129e457cc70882531b62fe40a09887129a636c0a0882531c21cec72793d912923a0cbb64e4f8732210439d8e4f129a636c0a088252fce2554173837b129e457cc70895130e625444a688252fce2554173837b129e638424887f30cd2129c90b923d129a) (ReplayFast.packedGroup 6 0x5af44a9593b890264eab8cd7ad2e3166f64ac9091133e47026fcc3791bf166ee1bc94d2b3731abccc959b787c64dd44a859b592b20de4b7659b3929e5b0ccbd91aeb363252435797acab2b14ccaca541f923a507acd7cf13233966b62b88f4aaf4b5e94c0950efa1de044aa32d4651e0966aea6a9090b3531d1ccbe4e99929614cc74c9146ad231d1cb4892e8b34f1d1cb8951ddabda1abc0e851e192ae47844cd91dc9ce73abc73959a58e3e4ce2cd1d33d24613cf667794a51e7966864a590df1e0a12948a350e99296115427190e8b33f04e44a6599da4ca09928bed17d129d4b2606c92c8a2fb12348be599b8706550a70cce191c1e06b2cccc4e710923cbaccbd1a101c214c2c0cc94d07066062ccac94d0d5e16a4a5e5993929a16a4b01599192b2456417a8efea1bb0f8486e598f929e438c1d890fd0d06471acc6cf452b424ef2cc5c95902920c048aa598992b20de417392e8ab9b573477f598780d63932cc2d26322a9582e36a88ed2c155bc61bc96f09dab3b5476f8776b3071d1cbd7598192a24f1c30e92f2b2ff625c67c5923b246253aa24c8e3289165f64ac838523a165ee8719754b2f360948c79610b2ef3c9c8e858678e76619ac09cb7f129a2dac8c79812b2eb465c850597387220e5ca7a53ab85ce0bcc9d58954b2e31ae4bdd55178df6545acb7d15f2d6d506695b94192df565b615e8964a6d325244179368ad9f23c4b67596b92ae23c4b345969929200dc06d91eeb0d761ac4a759679082426a813c841204d659667a9598b2c75c247d0550f9292083c10a95411e063f1ca875961ab623c12b21c9550436590acafc845200140aebd6902aaec7456cbb154c380de530a98bd197262d52361d1823f291965764aa837b2d3b5a744aa4f4992aa04147a44e3f9c2a38facadc3a31c0d5c168a99704b2b30e6ca4653c9a68e4f24782592fb25e256ab0ed5ed0d521aacb0e894cb2af25641fa93f69c2325241658e10b18b434c9b881993189655677f901529b7536cadc5953978253445ee93fab18b0774c6259519e661634899590192ae23c4c8057b5929e1ae4bda594f9292124c4148ff0b29b25249ed91f2b2973e7493b8b87304a2f0c8a1986b129d65264a685a92851651e31391a2b28b252c977981708a24602c2bd26b30ad650e7138faab2832f3ca75577faefe3572c9fc84f094a1faac23c94b00f6611a8ead1d512995e3ebc78662a5bb086496e593d92b20b7c1cd91d2b27712848d15651929a16a48269650b2730bcc4ac52cf92a61e9c96751c5929e122cbdb5501aa02463c4a64e23a03a14848d44e2b9c56388c8e257538e3e5d4abf2d7e512b164de0f893ed26e164d67b2881d0e8654d2a3fc38328fd64ce21e94beb22364444aa593189ce626ac94c23f325164be1f19018b25364a44ad521b929220cc21f921aa69b1b5c9a65929b2520b9c0a6953aac83590490458db8f3a636ab8ec56f2e39547e80e96d49cdf407484153abb176255ac96c09323d564a64ad85a9074664a44e58955325a053494f592d9396498cc96894b009a25544a7890b0aea1aa4c8d90cb0dfa4eac30e86252d86254478381fd21a201eca9a8e6f07465aca737d1b5294639bca8f53ab92aa253c48592630aea0bcc4ab82ff139664b44a586a9225e4d1c249992b12924404c32551f9292547cbe7589b8daa626ac96c95b129e1aa4c8d84e70f3a211496a8819325a498c4e593ab0c4a641a9d5c955129e242c2ba83a3225e05343de93aab25b64a44ad592ba752415ac94c3f526a54e064229380add3255438296e8a33f437caca5919a0ee4a52b6bc4892b295eae3ce9198ac570dd4144915aaa3f2144797578b922e3c829c0d46527014c5ea368efeb22b1e74c5f591b847e256cc8d82e712aa0bcc4ab926313e6249c492894f0d52242cc8a89491052124c7949317225e10ccbc5951eb247122c8975915b22a0e8c494895b32360bcc4ab894f05ce2554b5985751f9625446a7926319fe648c880947521a23c240ca807b2c3658ac0a6929eac57332c3ce917319ba2f3c5db8b6b1f3e4a845e28bdb24fa4a0c4a78955121658ac64085750d52431469f8d6b1b1a24a488190cb0dfa4c2c9d495912f56551cbe9934715c62fc457c96d732325b1479592872eca62b2c91c79d074624a44ad991b129e0b9c4aa96b324c6252c96a9923029a4a7ac91c955129e242c2ba90cb3246467ac93c6a90aea46dab36c9550ae222ec881531592aa4c5447f966cb24b12443215915847e256cc8d82e712aa24a41d19915029a4a7ac8ac95b32360b9c4aa926312520e8cb59894f0d5215d4485955f322a432cc91c6fd26156486248971caa7b1e744229662b2332be44a58b6b0f3a6464a3a949921522b8ca0888292a79647ea1285fcb23b503cbd1949eb23708fcc8d54ff90c253fac8dc92907464d62b8ad7152da964665b5879d2dae2b8cb0197b3322f20a4bca591592aa253cbdb8575121612448818edd2b2154a630191baaca35944919519f929625544a786a90aea467abd5c94f2f5615d448594a32a525172a22c7f12889644e1c291c0af7f3f7cbdf8f04b223242cb15519fa36a253c4aa890b2206432c76e86fd2b2212949a384910d161a64b6190fd1cd23a948cf590faa1249728fac56f23e96436249912ea0af255497791bd2e06415ac85d4a31e01)) (q (ReplayFast.packedGroup 6 0x457c8e954a191be15d4a505a39ab0a3cbc8378952ad934c6c41789532d925c9296dc2cb00764b6a90cc37907460dc2a20c26b2882099c932915b24315c360e481c72b8564562439548a19310fc8da58898a661fccc44526dabe2492295cd499176e49a47ce91e51c4e253c95c926d2f9a551c78a9500ab97572c4a75005a00a4322ae1d5c312b15efe36b85a91eb25b3c41297d32f7e64544228fdf230e57c4d0195c70e0241cc871970cb46f1c848f05a35847e58d2d19c8df235968c64a686a9289568be4a786a932455e26b399788b45b252c36b84e727a568ae7288e531d875c244208774a2273adc8894ebd9d7a3b0c3215a2997262e445f18be52f9a1a0c8b75a279e4e4242b87c383047e5c3a889cebb2225689674d91811d163c12be2d3912f89688e2ba99d6b44307dc0a6809503c2075ad0fc11723bd6876d0496fab4373274c71d81b31c632aa9d2c23f27496826be69a08b4331d1c7d05a179f263e7457b910115c13bbe3ba8eef0ef968566f694c2b42757ac4095a118732457c806931d0e86409abb1c94b109e5dda7c8d15b1f225d8ad07c145048a50fabd8c8f12f622562d06c959028245da90dc94926ba1ae424989ed24354fd64ac837927e9589ea249626b417253421f944ab41345e4aa389511e1e5b847815a078c0611342fb56cf889e180c7e75145909e1c7c9ef87df1fea12ac8a296ceb1ff2324c7f580d9f56538cbf9980cb40b25648cb9352a69f520c0c7934eb01715bcc055a0392b657c448e9249031e2542d00c4a70fe61faa9cdd2a11e723e7c93b8b7f27362daa7f4c9511fd21b5499759ff92b2465c84859fd92ae247438f922a9bbb026c0188ddcb3f73ecccfd595f895e2474caf59fba0d6254acfcc94b095e211436a84e723495d0ea0897432a014e769ce8956b01b33fcc0658b9b17253d2cfbc18f309b253c5db984c9e3f078478f59f59e021c64b68580192a2161c36993972ee95b764a480d92db965fe666976919a265fc67095c11e5a4e84acc8cf319ea33b467792c30ffa60027dcd19d1e1e3cf27a4cf430da6073abecc38522be474a7becfdf0e261e74cb35659832e5962b04cc9519424a24b048f7ca89f4de47fa59e7870a42ea822d5f120e567becf784db129167becf784e712955ce64a78bb72e7167becf7895707ea525c12281dd33de255c17983f52bd6050426d83830076455412198b323e63d14cb983db20e567be4ad99ef33d21a6caf586910d3e139c27684ef09b6252cb6d8951208a129ccf3944f0d3e1a44af5869b33d267bc4ad84ed09de136c273894b2db6679c4a89045094e24742c697d912b61a7c34895eb0d3667a4cf784db09ce252cb6d81dd1e921cecb5f8fb8a89f513c4aa59f3aac2545acf8c951208a129c48e858d27f24f5478292ef0e2e22caa27c91d0b1a5f6647897d9289d3ee64a89045094e3ee2cf3c951208a129c1fa81dd25f6679c4aa8f492d7e1d1c7dcc84111e24fe4b994f4992aa0f441bd82cb0076086c7a492e11f7167be26d8948ae7325445e691792e7167b64ad8f4520dd67a6cf483f512b567a6cf4895712b60bcc26d894909ce252cc2f81970332519e1c18fd928a564f61bd993cb3d357ac0a0895b07ea67a40c792d91d062522a66c94f091a5332cf3d26325f650d44aa59e989ce67a426d894912a21a7c4ad83f51296253c4aa97e333ce06640cb8fd928ce61947869534b3d3256ccf38199032e67a2cf5c7891fed67a61fa81412fc9679e4ad83f51296617c26d8948b3cb3bfc8c59658b3c7536c959d2b31079678622a9710a3db256c1e882e1325d49869099261202247c290fc949243e47b401e95e4b3bf64a48a4894cb3bb66fca5d599d8eea1e047c4828d3339638ec0d98e30f2232a28d4c283235147a610c91e8a3530a048d458e7ab32639c67a58d392b6634c87659db9fb26622cecd15504a65d3acebc94d261646d2a5cc959049252e2ceac95907360bcc8e959d392b20bdc848571992a6252426d88290d56124cb8c9194a007116c4789002b3a307f40268178a98725247e394c31e05673e22e94730ee967369328fdca5c3091497059cb929a04240bd91d4a347120c24e91a29e6f064c0ca9196a8a704e4a2957a59f3a5e92a4cd4991e6e2532af8d5f1123e255ab06d60d267a098ace4ce651cc651d4b11894ab38f252c267884520bd3aa675492eeae0f08fcb8359c5abda1aac0e64f399e722e449508f9f16da2dac4d28b92a9b7254c4a482cb106d652e4a987a305393dde4a4803d1eed663e1db998eae0b5c144a9592bb2562532a22d4451299615ec2b894ea49f493c4a658298f6260a2c66d8cd12a549b693694e9a9d2652a6eecddd29b56476c8e8952b04360844ac576b9cce5daac65d8cb129565c6cb8894cb2b365644ac595bb2b62562a8bc8612a2d381e7038958ac5708fcb15534d899a4d32ad3cddb2b4d5ddebbb894ab3870bcc4ac56b3ad6625628a4c23f229162ce16798b2a82b50544ad57d1afa2254ac63ce65318d5caeb958952b383457c1d3524185fa064ca6e507392b641cc9235137a26e2542cc3c299330d5236a468958aeeb2544bba92409c473d0c7114f3b9e76252aa36c24928d958563d09614a5ab1e8496a4f3d9e7a33b28f2d1e52c215e0e0c797829bd337a46f29500b37f37bc6f59500a2ef23c48bb8956ad7b) (q (ReplayFast.packedGroup 6 0x5856740877ea703252c36a84af270140362578845201154e6422941ea7e307140e494052d0e5c34c808954b3733c149cb84a70cc5519685d895913764d4acfcd9f9108a3a94a32559d8c3a253aa95d52b12a2567430e894eab3b0714a95895103925014ace8953208a5c344aa81c72bd666e40e2952b12a20724a02959d12a64114b868955038e1a8434993f112b612bc4a5809501422524a9c8e291f6645548ac900caa7354e44ab59b9b28a252c04a8949108238a4ac28747335266e2ca2c9510daa12bc9f859b9a7ee66e2714ce29234d567642089592a562544a02970d12aa07240e395eb0f3a45548af959d328a0254adb89490d421a4cb0a882927f25db41cd97090afa6362ca2d15f12a2252cca286d5095e0e6cac193f0ab3b1a74ace8f2eaa734114997894ea01b457c9fc552baa56252404a894b108a5c344aa94050392071c0e295eb201a54e48af8ffb12a61e744ac99450736255cc5388bb0e3e4bac8309229207e3adcd0184572206438c78099a9245a56f43d8976caa7350140e481c722a93feeb43907312ae57c445d8ffaa01b256ca958949012a50140e481c7038a256480687210e3e255c7f683e30f5e54e48e19944a01b07140e4970d12aa5014a95894912b202544a581c7201a57c4839924712a61ebc8aa915f328a0e6c4ab886310c240fc22b8fc1129d4036a958949012a252ca02970d12aa07240e3895922aa211491e974d08b61b5c99387432e124c74759900ca387457c8aa503fa2aa25641d1915f129668ac7e0894eb28b252c422967308b61a84a9398ca9c07457c1cd83a312ae447e431911eaa575c344aa9405039254ac8718e033289447e420871f247a4becb84975cb28b255c38f9a032e9954aea958e03838a0724a02968712a6256cb868955038e4ffccd48fad337154aea9589570e3e5c344aa88bb280a07240e381c512b623c42c197492d06218c839970927fe254aa95c9570e3e5c344aa88412a565d32cf0c6af0d122534cd38812ae9b255c2c1996aaa571eb47288e57280a5c344aa81c9038a57acaf8907312a620a47d8952b0d3a5d32ac4cfab2bee32049429722a47b1eb491e533b88ae5582a15c6d528555a1e4ad83e320e5629610698a49c8f15fc72359b9b37225329a1c6f71e015016a02894eb3e73c0485899f2a12b33b415e8cee9d5f17bc2f496aab113123cc4457118fb6548aa02d40512b146ce8d989f9237d658e40b8a1d10295016a02895b0c4e189434b868d0d3a57ac18082ff2b42434c4a58949108a658cb8488132ac2115cb88571f8aea1742cb1d709102d56be1d1929ea80b50144a4809b01322564868895aa80b498cb8695eb0d5650144ac895b05e60c0417f95a112966454ad786a132c61eacb8f59638d1e252cc8a895712aa658c7579095129a5b048af98a72d5622e4ba059638d42658c4a555af92b2256c18082ff2b42252cc8a884505e6255ca0286ab24c65c344aa81c9038e57acad789592e1a2554179895720a64d0c4ac830105fe56844a59915108a0bcca0286ab2e1a25540e481c72bd65a1c18082ff2b421b5c4a55687ad0e202c406933b129621149b1895724c6457c87097491e0a252c26788452e4a5624cf08f00a6774734b5a83851efe253427d8575230217548db55afab5e4cec3498925124e4d8c701915f328a5aaa701c94b108a4d8c4ab895912aa47341c28e031e025ad47bf894d087215d497791bf0dee3d5c782533b92aa56bcc8a89570d565a1c36686db32c65584701915f2d564cec88f4e0392b24734b5a8f7f086625329a1c95906020bfcad0894b322a0bcc4ab934312b20bcc4ab970d20a625529a1c9fd12b23ccc18082ff21a61aacaf595a112964d0c17989572e1a2554701871f12ad380e701903f25dd380e18082ff2b42252c42282f324c607240e381bf03764e7491495f11c06434478395611e021d0cae3503f8dae43829e2cd3f179e59bc66e8fab2789608e5db9856a6d74dac4a5540592b25014179895aa80b25646f99405013e43444ad540592ae25643a3894b047e5d12b86d70d12b60b9c4ac5a3dadc2614a8b6d6e122da551ab86c1c9038e0714af5970d0e8e37ccd1e894b012a027c4a494050d3a1a843498959047e090c4dd982322aa457c4ac895b043641cc1e8906f2be21ebc42093b5207e57c48aa915f2b8a25648ac83e3063267949fc93e123ce6654782503f92ae1c7c3ba877f27be3a0496f8f04b047254c414976ca5bf255cc7f858332d6479aa02d5eb2e1a1d1cd1e894b012a501496f8952b3cb67940829822a80b2524414879d10294b7eb8687472bd607140e4895b07a2469c4209584b47b5c343a381c9038e07140df95eb347a252404a809925be5c3411f8958a5bf21244ac91552b8a68e4121915f0d425cb48ac895725be57148aa915f10922564d1c86a12e5a45644ab895b07a2254ca0283b3329641ac14f8951207e046489991c31c1a3daaa02c95b07a2254c871884912b268e434986a10d3a491caf8915522be5db43ce940522b254c44ab87b52a194b7e8d392490f5e1c7ca0f92df12a15cb622d972cb47b68f411f8958b47b1d1c424895922aa68e434e8693347a457c424906f20e61ebcaf893b525be25449f084af27e25f72d1ed31b12a55f7678290df08a214c296fc95b07c65d144ab5531aa62481c96f97dcb477) (ReplayFast.packedGroup 6 0x1d1ccd48745334e47441bf98b72be2645c839924f12a562dec1c8c9515c23e7493b92a124f62dac8f28bc725065344943928f072a0e848af895112aa59a43ef950d22123aac7ef83dd233a3c1466697ef309241dc70193c515f25262740d15f26721dfc740991728455e9e4ac871f12ae0e6c8aa4eab929a252421c8eab1e023a3cbd38fdc9d4f07140e381c9280a4cecc38809528ca2564a95970d12aa45548af839b12ae252472e991727be1eb43d59793129d645eaf89a0320e6491c87189530f5e645acf5c45133d561c64ad95eb2e1a2554a95894b108a071c0e4940522aa457c4ac933b074606fc0e2952112a261c44ab871f1d4e669cc5b87430e8a66a4ade894d12ae1c7c4a5884520e657c4b34911f247a61249148f0126163ac42b591a527521a1cb4f51a5a0e657c44a588451e0a408c25291a50f5e1f8434391a7129e3a8c7dd55bd92a61e747ef95bcb16f252c228969f0eee1a3c3438e871d1a52fab4fc94b1cc21144d1287769d4f256499d81c7039250148aa83a3129621140df81c52a422544c3889570e3e4ce4228915f2eba54acb8689552bd63a9c839924712a61ebc7ef95bd92ae2114be995bd20fa4bbcb4f4ea79296255c38f975d108a57c488f9423309248a43d795611e0a469c4a786250ada46948718687279146964a584a5234a3a9c3f0587192b20e6c8aa533b92b254844a8952b280a5c340e481c7038a06fcaf581bb12b64cec4a48ae3012a33fc4a586d722aa61c48aa915f129625644aa98b7073258dcd1a8957129a4c24bdf90732be24514ae89560a28b255c36b900322895efe4a9879d2f7d61c6640987107c64f4c22d84ab22126842c38cb7f1e723e7493b8b8732f22f1ca68915512962bdc5e789511a7e25544ab8d4f30e2255c8628d4f16fe3ce493d8f9d24ee2e1ccbc8bc725064a1c8af894b108a2bdc6c6895b1ad625643d787ad0f561e7466e91a7248e254c666894f07960f3c1f090532f265584b1b839321d225345b5981326461f548c7966f304633bc76b5871b19625548628b7f1e7249ec7ce9277170e65e45e39283250e45548af88450dae36344ad8d6b12b234fc85d9637346a0e4c1cf838506fe25345b598132d9e59bc8ce8fab29c661c48c78cdd16fe57c41ee97db26463334b915871a0e649244a990e31fbe5f4cade907d20ae4424c3892fab197252c42286d72e8a4f4c22d87450e8612acc6590031e015c8ec119722a6772dfc79c9521179e2544a9594052e1a25540e481c7038a4cec04a80a1013e2b847ce9277170e65e45e394d127f2256c4ac8fef2d0e0f8c3d78953249220a487197952b8e66529fcc95b27f241cc1f083dd2be225544ab8cff1b1a5e444ad90732be21e74ae399951fbe5432bc8cccd129e45548af895712aa414cbc8895512ae414c8aa915f0b5215d49b189550aea463c2d4895720a61aac8aa915f19ba43146a78b7f1e7249ec7ce9277170e65e45e392831ad6256469f90bb2c6e0e4ca26838506fe2daccca981329463204bf7919d2cde55849438fab29c65c8cc118af9108a1c7c811923d25394d8e420871f2a9a65acab0950d27be60cc3a399a927ee66547a58f050baa3b52bc8c94d2c6e4fdc3a388410e3e60ccb359560a677256ca9089512a565014b8689550392071499d968707c6254c924915121c65804bc8533b838e0724a02915522be57ac4a586d721c22564a95970d12aa07144ab933b20e657c442293631e0a4bbc38b9523247a218498e92fb310242ecb1b894d0d5e10cc7bf894ea6775c344aa89572a5657ac4a586d721c250140e4933ab06760cca1153f992b625544a9879d1052571ccca97951216253aae3d3f70e8e4ffa99dc953129621143ce93631e0a1c5c4a996011fbe438cd0187e8aa432104a908953267602544a488290f3a54aca02970d12aa07240e381c5037e57ac0dd95b72b8e1a84344874727ee493cbca90e324da4eca99dd5eb26e954864ac95eb2a424cec9fc81c503925014822952b038e256c8399381014256847d9824322aa0c9c9735633905e58caa90d5211292636442093f92b3a50140e481c7038a57ac3d687ab0f5e469c4a790e30d5645f4c9d952b31b254844a481c9280a1ebc4a786ab2b3a07148d390e322fa256c1e793f920e62b84a838cff27e25c3469f81c72bd64f8422d8af922aa253c8bc8bcd24ee4a845db8bc517b62fc493d92810d56256c66e83df07b61e746668d8d0f5e1eac3d6884122be63b418c8d5d12b20e6c1c88b7f2fde4c74c4e8453170e5e946b58811233a65e4b9e9739275e5622c9dc95922aa0e6c8af86d3263a6274408930ca7c357ac9ba5521abd602549ba533b838a0724a0290452a5657ac785933b10824fe40e281c9280a4114ace952b038e57aca9093e1095a1eb4c9d95830e8e3eb4cbe894d0d5e5ecc8048f04ab0757ac0e494052a42560a99dc949012a252cbb1933b27014f8678597092bd60724a0295832a433c2c42086a12a4221043d695690e8e58d2a90d70910261eac98e5583837657ac0df81c703925c344aa940527f26364ac1884127e20714822959d2a5645548ac915f0da65484352880b27c24ed4a0595b4ab073c2c42099632b8e1a4c344956122aa45648af94cd2b6563664ac93f907320724a0281c722a94326864894ca7f35c34c808954b3f3252c25786d533f1)))) (q (q (ReplayFast.packedGroup 6 0x25547199117032e41cc4aa895905e60de4b7a831922a9445e4ac8df312aa3824719895b07ea5f92704c95b07ea37646f08e0933d938ce4ad83f502a605540e08fb320dd6036666927b178e2f0cb9e92832e42603acdbc2972b4266da945c95b031e5a1a6f9c95b12ae25641fa8d6b1aa24e6c93d8d8d17f2254c6f98141029a054c0aa894d16d62dfc8c78f9f170e45ccc128bc72506541cc098bc32e4260ac942928b301a4a2c6f989591c125354719895b273649ec0a0894d231e05345bf8b6b1f3e2e1cc128bc72506541cc098bc32e422fe4c1592852bde33fc4a9895705e60fd48b98cdd02ae332c6b58d511b1a445c69f965510823204a71982d12a6256c4ac8df307ea59546408841222e34fc9cd927b028225348c7814d16fe2dac7cf8b87304a2f1c941950730262f0cb908bf930564a143ce95ef19fe45cc66e8157199635ac6a88d8d012a2524414976d323a25244a6924f0d72253ac8ed91d315a253cb3b890b0aea64149cb84930d72190ac16c94b15ee4dd422d8bcf315a59bc6ae8d5f281e5fcc46894892c463224a5d9127251a5bccbb3982d252a339464a913d19ee0e64ae094b3274256646798ce119a2606c89f894f30f215d47a58ae2b01b25546a0904b301a5954640580d9c4e60327a5cf4b0c066682798c94b0dba3cc288bd5ef12b6255c4ac82f31be60fd40e08141129a254c88b8bcf179a4dd41f180952492253c4a490e309265ed288bc95312b6255c4ac82f31be60fd48b98cdd19964e6c93d8141129a463c0a68b7f16d63e7c5c39825178e4a0ca83981317865c845fc982b250a595464094e306f23d8c64a8ca1251241dc94a8cff1ad63634b3797f31912449c64e976719ca33dcae08f2d274256646798ce119a2253c5db926931c54a2e4ad939b24f625646f98141129a463c0a68b7f16d63e7c5c39825178e4a0ca83981317865c845fc982b250a33fc4a9895705e60fd40e0917319ba332c6b58d8d1fde634c5e6973d2fe657dc945894f176e5ff49348c8b222e328c8938d4125125bccbb38309252a339467b95c11e5a4e84acc8cf319c23344b2a8c811ec644fc64a98e2a51725646f98141129a463c0a68b7f16d63e7c5c398252a0e604c5e189570382256c1fa8fef179a2f5cc6990e32e7a2544179939b178e5c84af7927b250633740ab8d8d17f24a2c04a9374a51734fc4aa982b2fe657dc94289530f3a33fc8b9894d199635ac4ac8d5112ae25244149601318e5094945895512a61e744a4960110522b8469f8cff22e625348c78b7f16d6332c6a8857122525e5492786b70d86391457c92b71916328c89392892de65d9c94a8ce5227a33dcae0953f274635746af95972936233c43b97051f621b7c77c964ea5173d2c1c288df1902603c7b1928b1912503c64a98393059391642286dd095e437c2278530b16f604cbfe4df392a659544a9917319ba256c4ab895905e60fd46f991d1316e0e6464a839b16fe332c6b58d51273649ec6c68bf91902570c1c189551a7e25345b5918f1f3e2e1cc128bc725063e6c7229483031e67dc4a88bcd129e2edcbf9890b1782654c6448cff22562f5cc15980f293e4a2ca719671305939164ad939b24f625644ab82f307ea37cc8e88383129a463cc5b839b16fe2dac7cf8b87304a2f1c94195c31a7e2554640895322e633741cc8c95199635ac6c68bf91c8a252c57b884f08b63e4cc098bc32e4257bc9ba8bcf2cde58ec4ad939b12b2255c17983f51be647441c1894d231e62dc1cd8b7f16d63e7c5c39825178e332c1cc8c9519ba254c8b98c812b86255469f8e4515ee3e4cc09894b08b6213c5fc927b25063e6c6b58d511b1a57b44c589492be650eccdb97c912a249248a890e32c026684a078cff315958eeb1d930cacab57bc3ce9654a61b5fcc6448f9b3056538c64a8ca12512354467f95ef301e60b474d9671293d39165fc895b273649ec5e392831f3625641fa8d6b1aa2363404a8ae119fe3e74c098bc32e4260aca718ca12512389cbf9980f191235746af940f1c8a60b26f9c95912ae62dc1cc839b22be254c4ad82f307ea1d1c6f995ef0f3a5db442088291292090c04a809913163d14869894b26ea074c22d89511e86468474d930d204e4c9c1f19415023a537425587212492652c7c3830527220a84c708f811c763dcac5bc95b12b20fd44ab82f322a93a068689352ae8759e4ba159e189261452a95c747047e52da753cea712b157aeaf589589d4f08fcb6055eb874608fcb595871847e5ad2a90d26322be0c94914588bb116252ac55d07312a5605e4a592ef302e62aaa32d01d21d1599e839924712a61ea4b33533b8d5e253cb618575090e46baa02c1c9038e501499d97a71082071c0e49405267625648aa839b12ae0724a02933b038e5c344aa946522be54843d687ab2f26253aa90c1c503925014a90933b30e257ac0e3970d12aa02544a494651d4e33fc4ac952b037e58cccf08c811d021d0cc5b86a12bd661c404a8949038a071c0e494052a42254499d94652c6632044ac99e1072a0e848af970d12aa3a9c4ad8d8d2a5660e464a8ae11f3a49dc950927b19fe35ac40995b70e8e66a43a299a712a633348e88b6b20e60dfc8f295f107ba2f1ca6896690fbe5fbc9419287251e41dc755919d1e0a4f14c2494991c062be2c5bcd8d12b625246b5895912aa) (ReplayFast.packedGroup 6 0x64a48aa973112a541b68db944933aa255c38f905320da17a43ba97092f2e66a2836c94f12ae414c420982d2ac21c7cb348e372f264bec92d887520d95cc6cc390d09c6f253c784862721a268bc71d8952a2bb0e8cc94998b1f66254aa6cc1ef029a255c1cd811f05e60f8cc3994d902f2457471b807900865cc2cebc94d1caa394446f843733ad56deaf686a903a138eeaf890729f0f3e8c1fc8f1caafb2c3c58694852afa5a8a9cfc38506f20e0c4aa894d0d724e7aca5ce672d0144464a786b9222163969f698e4acbb256411f965ca9bb0bccb43578b91da1b6c493978a9e431b5c493891711de3c8286bc95107c6435ab1dd63b12a550563ce963bac766382986c45b0dba3822c5bc45b316d58ee99e90cca6431b7499056718282423a98cd31923993be647889569f633d141fa9258a643116c4249320ae0b056cce8549b96fe463c99953a3b2a660aa722cbb732a56686a248f62a6ab253c4859354b27f1fccc9f4f4ba68e4bba80cd0ed13964062a46c9592bd6272ca4653a1a03a40eac82d2e31fd960f60f6983cb15b0e441cb8964af4b5e94934524fabe243b2b69d6d312b14f464aa9913337a4f44b145355929e189c9aa56d18e3a5b42cd7d9af1e793e0e57c894b129251d47c1591d929a10cca5f582d8e3e23c4b35528d9cd268aaa96c71f2a595a360ef83f1071a5a32944d289251a5c9c65054f7a9ee252ab2acbb732a563f64ab891d31fa66e2917c45b11e216cc98e980b90921c6cb848774b06723c4b0253738e0658a2cf2c9591fb2655acdac959074667facdbcf9d1f4d382625798b7909e14c2cbfc9590706675294dd3cb2ac1638e79a97e6b01b255438188b9236558ceab09632b3ef2fe4cfb97f2ac331c6cb0c582fa90a618cc179128a6672e1cc125619929658649998f00b2db2b8ca4c4e39b3ee3eaa8d9d1b312a95b5e4a4882909aa5b5a708c94900760b2c7088e38b01f090c9085523a4c60bcca915261a2be689a994c6d3265155561229554a13f254c84f882b24c1529e0c794a6a24f4ae46444ea59d3a3a9482f53e7a2be0e6c2d485f4a0cf252486f9066ae7b07ac0f98964ac5358a44aa56a7a2be5ad2714d15f2b7d5826348869310255ff69e39238aa0f210438c87de9c671c3c37b96d0a22f20a4bb64df38c064832a45c6dd095e522a9cdcbdb17e158be2c0962ea7bb2b8c7ce927716fe2e1ccbc894917da61ac9ee96e130a63e0a9fdcbf912b24fec0a08b6b1f3e05345bf8b87129a463cc12895b273637cc0e0815512ae0bcc1fa8153176e2f14ca9982b129e4a2c5e095732fe657dc93d8bcd12a245e49409285222e3ecc0ab8e331a7e33fca8398132ffa255c4ad83f505e657bc4a6894f0aea469c871895719ba4a2c4a88d511b1a256c9ba80952b422524786955d0d7255ecbda911d2a9a12342498f01293e333430f96091c5246729fdce331a7e445c4ab895b12b20fd41798df325162f344a88d51273649ec6c68bf919fe57bca83915524ee0e6c1cc8b7f170e4dd4cbc8095013e2f1c4a4928317b64fecc1592852d4e1ebc3d5879d0f5a33344a78bb7178255ccbf995f72e7a2fe44ab895b12b20fd4179928b12a249dc8aa839b16fe2e1ccbc8bcd27362f1c5ed93fb3056253c5db8bc12ae65fccafb879d199a49ec9419285073221048af8d511b1a386c78581972ac241cc93f954d2cd6337418c832916da1f4c6ae92071f4e33bc0ac960917224f9ab9ec94d30261ae4aa693912ffa5584a5e8f0b2b423f64973997d19ba0c6c7ab8d5d233a5822b53c95712b625641fa82f31be64a2c4a8950724ee45541cd8b7f170e65e45e6939b178e2f6c9fd927b250657bc1cc9375012a252404f80a1108232541cb839119fe38cc69f91171ad635446c68bf92c663204b5382971f6633747a28f0b20e649fc1ed83191aba5cf43a3881b105233344a78bb7178255cc893980f302633b467781d903be65b2b9ec95b273649ec93b895712b20fd4179915507362dfc5c39979178e4a0c9458951179a2f6c9fd8bf9073232546b58d8d32ae604cb9e9126ad4f25644ab895b07ea0bcc8aa9633190249dc1cd8b7f170e65e467f928b12a235ac6a8939b1b1a2fe44a7957b2d4e065c7a28e1b1fb23c344a6981325ce65f49c88cdd0d721c8418d8f57297a659c6ae919d1fbe6032b53c95912ae256c1fa82f322aa0e6464a963319022fe44a7928b24ee0e6c5bf8b8732f22edc5e095732fe6322464e939b24f62f1c9418951179a2f6c9fd982b250a538c650928917ae5a9cb79957b26ea21041cb839119fe35ac6a88d8d20e6469c93f8cdd07b60c9c18c90e3079e57b46ae98e30e8e206c4148ccd2ece603c6728ced19de529494d82bd32fe259495e81d9316d638e4a7895907ea4b9ccab997d1dfe253478585752f6a5c2481485011035449ec1592852c663204a718ca125125fcc64491272de632744208cff179a25446a8894f176e5ff4abd9269257a5c24c71881b318220a46728ccd2536603ca52997e9c67445c4ab895b12b20fd46f98e331c1266dc0cb97e4b36f2564af78e091c66256c1fa83d105e64a2c4a89073208a41bc3d78297336e3c2c6ed99b506f208fc10d91550e8e457ccf2884126ea25349da8095129e25249b9954d1e021c649ef9833284a1604c05886d10f248ba88bc95712b625641fa82f31be6)) (q (ReplayFast.packedGroup 6 0x555c0cc8e1ea8e704d47c186a31252256cd0b8c8112b25234cbf895728e6662412282431e8a60daa39da171902256c7c1948d0e7624a409a997f12ae25641c1803b0d421a4c3518955306e063c0cb819912a2386c7ec90d12fc60bfc99f954f1e0e440422e94732c32673ac1bc13503ba075c0f781f712a21cec4a588491e8643642c693d311e2116cc1b93910946647c7338e652d153e0e7c199ef12b665e4a7d972315c63e7493b92a12c222f1c9fc916d309a4e2ab91cf8333de256ccbc972309ce1aa44a8861d265165e60c7895907ea501496c5723b3de53ec5718f9d24ee4a844ad894b2e4665e45e3911522da5b6c4ac511592b63e0ccf7894b29f62b8c7ce927725425c8ccbc93f903ee025409a81dd250a38e40eb83f512b167bea7d8ae31f3a49dc9508b6b23ca4fe4cf794fb15c63e7493b92a116d647945e393f9129a1aa4d0b8c81222a187431386250d2e1a6c5e794d127165b7c9b1986ab3df252c57c947529325134713938ab0d742c4cb153638ebe1d748da5115929a1b5c273932a9f0753ec5718f9d24ee4a845bf8b8732f24fe44ad8f8329f62b8c7ce927725422dfc5c3997927f2256c88a895326c616a44ac83f530d6256c9b1895907ea16a43549405222a254ca7d8ae31f3a49dc9508b7f170e65e45e393f9007607740a099ef176e4b94c4d8bc132a6075c4a88bcf271655645eb8af727b961aec09944d17864a149c58e392ae659bca6e8bcf3066255a7c1c94b1f0651345e1938b2ae661ac8a196db12b1450e5bf894d16d6463c8a15363a9f62b8c7ce927725422dfc5c39979178e4fe45db99532716613471394fb15c63e745bf8b6d1f4e25344ad92512db6256288ada1731b63202c66c43d0ebe1d64c66514392962be4a3a9142a9f7136cd0b8c81108253ea9a6c57525de1c1c485888aae3f16a4a12971eaea31234ba855178e7e1eaca8b4e4d9f8a41fad11c94d0d52688acf2cb871bd260929d1d283274559c60ee9670a61f4c3c5fc93f9178e3d44c158bb732a53e6ec158f50a7474e8c7a85a17929e685c9438f9b16da3e7c9508bb7178a654c8b6961112b23e4c57b894d2db6256ad0bcf9b16da3e7c950927b25062edc5e24f9b9f364a8493b8f931e722dfc7cf8b6b15ee256c4ac83f5342e617cc32819703320bfccf24f9ba4f62edc5e292831f364a1cca98bf9129e45b44ad818f1c9a253c8b6895b031e2fe49a68929222a55345fc894f269a2564494916d12b6063c04a81f12db62dac7cf91e529363e4c0a69a1715f2075c9b1884908b602c482d906d12aa0de4173969133aa455499c871f12ad445657b8f93280a49dc8f2949b25b22daa726cae31f3a49dc8f2949b16d607bc0ee8135280a075c1fa8958a0b721245fc8959029a249449389290d261a744ad818f20b61ebc4088fef1c9a255c868915522be558488a98a8a0b725640a6895b17f2416c9d5915507365e9ca9c8956a0b7416c424895b031e5ebc780895329ba255c38c941ea69b45b442084db0d5216a4c4e8959269a256c1fa818f2db62dac7cf949b20da2554173969134714d364a59a2d08b64d3436b8e952302189427f9709206d4a767c99276a89b2f1c5e19720af5f60744148f352e125ebaa29c2f328a545b64a88bcd22f24e6abc8c0d900de03029b1d3631f262be4a4d8959047e0fd40a69929213a4d4c4a9895721a2661c4a8861d0b1a2474a925363929a4d8c8bc8bf12f2225626f4d7cd1bd259e48b6536392a22534b6d8958af235b6c5e68bdaacc312bc48e9660ab8f085c8ad59c7a03a14ecce353f9a4f62f1c941572392962be4a3a8f2aa5032f344a8927b25024a0c8bc8bb9178942e649494b93129667ec94999ea00716cc36b9002a4d749ac85c57db992a32747354ed7905e136ccb1565bacb62532ae8d0f72e514c661c19318a28b23c4ad657819cf65e02bdfd4bf1cf63f3ab4fc7490eaa4302a11d61528456506478964f1eb23c1285cd0b932814b764a68955020a04ccb4e92dd23a95a6e478969aa34b3a749775631929602540f896309e2f1adc78b4eb1a9aa554aadec7471035482642290c0a0172534a1285a90d5250a4782843d20164394a848385241168f601e803b23695376a6e895aaceb457c1cc877ea9d75beca7596753479645e8a986771fbd5856b0a8774a78b1cecb995217892219a43f99216a917522c4a84eaba4c64552bdbc94f09225eda71bc9510c3a1b5497a4e6b9cd6606abcbc94b012a3f1c84654d9abde136c0e557c59e0215a4be259ab92b20fd4cd552bdad8668babb4d81b2ed25c9c95e535792b2055485054079296501c9ab8f04a1b3252c27084a927a55ae648e96b8a6033fd47fb88f108a64c02a43c95902726752954cd3f1a864aa44949486a10f2124843530fa5423ce47cf927716fe4c3c5b55695a3164d92794c94909b63ca29f6d3ed2d2a3bfaa30d46121b15c463ee97109df31d1cba25417ac9e27ecad6506dadb605340f783f5012a075c4a694a90b5241b4a0b95ed129a05341fa85e3236e5124cea8ef8a0db5b6c4a694a9029a0fd4880906d074664a44a9998721a24552836d6db129a52a42d4814d03de0fd404a81d7282e57b44a79101108241b442096db129a253c880814d07ea52a42ec86070bc61784a6c871f20a65e5c38f814d07ea1d1c84e96691c6e5c22bcbc7752672) (q (ReplayFast.packedGroup 6 0x53544a591d324fe0cac19795ed20e6481c4a99509129e122cabb90fd28b262c2713c94f0926242cbda53a38e8e08fc4209614a15b1fb48a990ad0c2247e2a79c8f10e3e1e02b20d6f52c8253cac3bcbd722d155c664098e92ece52ec64e99bf2dc23224c049570ae5b252c273972cad3b25544ac895b05ce0e2c1e8821b2d965a74c3b8299028a5f927c9cf93304a5d94b1698eaaec34a745c3976529362db4c7550ffa1fe254a8ebc94d16d6463c8eb50ff8e0e242c87f9760a4fb49f49d14f9ba4e24fb4941916d1f354fe693893ed250653447cd53d1a7a22562795d29d1e555d9e65b9766b18332dcc6056f3996e5bca944ccb5318157deafb92889c5f57dc65154e3a9c64a22d0fd4e319453eae5f78faaafe72fbcbf94f399e722f12c05cf39178d49ee79c927aa5434a845e253eda5422f1a938d2a124f55266a4c9270a4d352649344fa5a9322f0a7cecf9d1f4949de7ce92769f273e4c7d25823870a457c8e04e339c663c02a74d4e93045589eb138954a6334c644ac5905b20a256aabcd57927d963966ec98e4af8b5f54be25695ad2a256272dce5b30154cee728933a9c5725444ab8e2b343d486611f9218b3b7676c4ac5719ae32253acfad70933e960063129800b2eb65d44ac5857a9d2615ac86d90d129d38c67188e2f0642479a990c4cf2641613ec278958aa0f1eaca835871b0e22562714c39b1c514e969d28958a5934b244a451b1920e46c2b2cc2f12cb13df67338f7cb1ff63fc4ab4ddd8482377292bc7a124ad56a6ad48948a42f129c90b5757814209140aa9756a8c351844a45943a032256ab46c2c92d19391e4318e46a47b211491e54ff8f3e53faad3c1472b4d652e72f994aa8e75014a398b6b1f3e4a844a6994329364fe4713965f28e62dac7cf92a1129a650ca4d93f91f06256434486a10d2624a44ad9a1719022be4424975115c63e74c09944d17864a149c58e392ae659bc8f299c3179e58144ab4e279f26604ca268e2727155d46424845b12b208fc39d9949129a20bc21f9a0b1efe5d444aa93b91fea535c4ab87810e2a6502b2fda1719021ceca398f830d12650cca4894d16d63e7ca4d895925421a7435086931252256cb2f98131f263e7457c8ae308b620bc21f9a0b12aa5d44b4795c903865b22b2fd3f912b651345e19285271638e4ab9966f179e21048f293c5094e19a4ce1965f12ad5d467329750b387256cce183e32ccd47964ad88f112ae0bcc1f19666b2873e0c4ac947316d63e7c950869d1252256cd0b8c81029a650c4a58af71f264794843998906f20b9c9d28747048a090ccea91551e8a255c8af839507422124d1096672be23fa40f794f103ae4f6cc1896c932d9421ea39994312963e0c4ac814d129a1a2435086a31252256cd0b8c8112aa15d446f9363236a68f43a58753210e4b3c4a6895511be25640a6869d0d121a84494823f26a64284c8d83a32b72498c868895712a64734ae990e3129e15d49d48f4b2379574e165806b2ba54b3eae49580b4434fe4a268e272715574e12d9230a10f1ebc84359439f062564a398b6b1f3e4a8493d894d0d3a1a2435086a31252256cd0b8c8128ea44045db8bc52506650c7c189592202256c0fb814d28e6253434e86890d4224a4d0b8c8133120de4173824333aa3d144ab81d72ba615d446f95e72752675cd1099ed234e254c96790e325f64d1c9a655d39f0624a44ac910112b666241219a171902574c7c1895912b60b9c1bc94730d121a84d0b8c813442596ca84914b31b6254aae9d9ed31b6254aca1c9550aea237c8649363236a2b8c3ac8f9d23ca2f04ca992852716650c71c957329322be4ae987af109242244a98e6d2d79574e4aa88df0aea256c7f78957322258a44a990e3330e574ad10cf8312b20534494895b05ce45541ca91013312090c7a29a2103ee075c0ed83a1176e51cc5b59a1719021a8c3d7961123ca2f047cf92a124f62f149419953271655cca7889651e3253d41bc99d512ae2494493894d0d3a1a24350869302ee18142ec904d21e62fb45eb8bcf278e244ccfd8e6f0cc567ee84399fb321e4d8ab08cf931f3a2be4571882f210d5e2674d9788a8e751cc0ee803b1f061a7435086931252256cd0b8c8112b20504b0890352c223e0c4ac814128e62dfc79c86a10d4624a44ad9a1719021d1c122823f04aa090c93395c92e5a5b6c940884908b625640a081dd00765b6c063895123de60cc99095b512ae457c1799154a5034a0457c8f9324ee526c5e38e45309a4e2a81ad49732ae5ad481a895724c60b9c8af980d12aa414c85496db12964c248c38fd11f4d42a6cf889569f4f5524cf9572dae5a252aae4c95922be23c4ae49154ac233e0c4ac947316fe3ce44ad9a1719022db47cf8b872c223e4c57b96db25023e9c4ad89591f262bdcb6d89511f3a2b8c4178af90d4624a49fe93e521521d1c11f9983101e116c9909012a153256457b96db15f2525cc3689569f4f60945e38e45309a4e2ab08cf8312b22db4a398b7f1e721a8434986a31252256cd0b8c812c223e9c9fc8bc7176e2f04ca99285271638e4c268e272db642a49289a2915c62fb44178bd7179e387c4a5823f330643d43d797b09c3f525ccab96b512ae498c173915f0b1a63d44aa547383ba00ec7c1892912b651cc4ac90e712b204d40ee816d02e205bc0eb96c122aa) (ReplayFast.packedGroup 6 0x61e289fcc8b227d63becc394d4a48f1ea492350d7a5a2206ac58c94b108a139c36a9620a90b49a49609485303d59fe87198d2a15b07544d181d0af13252c22d978929ed521ea3a8f2b1d2e45a471c8bd730be2dac7d258739aba233c6af4e71ae6a5c9cb794f799f3a526c5b6566bb1d64b02bb0cb7f2ec16576ba192c0aecf63a4bb39727ae4e32726eecddd1dfd462e77f918b32b93a7e1bc8e9eab8f0a14ae34f2fa2be534a74fc285042e099a906c9491e0a509421c943d0aa648327b0c6d70b52461abb6d5ed0d520732cddc2df073208fccdd562d87ea0b9c1b8523592aa15d448388dd2c5148de91b85e724695d96a84857512aa0f44b8057718e261f82c7fc957245663fcbb85221a442255a7cecf9d304a5d94b1699b6b20b2edc4a796a52fe645e45e792c0a1db438c8764ea9abe2449475487e0a34b469489255ad9082508a892d5f107c648a2a01d403230d52461ee83e1292157eeacc8fb919e553b64a58af7295e53b274bd8251e9e3e4aa8ed2c11e9e49a2712d8191c4a5472c64c4a531913a4e4a78e9312b2256c9318e9707ea4e22bc9c9531216484a74bce972f2612b4afd4e9792b625641fa97932bf63a5c7478e951d26449480e88a51142227c931895107c64a2c0f8818f12a6494c8e3890b337a689c4a695ad2a1a3d1cca58fdeabf757ec451889f31024bea749d26312b23a4c4a999052c262542c82d5fb2f26228c44f84ad31024bea749ce9312b2090c122895b07ea228cafd889f2f26498cc828951095a620497d4e93abf65e4c4ad88a3113e3a4c1f18951095a620497d4e93913e228cbc995fb12b209141218e930f5e1d1c4ad88a12a1a21049d1976d1ec23a7c3da87b32bfe3cbc413966b29064b8c7bc8950acd72284bc995fb2a1a3a7c4ac889f11464e8c42095ff1376090c1229125203a256c4528a1f2cd639c4c39948733aa6634256894d02a2249c97d8571251a42b2b35d26324922284bc995fb2a1a3a7c4ac889f11464e8c42095ff0fe21fb4b358243048a449480e895b114a218cc4092fb1e1259fcc588eff12a2435c493811d1e8663bca8985f90b6e4d52856d0ad0c26595a9aace711d1e3a544ac89bb048645549209509061a4d544a79719235e68bc74e971b0d5657b44a698e3007609448b191db1ed245bc03a85f31f02114c7b98f15299d39c64ac839b33153a4e74992fb1ce268aab35c8410e8e57ecbc988a31142218c44f966b1e6a39dc3db950c9cef218c97d8f351d26210440d55fbabf608fc4ac55fbabf62544bc98e771cf2254c452991324c64e2444f89590732689ccde894d340e47041c28e692bf62544bc984a71efa3c1273bc4ad25f539e6bc995fb12a2256c80e9125095a4becc8989590732498c73c894f047e4554b2e8f632aba689c4a683850aea528c4a4961b29a939e6bc995fb12a2256c25692fb1e0e55747a255fb92b2498cb09895b031e644c4ac839924c657ecd138e79129a229473b91452f2660a497d84a1095a498cc898e79129a254c4ac83992bf639dc8e0895b07c6492418490e32966689c80e88a5113e287ca3796290e0a3c14a128f5923f23d0cb4091c6b053498cc898e79129a254c4ac83992bf639dc3ce94b3344e2294450889f340e39a47ef950ca8df644c73c894d12a61e7445085711fbe5432afdc23f12b139e6b2e895ab227256c1fa8958a24b44944a5575b9ca25c24bad512590c2218ca38979312b2228c45288a1113e287c93191251146228491e5125a5f64494c89895b12b20fd43a38e791cea4e24cde85f10bee57ec4a6851f0c0625442ff818f25163fbc4a987a928dd644e4ac912512b60fd4422975d095e25440c7928b1fde254c3d490a510364554753823f259a055c4a69913291e60a2a37d3df2bfd688e4a688df344539a64a697e91cd2446a892c399109259aaa97d245129e438c2ba952ea9bf537c35791249cef256411f9388b24f649c4a653d1a47a4bea8c2d1852849573e9f694d0ac27256c1fa928aaf2725644ad83f52f26252c45188a12c26254c43088632f26252ca388849114254b4ab084572342498c94586dd12a1584e4279612b4171ae4d055751886e512abc9c95b11462284431889f2a5a1e74ab089531e0e5e4c7a284592aba68aabc9d79312b625641fa9263114254b43ce895325162544452894f2bb2218ca2697092ac21ebc42088a32daa5d4444f95cf21c611649e887811cee57bc26c946f26e207449de8949129a17dcad28ea328494f46931895b12b20fd4ae790e320de4a2c4a8894f1146229444f966b08b24f4411f8958a7a366f4d13938927a225347c491450bee21c488d85bd204a55dabc9c8a110c62184bc9952d289a1ebc3ce95612e124c744a9894f10821164a79886110c654d47c4889f114659ac4ac895b143e498c9489687325e47b41fb90e3102e4b443a6823f24ca0a34cce8269070a0e0c99e93871299556ecdb92c09e5f0fdc7975a23886e688aacfd59f272d5e4e4ad88a1129e2184431889f24c654b43d7879d0f5a55844a997931e0e556c7a2544d8f5a54b2c09c8410f5a204a9e2c84127895d4642088a311421f7c4ac83991146218c44f966b2ac13e0e4a886d322c9597e80e84ab095a252c4a881f1031e44cac58c95b07ea1eb44208f0905e623c438f8747047e090c4dd82451fb24e8ca9590471e8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x521ca71907728ea256488089532a423254b668c9512a2247430e8bcd0e3e21044ac8cdd234e0a6414b87af1f66384ca969159331612b48af97092846462c99751a79f3a3e945eb861d22f236346b5895920de469c69f90e3176e4d1ca28926930724674c4c98e9252a32246728c9d19ee606ca738cd119c233cca72953f255233fcacc552192b208fc9a9595f92a2187427384570daa657ac2cc953129225641c1813922ae3e24c2c845b1296661c88090d134761c7c71d85e92cd1582ecac93c2b0b32524c2c8959027257ac1c18f891c6e115c4ee92ef2c156166c2f894aac17254436a960b0c3a1c7c48e84af25366164b5c87f71dbe54843a39a19275a2494cc05521aa424ba2b94c03b0596086c96d89b92e51657eab084af123a657c806969d272e5e3a7c4c95912ae05348ab574192b2636cba0894d0d52237c2ba950aae832524ba0895308ba3e2417f830108b6252ccc3954125ae434296cd40525b13e267c489570e3e254c71d8ee122be17a4b344ee182724552ba0c9511f126402723c9510c3a129c3349236a89b2474256944cad3b5584b4e598191ce6602915c79d24113e267c4894d11be15d4354950a9f133e244ac581389da604a7c4c13922ad5c7672f8e672e395ee6ab491eaacd725345b594112cd5533633f856f21f93aa6ab491ea9db33b64782556992b205348ab569dabc63c02c5ad76919a13a5e5c38e96a65f254448e932e9d8b3ae47625985a2be0e8c3bf51af831e501496c570582325c14903516bb30e4c5ab59c18f2d65476e5e791da9d7b3ff492f9108b3c30b9cae1599fb33e4862a06caf71f26252ca57956f253a573c9ce940d129a2dac7d29a06aa4354848e64ed388b23b4a73ad2fb1c65444e88993471e0947ae4ad895907ea25648f584db12ae210438f91171cea1d9c3a196c30bca053426d88290f3a56f4cc4895533c2255c22e8ebd24c60bfcc49916b123a25344a881ef235d47ae4ac83f508a617b48f589510c3a255c48e932f26f225640a689531e0a5b94cc298b532022552c5ac71f05ce0de4b4898b534761ebcad65731a2025cc2b59c1ef280a075ac89c2e7322547ae4ab871f1082254c4ac85ed0d5611741fa81ef031e50142f484590bca23c4229845b129647aca469a0f2d661d1c121969d20a665acab08e3b2ad2498c173830121a21a74b558fb31e123aa443b99f4ad670fd44ab93f72d66662493190d12fee05cc4aa9223299a5ee28f5c45b1296114c4ab88f10bca11642f085e9280a0fd40a6871f10821aac22e894d2eca542c919944924ca47ac3a38243048a08fc7c482990f5e434471d996b2456508c46496f4a3d7255c38f9989239a4ba48f5895502e64344c8097b932d53e261fa89570d5667b44aa90531f12558434e9568a0874e748bc91689d532554a02818f07ea255c38f884109b61aac3528ea912963e248218457102255843bf8e4712965d04770910d2be243b2821c95512ae1c7c42086ab312657c444b994321da442491690431f76409481d4f8992ae59a4af88e3b21da498c9a397f69d474bbc9a057b9abe23f4aa85c94d0bc2542a9ced80927393bf677e97b8a3c739048f155a5b0366302a23c247288d668e8d990e33345677664499dcadfb52ecb7e539d979e2f5c9ce8faaadff086c1e88e14a067254c165806b1cf13da6c818f68b43733b41618ceeaecf5a946f49904b3bb3204cee595999126562ab8cbcf12a23204b6695712ece5044c828c88b3bb6774d0d9411258167766408c9d3436606ccee92c0a8b73f7c782925f1f8a516a8d7c79d1216124c3559405341e3c8c8d78ebf24ce40cc7ef87052dfd55d64a9821b23fe5bc46fc8e152ae9476ec0491daa6e36024c4156818fee5b52a37c2bf2a0139ee4489022b2275c5cc4a589392ae4f7cc494ea9b1ca40448d78f2321da46968d28ea89cfb39f4c8958b592b26624c5a906e9cff39fc73d91b8b0df4cf4c3e95b11fbd45ae26d882933c21e74485849312ae1aac2ba86430e3e445c3b3876522d661ba75ec4db105267843ce890b09261aac38f91170eca66a4cd3894d324e15d475e864330df61bc7ef8e9d207560a657c852315ed39a62818f7eb2b338bcbb3520b8fee482aaebc9592bae6562d03cbcf17ae25448b48fab1bd24e765db92c0b30b25643b9876f074666149ce518b8ca2193cb34515792b20bcc8ab56079206581aa19c95905ce50cacf0ce7d1cf66782970c95504364b848c55713a4c65c4ac89ce7b1fb947fe4a9821b07a247fa73cc95304360f449184e7795f23e4c5db8bc117ae253c4a592b93132618cc21512795f2252c64098e92ece55f48935647831e591ac92c94b00f203648404ea192a63a84c924f35a4d25bec64097d733ba44d27b9c6d729ed537e7298e5529bd5fde17382f32fee25528b8c60322e15f36beb96e12f9a5aa2b7eda092df93e067ef93a0abf757ec6a14f69a2f663a28edcbd73209458e1ef83db12c964ce4a688df2c065094c998f04ad2b1c6cb0a4fd39fa625426efc9591bbe376c09e9694b1c725341bd99caae3745b45dc9952b37b25641d199bcb43f3224d0f59e18d566782d19da3312a948661739218b45f68bc4a657eb8b525faad17c6a932915c660cc94d4acaf66dc96096fb192a5f5cabe9134a4bb376c971925c9bff25248088dff338a40b29aad6fb1bd2) (ReplayFast.packedGroup 6 0x4cf4a888f912c9a1e6c750976eb24723c43ba58bb92a662ec4788774a21764044a857779296139cbbb58bb870600ec09c92010e3e21044ad8747334e662499f97132a865444b9887770f2a5f043cc933d129648d42738efd2afe689425598a72e11472e900871f1082472c31286272e1223c43ba51cb908260b4900871f1082472c38f88413176256c3a399890e86442c88085750d5207f4c91895b0e8e662469f8b6b1f3e552c5718f9d27da442ca3a935f15f23e94b90988d1ad61aa464a8d8d1902685c67f973125d20dfca478ccd029a063cb599359176e41cc0ed83a129320f7486e8cdd340e561ca7196cd31d241dc6729299227a6214ae0909519ed648e4a9890b26164ba4a249922b177254448e98bb2e12558425687dea39723c43ba530b8e861aa493190d11e125c2498591cb0b163ccc863548f8aea242cb1387c3225d4d7e88592010d521c7c42084e72f164d7c2d88745291e4ce43be97630aea1aa44ad890b245605348aa912f268e0b9c3de92ef1e755d8e4a9976312a21b54257989b25e62494acf535fa216440490085750d521c7c420895b26be442c900871f10823bd494d895b029a1d1ccc4874322021aa438f88412e62063c97494c51c761ddc91e970926163c2cbae934aa537254494d941ea6bf254c48592eb26be3f0497d930b2396162c9e58f3303fa431cc9f9339029a455279dd263245964fe9af92fb25d61d1cb48993f25d1431e17f90d125c601ec7eb91330776431abaecfb332f53bd6bc584e70d521c7c42093390efa5d8c4a8929b0daa12bc90488130a624bcc77a8e8b2b3d5d8e880895b33163eccb9899872d964554cbd8fd91e4e4d2c974593fa89215d4354871f12161e749af8fc12cfa5ba498591cb112e64fcac8510b9296442c31386252e121c7c42094b6a217442c420871f2a56252a885d20112961aa438f884112b666248859763108260b2bb1c95b331248044a584e72ec62544aa585750d521c7c42081ef031e5d743d695df26be12acabf8f3b0d261a3c40c8ee933c6457c3bb932d2622498c71d8e02a6234bbc2ba86a90e3e4c4483091b723663ae476c59e39dd205349ac91cd2da6498c7bf93a9266a3ddc48399e2aebb05344a5954b240215d4354871f10825d749758e5b0f561d0ca93915f267e1df490489250d425b4c7bf8ee729b64ea49598f76aebb4bec2ba930b1e0216248e5510b92a6242c975935f2616442c3a2975d0efa05349a5933ea2174c2c2ba8fc125f616248e553119296139cbb189510e3e210446e88d726223bf4c50957ea453252c776910f094a3cea77ec94b0d9a4c4477e9228aa974804aa5894b221668ac38f88412a564804aa5894b22161aa4c8a814d3366396c3d587432a4e4cfcb9286a10a0e3dfacd9d30b0aea4bec7808589239568ae4a584db0c4a189cb6197092ac2549cb92868b09fe4daa885c5b10e8a442aaa5d2012a96136c3549a2b12a64bac88b87452d866432d15c95103fa44042ba86a912b65cc4cc39a2b13423c9c7098f0d052e5b54a5191b50a0666cad15c9510aea1aa438f884112b645548af93390eee68ac3a387432d2266a4b6191d126761ebc14b8fb325c63c2c08c8e3b2e1251a43ef8487203a43c491c94cf08723bbe74691b8a6771aa4cbd933b26164d2aaa5c4db0aea1aa438f88412af61874c5d97092a961df43ba8eef2ac223b48608ee70a0a20c4bfe59a592ae47accd251ed88a214d4704587792a22f348bc98769e5325244148f28aaab086caaa5981b30239dac97d2d123e140963bb8a170ef5517ea2f9460b41f011cd07510d86e60e548e94ee186ee0f5c1678f1eb40f45a48bc9a06aa9716c4aa55201a3d64802c95c30124b9648ec91934726164becc95595db2ba5bea96bc74733314bf649499d4a36324948d858b3870262ca754cea924014ade57192b6ae072554485970325de4bf2a6fd90d29be5b0ac31d8633302610abc7d6e12975462e8c598e8ae4f4a24b9398c0b3032c3c2a98b0cab33565cc398966adcf3fd4b738f04a3eb1aa472f8e6723e94aa664a8f3522ce4afaa72cc9532063d2ace5c94d0596672aa28d2652a85462e8b496cc9cd7322c64e8e6aa2b35ea495f51a7aa425f5ab3cd67929d1652e5f2994b17c537be6f78ded2d51548672e8e5f3071521e7328e673071379e6f28de72d5159e6b3c92b89e9763a4bd49958a4033c944ad56d5848652cacafd81d25d63c02792cf25031e657a740c95903323a02792c9513202657c0e191569c474cbc7118f24a36320b48d84e398942120cca355d1a67a5382ce5c03b3396086cae85655a7da595471c50718cd241c2a77d5c11b1a53ba96cce631cba46727c4cfdf0e0a427aba0d15332cd657ecaf894d0aea1aa4ba08f8925d63b4c4858627091618e2cafd95f12924b644a8595fb2be6402ba0c95912ae05348ab595f92b205348ab4f8988a63e229d1c71f27456166cdf98529f133e244ac895312921c7cc2c94dd08b6252cb988e3b0bde17a4b3454eb95c666dc4a492c129d561667c4871f30b22534354857512b225244a982cb12a2187448e98bb32be252c880974124c60b9c18090d11f6601acb0d901d1e4a5b5485591fb24024cf48718f4b24595d0666689492e8251cc6408bcd15c649dcc2c8b6b1f3a4fb48b68f89129a15d435489513176657c4a5917915f2)) (q (ReplayFast.packedGroup 6 0x403cb7a91190cd23c3c1a293af20263c143b592250eb21d5c8da90bf2bad39e64a982cb1cf142ae67095212ff53cae7c98f4f1e5543564aa82a521aa42aa85fc95512a60f44165821b23fe5bfc12b824f04b2452cb20950901b6010c8a091d9030a46da6ffcd431bfd4356787843d21aa42faa77d295278644f4a775005a4e6358ca0dd41b1f4551164a694450ade4014b2d50efa1de3dd2ab6d56d2305506e89c91829bff35044aa8dff283644e48c18fa31e364a9ca9f904b1a9d52666a18dfea54b325494797a929c541d66799074a7834f04952575ba782355aa9fd53f254937fea9f8d56b347339c67c529999ca4a62941cce519f149c69389282a4f749ec94152739b1a49ca93acd8d24e9460e6c69182a207440ccd157f7a4c65fdab68d6d11e0137f66fe8dfeae3f1aa4b8f59219cba6482740c9ad1d0139ee4498e7aac4f0de4b134ecf8f5e3b3a705ce0b12a1519e3a19466b0bf617c4aa593d827264f2b7fd6ff12a55336a66894eae3b1aa4b8e5071a0e22542b23d64712a1688e173895a9ee73dcc4a54e519ca2688a729ce532eb5639604f98e49cb7396472d4ee187e63b82c59c3ef316547d68fa894ea92b52544ac59bbb37625627d2cfa529313aae7938eaaacb304ecb2c4f7d9cc23df27b4cf6929c93e967ce8fa4aea7213cba953bf84224efa711c951123a388ac7cd6a331f1478e8f195329e573cacc12536fa0ee4a5ab7ec34b11a25224b7e579bacb64ea4bcd585f8e0a23448d64fbf909e1df2705c07b1c163efa7fbcff70bde1dfacc8c39b220266448aa544f92a22474997944eb2433994c90520192b24804c2f936f2a2a4fa4a46895a9c0f0e8cb8b91971c0d5456a8b95150e76604c769536fa6de4804c2f951720a654d44ad93e9027246c449389292f725454c2798ab308e211436b99df21d6622c25590b1266254f493197112d3e4822a9ed3e930be256c9b799df2402545c82995352f72611c42290eb095624a4a9e895321621b5c74d81392a2a62accde8f371c761c7ca79974d1fe95a7eb4f875b2365677ec23920130be5ee4a8a936f2a2e414ca9a895b27d2677ca3682ff060243448b58f092a7a254ac23d20130be5ee4a8a936f2a2e414ca9a895b27d2252ca36804d33be0bfc18090d122d655047848953308e1e744289662b3bf4804c2f97b92a2a0e8c494936f12b64fa409c99df2176064cb8258ab92520bcc84e83e31e6e62aa9b7d20130be545c829953512b64fa44a898f330da62bc948894b263a3c04253936f21225baaa33c8410e321e02c2fd85f27d252344ad585fa7d267a490093e92362256c8d7895131e6617c30e86d326f2116c48d941cb0bf4fa44a5895712b60bcc1fa985f0332065ca33541d8dae1ceca0e884112a263cc30e8e0926f224547aa943920254de6a4593790bd64f128d7c3f5235d4246a3683f52122617c1238e80b3bf4fa44ac8139074667fccc399df12a562ae4ac892933be62aabdcc95b12525ee292ec959074604e4cde91d3336a091c0af925ca7d348044a686a90aea4fa4a85944b329216a421e965b0bb2178c2ee9007129a1aa42ba99d720a6545cb619020a00f256c4ac992912a6401c4ab82f32c25401e4ac89510c3a63f40a683f522ad4086a9a932ab25b01340a782493259542e9f4895924022534354857533ae237c420873b3026256ca2599490b52542c810843d2cb6404c4ab85e31cca0e6c1798775204e1c84780900730014fa64ac9201129a1aa42ba99d711be46c44f989271252256ca2585a92a1600f4b2d86070bb2178c2ee93e921f2414ca8b8f011e1262bc0a6963f12b20e8c02699d1023268148cb82ff2a9d43e64ad956912ad4fa64ad884131b61cec8108953204e4fa44ab96c321f20bccb099774ac7f252c422963ea40348044ac523b8ada48ea900d20112b55b764a982cb04860e0c01d8fd92a825b7403595e8adbb00ec4a982cb2dba3ecc03594c32a1e098471e91faa4030fd40a6920122ae255abdcd7b91e494806900895b291a3772848c3f530c937766ee814d12b60fd44a6920121222474880992912a60b2c2ba86a9047e0e8c4ad91552da64e948ae92632e624344723806b334622e42d49590b347668c8de509192b60e8c4a6992912a62544b98823f07ea42426eec95b129621146ee83f51d525dda6eec95124022534c948953047e0e8c4ad9a2d031e0fd49a99405203a662c17f8f4d1bb948064ad9201129a3f041fa895b027265fa7e0d901240225344ad89512db6256c1fa92011296414c7e08953129a1c7c420895b1d5252dc4a584e7070600ec09c871f10821d1c3a297092afe544496d999b267e5c4cab095df0956241c99e97c10eee4cb4cb0557f9296139c1c181390e3e21043a3970933364cfcb8984ab0eee55fc3cc87951df93f06900894d070604e4420895b0f3a4bac7e0839b05e6414ca9a91609f8364044a89201129a256c7e096db12953f06975884120a660b47e0520192b60fd4900510b858a497a900c95b240205348ab4f35a8223cd2900c71f1082480488586250c4e5c244788774a217442c8e592010e3e2104c5d91cb24021c7c420992312160e0c09c92010aea1c7c420895b0e8e1d14cd39989267e5c4c7e587772f1644040fe930aaf174bac3ce890b070615d435488411296139cbc58fc1314e689491486cd262a) (q (ReplayFast.packedGroup 6 0x37ac048958f1c293c0e4ac970124022554849894d12b60dec4a5946d1bda656c123813931c63f1c4a983d1009a64f478192dd2282550413790a3203a4a426f6c95512a60f444a68ded23c64b747d94e1592a601bc4a6837b0272252c0268e1520a2084c70782c105764c5c08291d52c2e0b540ff97cea6cb24a49b251e392a6255410c91e2ae0348044aa895321262534b80993d2e8a424c900895512a62534b80895912b646bcb6e993d12a2247430e9093240225544a6895902720dec38f8841124a249c49496913476474ccc296152b3e44b2b6ed93d12b21c7c420904712b648044aa9093129a0dec09c884112a65b7426d8ed732c65614ce592d12dfd5b76900895512a6256c1e8894b2126253409c98e306f65b744a8861d327a1b4ca2756ddadba4b6ab80c7470e764b6ab6ed5552dba0414b804deb9bd66852c9ec95b12ae424c4a68959240225541fa993c9c3b1c64761509392a648044aa895b07a22564173909305960de4b218e1d074608fcaba8299052e384cb164e1da40225544a989591c3a424c1bc95552a76256cbb286a907ea256c4a9895505ce0de4b7a884509ce5b2cc8998952d221ebcac281490326430449292fd23a641cc4ab915f334a57c492f871f1ca65854ad68ee527be48f476288c929b65a0c41c883b1d764abc95892ed1eee48e434a9232aa7721144ad82e712a218740a686d507ea54ec8aa95692b86457c4ab874704861c7cbbc96151c6e4cbca5c95032d71424e4ac895b07ea424c4ac946b1c3a2114273895b2402255417386a912a65b2c3d78299052e62fc92e9821124a249c85c8de30e8e3cdcc9590c12d0e542441085a92cb641342ee85e10bc6176474d8fe32849424e4ac946b1c3a48044aa909312a552e63d799eca12725440a683a312b60fd4849824705ce42ec1c2984f297212bc36a861d108a1aa42d4986d12ae480c7a287af1f664114983937f246e4024a84979aa8d73874900895512a6256c4ac82e70e7651acba2961312ad51ae273895b12aa254c1e8946b2b1e249449384e708b65072a35c95112b60fd436a861d12aa0b9ca35994526f138764ad920112aa2564173895307a238741d198450596590c11f957505320a5c70992cab08b61144ad894b12a63904cc389591c3a0e8c900895505ce1aa4c9685a91c0e48fc30399d102320fd4d02592da40225544a9895b12b2390417383d107ea5d5291fc297330e0e8cb2d950932563ecc8cb923f325a00f48725845829a25626f1c1fd009a0e8c17390b91c0e378c0a48119325605e42d498449c8321044a581f712b2256c1fa8e410f5e25649188e1d12b6254c14c82971c26254448e894b009a0e8c900895522c24644af7861d05ce5a44770858d2c12459480e90972f9e037c06e82d52972474c8869093336a3d14a1398b904f609bcad390731c9647a47e351618746252c4ad920112aa0b9c4f9892922c2424ccda83850e8e206c41081f712b648044aa8929309e249c4928951123a187402686a92e1a1a84349858d2b4e3d5c8b29775216a19ac8594e4192b2256c1fa8e1d12a62564720814d12b1390690089550746424c12392029c3b252c4ac920112aa254c4ad83d1108238740fe8e410f5e0a5c165821b22023ecc97181191c7e01bc70c910b240938fe57c8959240225544a9895b07a2210472082cb12963874cc382971c7e4b845b58f93253a2edc950995317820b9c1bc9643043651cc6408cdd3316353c918871f192a51d467f8ccd1a825464b548747251e3fdc83b90f71f1a00dcbf696411e7a481494a80af227a2b8cc4692a31f4a681cb6698e927865704b858d6324ea506c78e91831ad644e2a0dc9291ad6506a71fce4110821ebc918871f0e7643043a78ff69c83256c4a9884124621c7c900895512b20b9c1e88e4105960de410d964323fe5bfc71f96410e8e00dc7c690f71fed390639d8e1d240225544a9895b07a2256417397551296661ccc5884124621c7c35482cb2eca0de410d97012c8647fcb7a96ff2c82390406d8043239e04e40a483631c263dbc87792e6a39f00dc10d837905ce473cb8b8ff70f161d443a991d8a39f3f648e796ef0f1666128ecd1d9030a46e270ed98b108248c438f894b12b648044aa895905ce254c4a8891d1c3a1ebc3ef84ad06f24404b7a8fb31e165c2447897e1284538764ad895907ea256c900895512b2254c70e906e9e9f3d3c9994e1d92aa254c1e897011c3a255481999dab317256c900895512b20b9c4a99613331538664a9806f1c324812cc5d20112a6256c4aa895905ce662c14c82971c260e6c1fa9154b3172544918998b0e761874420871f1fee1b4ca27517586f25bd2918c5a92461510e939941a9cf3460c7d1523192ae256c900895512b20b9c4a9961312b625649188953052e0a6470983f512ae455c4ad5231a40225544ad8953246201bc73c5231a40225544ab895912a6662c91894430426480e4ad82e707ea52e4cf6544392a625644ab998b2462510c4ad920112aa0fd44ad82e720de52e47a2598b92b20e6c4ad920112aa0b9c4a983d105960de410d90331c7e3f641fa998aa46348044a989550436254c165894b12ae25444ad920112aa254c1e89231202201ac354895905ce480c30e917521aa1aa430e91750e7621044ad920112aa2564173895307a25d941bc91012472) (ReplayFast.packedGroup 6 0x64dea4b9937048a027cabc5937a92e0914c9b5a0f8142683a756c9491aba357ca07949f11a23ab2852c9493082612cc2182150a6a51028cbcc95232d3b464a494971052660a756c43920cd4afe4a88bcd22f24afaa65c48d2995469e66e91a6a7fb5b84b524dff99123274c0d8cd11ed237faa03c94b0dae1a84a03526995c225244a58af7295e49a2afdd89725e257047968d5131ce60fcafd508d88ba423295cd2b927fa53a2c31cae11f3a2f045eb894922d23eacc319268b3032be45e78ae1336e2edc960895112926604c2b4df38a6a0a346f9504189564102bf2c94d2a9a1ae4420873b2af650a47fa9733208e277c38c90131e025f94756911ca4ab0cc492a53938d7215d431c55f3abe6133c9c95431899e50c4a6c5835b06a252aa15c61d0cce1614a154edb9db63b44852513792a2129c3349136a0330f2c1ed9018b37324742c686d33371668e478871f2e92160c9318e3b32d55f9e44796d0b0bb6174bf353bbabe613349dd5a0bb4162532a50d4a11299639e96298e6b12f625ccd152f199ba4a628d3d1c9234e4bc28d7d2eb2d35420e8af97489f43498c82b58ddab424ec2ba9c4ab2ea55dd65708af729da5472c1ac5353069564e4a88f012b26161cbba5015a02a63729f2d2a124e1417e252905ea45f556cb7d57f98c1e5fe2aadcb7f2ab5670657099c1129151ee5bf8ae1129a2db4cdb947aa26b2b844a4894b15ee44d2a76cae129da2522bd1d7a31e0943d64a590f521b248baa3dd2c128f64f92ce0c94b15ee52bcbd2513ba2766702ceac4db222d5eae49497aab33f3254c1596cd1e9663a4b52994b2975556e4a68b6b231e556a849cd5f210a22348a24e6b9cd63342ce9c15333a55a5e2c196969ce7116c88d9652a51b0a5c14c94d4a90b34fca7294eeb16f133436b98b6a7cb2b844a493e5258162de2528533316d44d6a579134a7cb4f9493494851cca44a2badcd452eb5600e17f94d4a3db133c36e91ec9d173a2c7ee58ad99da33bc15e82c33159456664a915922695ceeb9d894a9d3325244a5845b099e212474c51a7a34e66baacad99112953a664a589491d325652cb2d59b32ca5294c0192c2b3231634478845b0dba40c281cd5071e013de693b8f78afcb5534be25197b206465ab77c28b2ddd3fe66548cab0f3260ec7fc9838b2bb6824cae52bba78654066768cef294a0afc3fd950125753efe3898fbea577682495d4f4185fe0c047a05a018f3a6802a21d70b252e566c89e8d43254e354c6b294429d036564a774f41a1a63d02cf2c3cd1e3d588642296209d9321143ce8ec8b4032474d0054a989063d1a900d74326654406c7894e49ff33fe4bef4f4f9e9e3e7284dd09b220248044ac94a930d9573e5e795cf33ca4e6a880d10107ea2562802c56f2aed44068808956aadb161cab054a9831e52a2afdcd51254e255cafd92731a7e55b47d14f699aa2255c66e8f69278657047968cd119c24012883d68501e6441a9d6d59f275937dea388df69f6b140c7da510192b25c9e0a69156b1a70f447d998d29ddf3bbc8125a018e3e2104d004dff99c237fabefc6672fbd562e3ce95aca5134a24ac59726a32f5cd4738958ba2ce562a802d5fb2b3634fcc1f904b2009426e4ac920107ea426c4a58095277a06640fb8ff3232e4404740509ba402252c4ac809507ea4ef40a681f71fe6066484d97e512a937feacd8dfe9ddf3a1c777509ba1362564900894b012a07dc7f983f5277a06640a6903912a23ffca26891d10821c7c8808fd933223d14868997d1e1a5314b34858b2e123c0494687751ce659a2946d28d2bc9426e4ac814d07ea455c4ab556da09655b2ab4d0e32f69677664099dcabf733746a88ce133465704b8592a72bf6510a83acd5112ae4bc4b8592a724e63e8c8c191391ac635946ae8d5f281e354c1a68d431f7241d28d3d1a7258563e63fe82bf2a0263e2802d2a3200957ee6a889571ac635946ae8d5f281e354c1a695fa9bff35046ff520192b625641fa920112aa256417396912ad225341bd81392136424cccf974533aa255aab4c95907ea48044aa895905ce5a44849909b32525d14900895512b20b9cb48909321361e744ab95691f41426e4ad89592136420c8d7894ca10725641fa920112aa2564173969121261e74420908310261a6c900895512b2252c84d915305ce5a44849879d1082420c86091013312090c971992929e2684c1bc86a90e3e3afcaf892491f8a0f3488650838d3a256484999291296210490089550f3a0b9cb4890c121364404cc4824325c653c41bc86a922a61c7c75f95f124923f141e6970d221b0534d1d9155221a1dd4b0a83a129ea117484193a134463e0275fc8410f3a4304c9486a90e3e54343da87b31d7e508c0a69a3aa13725641fa89592402255484d894b22022534cc4824330c9426e849920112aa25641bc915312a20b9c1fa879d0e3e210484d9929123a5a4486087b50f665c74ad6814d347555a64949568a2a7256c4ac83f512b625644ab814d22ad51164a6944511b2454ad11c7b51d7d424e90089552126688c4ac509392b62564849894d235e64f4c3690932e02252c026993d129a48044aa895b12b204e41bd98e328da0e8c85e93651bda3f1ccad8f031bca57bc948901d04fa428a6f2cde52126252c4ad920112aa25344a997291dae62cc1e8996325a2)))) (q (q (ReplayFast.packedGroup 6 0x35448aa81411e4e054c5b5911d1f6666dc5db98092ab663c4b7d95f7191638bc73896032aba08fc7b192cd1e8a0e144aa8d3f19fe4324c7c8e27335e32042468ccd293e3a02b01d1792df6322c4ab895b12b20bcc8aa8153176e252435c97651e4e050488e8cdd25162f346b58c952fb64a24978988329065c6412194d327ea0e144aa8d3f2c06432471394cb233a60e46408ccd293e4f0cbeb8cd120eb4b1483a5883976e256c7d989490d7245e44ab98d312aa34fcd0598f91c4e32042468ccd293e3344c4b9882a9df25244ad895922020fd4aa6993712ae0bcc2d486d30d5e53bc8af8399129e5974122815523a23dfc932955108ba17c42c3957b28a35c24a28565d95c249dcc9b8f7927da44048c78b7f2f56256c4ac965d16d666dcc04972124e2255ca778399129e0bcc4a483f5251661dc94292a5179a2f5c35784db0b52627449389250c3a5d948bc86d322be593cbf5954d1ad63374abd8841233a5f944ad97ab12b2255c4a4910107ea64dca77894f10821abc26d85a9313a249c49282f325161874bb286d322be593cbf5835f0386054c83998d3208a3ecc1938955226e59fcc7c92e71e0a444480894d50e26567caea9675203a20443ef57e5976e556cc4c9197252a5f94af88915208a3d140cc8f0d052e090c7c7959324964744cbe8955272e567c7dd8f7f324e140427b920b20995f968ce8c95129244dcbf2943d307232046668cff1bfd53be4ad895907ea255c179915502aa25244ad89592f5644041fa895705e645545709277326e3de49f6918f16fe59745b599b730125c84bf586af0b5249c46b58d51129e45e4bb2861d2516070c0a9911d179a61dc83998d317ae4a14af88cdd176e255469f9137233a556cd058e27293e62646408ccd2bee41dccac8cff29dd5976bf589490d5e136c36985a912b625641fa954d12ae0bccb2e894f0c3a62749fb928b1f5a05044928927048a090c8aa8f4522be41ccb2795f1276a44dcabd87ab1e0a4eb4ac9510195c249dcc9b8f7927da256cbd5895912ae0bcc6b58d51129a0e0c880965d129e4facc9b894d12b6255c880965d129e325457092771ef24fb493897ab12b20bcc6b58d5112921b4c26d861d27ee4a2c7d6968d02820914121971b22aa33fc7a2915f176e41cc5e095f106320ca466e9877226e4db46ae8841222e501494292a52e6660e4666983d190241dcc5696cd31d259629f5cbf927f661ec9fb968d02823e6c5db93eb2e360914121915519fe2f04c56982b1e8a63c49529073232e0c641948cdd1aba5bd4d03879d30b9681e66694e52cb353bc69f965931a544064ad83f512b164de4ad895912ae0bcc1cd83f5029a4552c41cce120e955e64209709102550f64a48f7d092620a4a1e8f04a76b21049da89512b5a3c1438c9345afaa44dac7cd67f2aed41d66a894e7254641d493992c31f46460c89c8d632e1647246768cef294a63e2bfcd7f91291455e4a9894910521e7426d97ad2f2960ee713894caf575eac66589533076455c9a2957912aa350466e917317f22b8493b8f7927da2edcca9982b24fa255c96692a520ee412c5e0894f16fe35ac4ad8d5131064b348258bf91ad664dc67f9100b10725345b5918f336e620cc8294e519fe53baabcc94912a6253c249895712b625641798e27121625340a0915510521e74b1d5101a20253ba9a2cae124ee455c7bc93ed24e22dfcc1d89571ad65eac66589531aa22524369894f176e124c30e86ab1782654c9a289551a82412c9668c952af225345b597eb231e66dcc419a07250a4a9483b8cff1052136c80b97ad265632048618925124e5b348eb894f0926521cb038ff8a3af63a466e94eeaaf325244ab895b12b20bcccab874733a94d164a4894f0d56254c249912f1292254c4ab894d1f5a67528abd83b12ae256c4ac814d22ad664e4a686af297a664cbca583b92b20fd44ad57a3af46254aa33c2f328fd5dce4a9890b0f4a5dcaa1ec9490d724474229943d2f5a15a4a33988e9ff3253c7fc983b0a924d1297bd04d0be93a1674292f69bff3374b6698e9278657047968dfeaf575eac4a751518d7220a4bd957ab95c249dc5db92a112a645cc4a8895b2f56063c0f88bf912ae0f8c5e78ccb1aa225244ac8d6b05e60fd48a88fc519fe20a4a2e9579129a2dac8eb86b929a22f049fc982b17ae3fbc92493fb216e4ef47938b7f2ab65ecccdb97f328921d5c66e95f71ec641dc64a94e5252a67749e18cd11ed257046708d41288555e67d695f3222d64de4ac83f505e664dc1219956af5725244a9894f09261aac4ad895712a20f8c4ac97ab05e655e44a699d509b61e74414994f1e5255343a3874333624664b618925124e063c4a988290f3a25342d484930d563f14924920f1f7a5eccc2d91850b822554c8b8642aaf3255c4a489532f563eb4cea4f35992a3cd2c8bd0ff12a6124c3559927297e512446b9265322e5832a28d0271e015f3664a98792f9a4562bddc1532b853cd679a9158af67254c2498f572f663f82cd7c949129a1ae42ba911d341666bc8ce828b2c065eeca249450a3bb4774a5e4f3188aa3cc2909c27320f15836b0692129e2f505cb178f049be7113c6f9583baa42521cc1d9345272e413478b57f988664d6a8c2c6010c0a4612b7ecd5d1abe503cb7e4f2b9e563de2838d0712ff23c12a3fc23f28fd) (ReplayFast.packedGroup 6 0x6156c2a963a9d1749bc735527b9e9e49ea743d80b24f53d3e7a7980a9d0b3a5cc054fdd8a6a3f72c82d3713209386e9e1989722e6386a727cccb1c9d651e26d84870f5a651abc0d7811d0a17da906ce5f2f0248327d4c9530fde3ea2bafd7812ebd516ea2d89529cfb39f43bb8e871d1549e64a5884f2f11451e80e91a8a477066404f81caa4ab0b84c69907302764952c16c84130595fe626c97f8af533254c6092952f52504ab9fcc952ffe5cfacafd7ab1292124c975890b32be5f5491d4f319e62252a99ac9550aea252435c97ab237a4cd4977843928c151bebe68de91e695a1e1709686a94b41dcc8c995919da33bca52946f23b5417e4a5853320bd62d689f98b4a33f2524267919eae4345ccb904f81ad2a3c129adc949105257cc2e1935ab147628c7e24f13908225443ce8f131f023f7c92f9646adaf1c7c42689170fbd57f64a486b90ade1704afe8f04a057252441484d520565b5ac44d0e312aa41ec170832323cd393e7278e6332c939ae64a8e6a9db720a44a44e4f9996254cacd8e4f32cb3254cb2578d92923ef4bc64ff1a236276c7ac52159292254c24997ab1fbe3f8490a90e31fe2680c76d4ff19292124c86f8f051fe218c4c4454f78e3e116c42794f7228e3d0c37186d120d2628283dc90b20f63f12bd5c9592f56255c4ad82f324f2584c4a85a1d9bde521cd0e57ab92a6255c4ad895905e649e44a883e32f56252c4a4818f07ea3fb492487a921c6133c41499831da225349c4994f1292254c41497ab1296133c4ad895712b20bcc93c8951031e0fd47f687a91da22534afc998307c6492487193ed07326684d139601332663c4cd693fb23b94fb6570927712925eac4a594af15ee3cac9f6927929a249c44a9895b12ae25641798951031e0fd47f687a91da22dac7ca894d231e4e74942882933064e245bf94e92bee133cafc8cff07c649248718ccb1aa2253ca7284930d725f247de8ead22e64dbc66e93c31bb634fc1bc980732ee66b2ca7c955129e0de49fa84930d72653ccbb915f1f7a437c22d856f2a3547767a191dc9da35eac4a5895b12b20fd47688956b1e325344a589492bf24384cd657c992921ae4be4573fab4a5ea4bb45551b0365ea4b064e1b999a5feacd6c94d284a66b47825975a72e3c142c086629bb7570479692a324e639447c34dd9a54e5fec738d27319c263967d1959b2306500474456f399ba5bcaa65c94f091a532ca4198f89ca35c2cbd2d299230549e6bd5943b1291501e3519406a4d7615c9358c8b24f137ce21c8df29d9339847338ec89e9f49dc7a78f789d2f5d8494e8e969d13359474452759ac649d294ccd631d1138be6458e2ea4e735ac9395735ae6a4a62b79d6f3253141de83b9298a52b5cd494a58c1ade64a5294bd735252d5c86b799296b0136024b905769aed26302b06d76919a5606ec0d8cd2b347668c4ab59b98c3a66e2a60d4c12c193d064e58f40b1a7634c4ad546787ea519aa65d4cb129d57ce26d95f2a8572474a155775aeea6702841c3992105674ece98958ab9f573c4a857dfafbe253ab10d62112955476a8e97a49cab39547284de19bc26392c9bd285254949f6c15927d254941364a685a91062208c4b3904d11ae649abd5d7ab12ae256c4ac82f3326e584c4a854ef92b22554ae1815531294406ab09578b26f256cbd5895912ae0bcc6b58d5115c249dc4a4993716fe3de49f692712202463c1fa94ef17f24fec9458bcd2e3660ac942894f22f21ae4bb28e711bb2376c12281552eae65d470d90492b8a65f464a92a516d6255469f9029336e682c932843930123204aa8973f31e211748cb9603290664345db8ccd2ab66774a728cd12df64bc4c4b94e7254649cc7d191832272358cb8591a719ba3382b01d28b2a9a41cc0e595f11e8655ec81885870b02580a738d7ab326e53bc4a7917915c23de493b93ed12ae256c4ac82f3129244041fa928b2e3649c45fc982b250a2f34aa6918f16fe35ac66e957b1ce2457c1cc8391072e32549528bb7178263c48cb990322ea520c7a28199032e3c3414b82431c364e4478092e716d6556ca0b977d064e0c6ccdb96fb15f23e3c9258d5d19165f6c4aa8d3f21c60f2c1e792893416389ca2b97ef25e23204666919d255233449e19074a2eb39c44ad89592f560fd44ab82f320e60c648ba895912ae39c41cc895b2f56252488083f529de457cc9b894f2af635ac5fc82f325165d9482293fb16fe2b847bc8bb7178263c493b93ed2e3660ac9389285254a465c64a99031c5a255c4ad82f320e60c645db8399192a3374bb289490d724a2c5e68ae102820d5c793815316d65bd4a5e99b73416677494492f1310538b60e58f431c5a0734864895712b62564179907306323574194839919ba35ac6a8894907065a340ae96f5315a33fc9038e2731a63334a4250c9a192169cb849391204e116c57c9179179a556cb7d8c8b2fb64a245b5918f3416389c6408ccd2cae334467f95faa1932b847bc927727da5c6cc159271250a4a945db8bc131e2465c64a990322f22f34aad96fb19165f6c94492f116fe2daccdb89492af63374aa6964f285e620c7859602a2eb45d44aa5603aac25c249da4e7192ae256cbd58959129244041fa94ef19ba64dc4a797650d7245e45708f7924ee4fb4179928b2e3649c45fc982b250a2f348c78b7f1ad6)) (q (ReplayFast.packedGroup 6 0x42146ed54cd92a61e744a48829129e253435c95db09262564bd598c71fc257f484294cd1bb656ac6a7578d92b258944aa82e706f235040c78949129e254c2499005129a1ae441497ab11e21c7c420975f15c249dc5db93e525423de4ca9918f16fe2daccdb9371208664dc3ce8cff07ea45cc66599772f1a438c7e29a0307c64f7c7398cdd309e353c842998132bd5e36b1289552d6e25641fa837905ce65dc6a0818f1292253c4a98493200a253435c88292f5623c438f88412ebe2b8493b8bb727ca4a847bc9953231e2dfc5b599b726e2410cc9b879d19fe576c8b98ccb318e3f84afe978d210a160c2b794cd330243f466e94e51d8e64649e196831bb6544c1978d4eac4b063caed81f11292253c4a98493200a253435c88292f5623c438f88412ebe2b8493b8bb727ca4a847bc9953231e2dfc5b599b726e2410cc9b8c950f3a33fc4ac91731996431487f890b2c02389ca6f96252f463204c639547179e3c4c5fc8583299a556cccf97672df65a0c9b78e6b238e633c03c8cdd2b825a8c7278f2d2fae4f049619273258e5e947c355fd929e25244a686b912a6124c9078fbd2f6657f4abb584f8fbe5914bef86491eb140164ac83f52bb625244a7895309260504414879d200a08fcc3890a12e8e613cb1b96a721a225549318199013e242cba499c52c76455c713987b12a140164a9879d129220a467f895902820e0c5709277176e4a847bc995307ea576c8b9894f0926332c9f297ab0e3e23c4420900510825eac47889530f3a2524414895902820fd4249818f2be64ffcade8fad2866655cb5a895524c60bfc180890b2e925e54b7b99b12c7540164a88bcd22f268049c79169326e40144a9894f12b225247b399011c4e0bccc709154a00b25546a082e7286645543a3824504864e8cade99d50efe3d1484295ef17f26714b52975929ca4dbc66e93c31bb6353c1958fc5200a68a2aedc95b12b2576c0a6894b12a6253c4a483f510521e742679983213a0e8c90c89551216631ca4693532da625349319334a13b25244a9879d12b2252c414998307ea576c0a69989213a2554bcc8949129e25641fa89530f3a252c41499832bb666244aa90ff1902124c86797ab218a053484e8d4f1a7e32545709277176e4a84a578af71e56654c8b98ccb27ca53f44a68b6b1c4e537c8c9956f1f4a50345e78bf923b664dcab8941326de6574c678cff1bb55e664a89799307553f64a48953129e242cb00895907ea576ca7e971312b2576c1c183f528a65eac38f894b109e25244a789530926063c9dd94a71cfa3b044a9894921be5302a53d5ed0d56529aaedc95b12b2576c4aa83792fea08fcbd5894f129625244a9849307ea65bc17388290f3a133cb1b9977129a3fc435c8fdd24295306ce694c0abb7256c4a991731292253c87f8c8115c249dc5db92a1129652bc57b8f2b32a64f9494395db129a389c5bf94ed231e4e74a718ccb16d6615ccac936f09261ae4485857521fa2f3c4ac97f5047e5eac1fa879d2ee6517481594df329622ec5fc926f226a62d496298cf23923cb474c93b91d264d0274cd7ab218a25646a792a324e63e1c8c192992e1634fccb788732e91576e4ad97f512b2576c1fc987112a6253c48597ab129661b44a48493031e5afc414879d260658eaa60cfdf2981576e4a9894b2bb62522bfad7ab129e252c4a4895309262564ba2884f0e3e23c422d87470eee5fd41fc8e992f56252cbfa9383190232545db8ae1129252bc57b8f2b28762f3c9c792772542654c5bf97751f565b349f2928729c6253cc36895322e6124c66590c51e96254c4a7890b2f5625644a597452fea0fe43a393f724c6256c17394152dd240b2a0ac95b12b25eac4a597452fea1d1c1fc96b512a6253c4858949092620a4a0a4f4b929a2dac35c918f225e4ae4b628f4b282651bcbe6936f258a633c8e48f2d19fe566c9e09275258e33749614e9992aa0de474c89592f56252cba283f90e8e406c9fb4e99929a1ae44ad82e732ee3fc4414879d1d325d62bfac94b1292576c4a95275af5643144ac975b24ea3e1c94c91829bef5c246fb51e7b1fe479aabecae115ee49a49aa57f9929220a4bfc595d9cd65fec6f7948732b951be640946eaf9b2f3c4a893552f9a55429fed82b27f9379e5e78951176e253c5708e6b2ff637bc6f394872afa5fd4c25926e9c9f332c7358ce11c9d5e96bad97a4a13333fc9c454fd92b20e0c09c933ea6b75b349ad58fb9e1263ea9add91926b5657ea72994eb06b1dc43b4881a9f435eac4aa8959029a56bc7d09352af3325244a584cf129e2554485895907065c4c99f9798b31b256418082ff07ea683ccc6579992aa5e644a7894912962124c1a93972f56124ccaf874508ae53f43bc85390a66437cb8190990ae63bc448c89132f0e43f2ca7d07727134f0c6ed4ed19292655ccbb94bc9fdb5b349add8f71bb54ff6a7293fd333d537e4a789490d72254cbb988290926537abc6c94912a620a4bd584cf33065e34cbb8ff09fbb252421c8fdca05b252424988292f5623c435c894b1d32133c81697c9233e5c0c2dc8ff0a05725244a98829219e3ef4bc2902b272252f2981c949099e5f2435c882926065eac9ad8fa12c6d68a64a991d3248e58ea87ac6d311e243d2a3dcbcf176e2be4a3d8ae11ef24e3c5b6894d16fe253cc4c9a293301) (q (ReplayFast.packedGroup 6 0x3f7ca86903b1d7a38ec74e97f6aebf253c4aa94ff2ebe5fe44a484931e56389c4a886b91216576c4ac97652f5607c489794830f3a210497596c3276248ec05090d132fa41ccb1487bb24bd53fe4a4894f09262564bd58747048a090ca7f8f4527fe445c4a884d92bde623cbea99c51c695d7e4ac894d0706253c4aa890b1e561e744a488290926576cbd5975f2e8e519c8e691d122be638493182ff06024344ba4933d05460aacad08f452d3237848fb99c51fbe254480e97ad123a1634aec94d8aebf25644a68383129e25544858f2b0f3a252441484932f561c7c420933f239a4744a4a98e124c60bfc180933d2b425a64ad88fdf2ebe57b4355908f28c55f26af686ab24fd518ec8089509e57256c4ac894b2bb6253cbd58f2b02aa054c7d9986d2d96252ca3189591e56053479397ab129e61b44ac95db269e53744aa97651292133cbe4879d1052124ccd188f11ce6467c7e58e3a9e572b8493b8bb725422bdc4a4894b295e3cacca993e5129e518c90d8c81250e133cbe497ab105257e484286b90f3a2564cc1884522e6124caed99e112aa34fc4858e27225e25445e7948329ba353c67f88192d8a60aca7194c522f63e849818b7f2ab62dac95c9355343e44fcbb492971bb633749e154c5abb625243ce89591052660ccf0894f09261ae44aa912f2906389c4a894dd099e5f24bd595f925de242cbb2871f298a498c7e59341233e4cfc76054c592aa252441484cf2bf21e74cc197ab32fa38eca62911f20ad518e4a4879d12b220a44a59983099e253c24997ab129a0e0c0a099e112aa518ca338ea72176457cc709263267a4d3cba4987d0fde3f7c86f90e12f5a4654b1e59e1b3c22562a31c949129e124c414894b12b225340a083832f561e74cc1933f28c6255448591cd23a26384931986ea8c75eac38f8949099e1144a319024abb7256caed8949129e254c24989592f560fd4802814d30aa254448e9929047e486476d858d12aa242c713894d2292519cb89998d244e1aaccf4861d2a0964a6c2a89512bb640140fb8959029a0fd44a4894f12a6124cbd5871f32521ae4713895506f20b9cd1d88290f3a2104d0096910efe5d64bef948329b2206ac94c959200a05341fa95db12a6253c4a4894d341e20a43ce884132525d3c7b3895533120844ade8f45286164a64ac8383029a0fd44a496c123a61d1ccea998cb0ab576c80281f712b205341fa8953031e615411f992912b20fd4af55929929a64a49de923b014243449a95855831e576c80281f712b205341fa895322e625244a7849319962b8493b8bb725425eac38f98550d72669c5b58f9d32a620a43ce94d910825eb4ade935d19fe3d9464097273312353c4aa8d3f218a389c8978bcf1e265b149c7927d333e3374ca759a7b0aa063c4ac9005029a0fd4aed8953129220a43ce95f3108256f49ff99a733126634a6f8954b0ab063c4ac900507ea25244a7895309262534414879d2be62104ade998930aa5ad2802c95907ea25244a7895309265eac802894d0d7220a43ce9625047e5e044ac9625047e33fc5709277176e4a847bc995327ca253c802894d231e2dfc5b599b726e2410c94289490d720fd4aed895322e6332cbd5920d241e242c4aa8d4106f265bc17399bb32ee353c66e90e31cc6399ca148ff132e242146408af924ca538c74f9919305e376cc2b960aa1c725641fa894f12a6576c8029625241a483c871890b12aa0b9cbd59a030f3a3f7ca86578192a21634713895506f265bc17396b732ee5e04afe89091206254c4a4894f0d72124c41497ab0b1a5e0448e97f90f3a2564c6385ff1eb658bcbef86cf117e5f543248feb2001631ebd5891d12a61e747ef950ca41f254c3ce89491052253c802894d0d72124c4ac97ab241e3ef4c638fe126f61fc43f695470ade43f433b90cd24c60bcc17397032e96255446b88dd203d43365db8ae1200a25244a789530926253435c856f2aee2f3caad90fd0f3a20a486689592c4a08fc1fa8eb515c249dc5db92a11ef2654c9f2894f200a25348c78b7f16d666dc9b89043250a6264afb89592c4a08fc4a98cff07ea45cc66597ab129243fca6f8c8117f26564b7d936f316a633cae08f2d1d3266ec74999a12cd93ad64aa837932de66eccbb974b28523ad476698bd1ef64ab4435520d83e22524414894d0d7225641fa84931cbe39747308439241a5eb48cf8f292bde3a0c7f991891e4e055403d911d1dfe15a4c48562592a61e744a48829129e40144a686b909265eac38f88f110825d7cb128951123a6804a6694832aca4ddaa66c95322e62b8493b8bb727ca4a847bc9953129e40144a6918f16fe2daccdb9371208664dc665962512a245e45e6955b313253949b7894909261ae441497ab11e21c7c420975f34024214abd8e271a8225642c697f730da2be43ce8cff07ea53342d48f2727222fe48aa8fa928323c14735856f319e55dc6ed978d1f8953364a9894d12925eac478894f09261ae4414871f10825d7c48e879d309d5e361958d4eac4b25244a78953092640144a686b910525eac478871f10825d7c5709277176e4f949508f7932a6463c5bf8b6b336e4dc482199370f3a33fc4ac83f52bb645cc665818f2c4a25546a082e72f1a1d1c12193ff33aa53547938bf900f65d9ca728cdd26de4f0ca6690e31f8a680c1f193df1a9e) (ReplayFast.packedGroup 6 0x3b44aed976512921ae49a997ab2aba0e647498f6321424d5cce997191f66532cb3f8ea2a2ff22ecb17535392b268ec11f935322fe2104bd5871f2516353caed8951031e38ec5e78959347608fc4aa90c51a7e67846668ae124ee2edc9f292a1129e25245bf8f7911e25534cb599a32b9e4e3c2c4956119fe3374a9698932c6e68eac49cb6b2ab6682c7d58c81250a538c768919d3126646497d8ddb09564f0c73b99589da3252435c895908723b44301939ea2ff68ecb1b894ca517576c9458950b47725544ac9a3b12a245fc1799900a2ff45fc8aa9a3b12a22554c80915f25f225244a79a3b12a255ecbd5891d10821c7c4aa95db1d260cb418f832b29f260b4be288b320e61d0cb4a933f25dd45feaed894f12b24be4bb289490d7268ec4a8957b2f56247438f89551e4e05040aa8153297a3eccc1688f132021634a65917ea67f520c89b52f9b47625444aa895925f20bccc8052f9929a25640a097ab070668ec4a889552bb66404a4a9155048a090c1958f4520e568ee4aa95db129e25644a49a3b05fe0c0497c86b92eca4cfc12283611fb23ecc74192b903e2637403d8de120225eac4a7895906023f6478495db048a3ecc3a382f324c6063c420871f305a23c4ba4990120a64e8c71991011e0a1a74cc78f23234a650a95cc959267e2104bd5871f2a56252a99fc94f12b24be44a486b934760bcc6a782ff24c65eac38f895533c233345709277176e4f94950933f16d63e74ca992b9029a3c9ca6a8b7f29423c248c7982d11e25d24c8094bd336e32049b8939d233a2f3cbc7993726de539cbb38bf920a63b0cb84845b1c662be4cc0954722523a2a95cda3b12b20c0499f92b912923a0c73f82ff31ba47ac47897aaaecf3254bb3941332b9539ebd58955218a34fc4ac989729cd47ae4a7895934760bcc4a491eb2f564be44aa81ef2bb65d9435c818f0e3e4094ca389490d7210e48578e8d0b5e48caca3d94720a63b0acdfd38f192a5e3ccdf8de92976462abc7d38f192a4b0482196cd29ca63a4bc79898ae874a3ca718def290e5d0c9ce4e7faf5623c44a4933f2572253c4aa9a3b24c625641798e83031e4be4aed976503de39fc4ac82f324c62104bd5871f1292417cbfb92ef0bce62849e94e7f9296253c4a486b910825eac38f8e7f2f8e14d446e882329ed4ae64a48e8315c249dc5db92a116d63e74ca9894f12b24be435c9a3b05e6353c18082ff24c6063c64a97ab12aa431469f99e1199a4f945bf918f305a682c4789749320266dc6408bcf26e2410c96099372d9a4ae40f898dd20a666548ce99472e125d147198af91cee449caa3912926de49bc735989729cf539c9518cdd24e633847c391c91ca1651e93188412f561c7c4a78949090e651c31391a51e454ae65709277176e4f949508f9d32a6253c5bf99b726e2410cc9b97ab12aa431469f99e1199a25644a4894b15ee632ca5792b917f261e4a728cff1ddd4be6bd588f125f13bbe64a8eeea5f32564d1d830125f21d1c4a6814105e60bfc42097ab0e3e253c4a4877528f647acc6e952b129551ee4ac97ab25f24e8c67f9a3b15c249dc5db92a116da3e74ca98949031e2534af982f31a9e0c0417f926310821c7c64a8955218a34fccf08ccd27ca253c5bf952b305a5d24c80894b15f251ec8ce8bcf2dee618ca729053326e58cc9b78c811bb6504c6f398cea5f34cfc4a64eef9cd65ffcb60d89731eb5bcc6ed533f929e25540c79a3b24c62564179814107064cfcc7a96c1129257cc18082ff2bb65d24c808eef2be24be40ba817322664074c7d88412f561c7c22990af204a414cc6e932cb1f763ecd078fd2a5f32564d1d82f312aa64040a097ab07064cfc9319749305a253c0c798f5129257cc18082ff10821c7caed95f125f25eac4888917305a210438f89492c2a114c73e961f0e864094243879326923c0441890530b12259cc6e8ecaa5f363ec0f896f72b42414cab099471e023b0cb8492f9266e117482390d7287e09ac868912300f6591a777c95905e6498cbd5982d10821c7c4a792230b12558485798929fa73f4c86850af90825eac38f89492c2a39f42439708b28f2564bd58949328e442425097f6b1f72104bd5871f12b225244a5905f08b64e0cbfb8f052f821624ccd98fb1d8563d64a495f32f5657b4355927f03a6252c7a1982d08b64f4cc7a8e5b095642ba73fce7f1ddd68ee5709277176e4a84d1d8b6b1f3a654caed894f12b23cac4a486b9031e5eac71d88410e3e32544aa90c51a7e678466693e5305a682c4788c81250e53746a799a3320265ac66e8bcf0b125584a96942327be5c24c1c84d50956121c947894b15f239f4c31919d2d9a6464c7490989e572534d1dc9592f560e0c0a09a3b32ae1d1c0c795db1c76210438f8955305a5374cd1996b28461624ab059e192b267841fa895ab3c3256cbd588f112922564cf081411e4e0534aed894f129a5d9435c911d02aa054c7d98f2b05ce5eac1e89a030f3a1c7c420984f2d962562c27d84f12a167864ac8f2b05ce5eacaed83d13406086c1bc8949129e124ccf08747048a090ca7f8f4522965bd438f93ff222e68eca8489512bde4e8cd0099c52aee1634c4498fe9e573cac4aa894912b25d7c0a0894d1c4e25440f8894f09261ae489794831216576cbb290fd1e4e44743ce97ab0e3e210447894dd3346))))) (q (q (q (ReplayFast.packedGroup 6 0x39747329137094e66e4a4196bb2bb24a34aa94e4d8dba50bad17da2f012a50a60f8818f276256dc7939428a8135024af88e3b1c996876ad29a1d2ed1628ec51907e9d63256c0c782e72d9641cc14c8297033e3ac29ecd86d1296254448e858d094e44dcaec93d8a7134e640e65269a9c649a2b50d7fb23063384b508e88b1836304ad29388a45f2b8c917573da12a686cb9e536783ba05049b38ddf211e0ba4869544792b605540a98fb3288e67b26f4d76116fe25345b5918f31d65fc284dd09b12b55eae5db938ea4b7496cbd556e3812a57bcb71894aa8232bdcc758ae3129653aca088de92df62bdc4a592c130b2547274bce971f3a2be4a43d85115c537be5b58f9f129a5394c7496a51bde521c900938eb4770d0c1a2962f1f715eaea389906abb72564aed83f512b5576e4ad95db129e2564bd5894934760de41e8821b05ce680cc389353047e16347979637277242eccbb894d02aa054c35c97651f664474b5d99ed312a4edc89b966923cd4d4e4a797ab0e3e2564d1d82e72bb60f44d01821b06f24d4c478982d2af61d1c122824327463d14cf690730f5e0a649da94d525be0cac8e9557bb0e225244a7957b2bb668ec4ac82e72f560f44d01982d24462534bb286b911e216349a9871f04360de4cbb95c3238244740aa81531f665aec8459137065648848f35223af5660b4478858d0e3e256417383d13406086c1bc94350e8e09141218f4524463d1492a97aaa4474b7c9118ecf2b5961c6aed895912a268ec173837926a642ec0aa815331294d4e4ac95db3476063c17397ab07a2680c10d83790e3e23c49a9874720dd4d4eaed9a3b12b20b9cae1815502a66252837c2e707a241bcb4387af25be56b2d1dda3b12b24d4c179990112a949a6c8c9959271168eeaed9a3b24d233fc4a881f112b24d4c17f8301176e2f3c570987116d63e749c792772542654c4a7894d12921ae40c782f31a9e498c11f97ab12aa431469f99e1199a4f94d058c81250e4a14ad0814d1e4e5354aad99af00f63eaca718cdd3232376c9e1995931322f8c5f2994b2a8e1a0c38b88f1299156864a8926903e225649a982ff06025684aed894f30e22534bb289490d72063c1799263347608fc4aa97ab31ba414c2d499812b5e40a4a5191b724ca178c2ec95bb32aa5aac7d98f0900f63784b7295911e02404438e998f249e59a2cc0c95530e2576c4ac9a3b047e253c4a6935305fe49a44a8830131ba16a4cd797ab15c249dc5db92a116d63e74ca993e51292682c6409287231e33fc5e7938f05e6353c8628d3f33c233345bf955b1f56538ccc0895530e2253c4a49a0b19022b8493b8bb725422dac7ce995327ca4a1c5e7938f2ab63eaca7195db12b268ec11f894d26a60bfc9348951060263742d499af2f561ae49428cff2b42063c1798d4f24c63c84a57989917c62f94c2090f32a8e610c33d87172dca5d5c80a904d2a463ecc6f095f11bfa43b493293412a8552bebd58955218a34fccf08ccd12b265649b78ddb19ba4f0acc0d98132b24dbc6ed8cdd27854a16cca94bd1e4e6372934cae124ee2edc950987116d63e74ca993e5179e4e3c9348fab250a25244a584cf295e2bdcaed894f12b22534bb286b912a24d4cd1d823f1a7e2554cf08ccd2f56682c8c78c8129c639840a68f2706b22dfcb3c9959343e33fc82f957d24de2fe45f18be5308243cc790867b2a86413493290292466518446e96f8a0bf5eac862895905e6353ccf08ccd129e2524d058c812d8139864aa97ab1cc225244a584cf108a417c9779871129e682c6408bcf176e2dac9348ae12ade3e74aed8959129a5d9435c935305e6353c9319a3b218a34fc9b48b7f1d5e56bc8de8901120e337467f97f317f216a436b8f21236e5be49b557f3976e2f3c9c78ae124ee4a84ca98fab27ca4a14a7199e1199a576c4a789592fe65294cac9a1f1bb64aecb605369929e4d4c4ac82f330e22534730894912962edc5e78ae116d63e749c792772542654c9348fab27ca4a144aa9a0b1902538cbd5918f295e2bdc6a790c51a7e6784666967932b2687c67f96c124de652c8ce936f1bb633749e156c1b16a44fcb604e61b0e225244a584cf2bb6253c4ac894d2eca1ae49a992633476397c730843926d2419c41888231296252429a894d08721ae44ac823f12aa5eac3018df3205243849cf944111ae1b8c36895d0b0e325440c7895926a60c0417f9a3b2f562554aed894f12920504c3895f3291a5684c6e97c92e8e414c8688fb31e1201ec6f09011339a20bcbbd99f2b39b576c4a881f112b208fc4a4828104f20a0cccd80d7235214ecce654c9a9924bbc8929950a91b2edc5e78ae1347652347bc938f24ee4a84ca98951031e2564c38935324c6255484189492be60bcc6a797ab218a34fc9f2894f129667044228fab20be4a14b878ae124ee2edc9509a3b291a3de4ca993e5179e4e3cce08fab250a252c4ac935312aa25244a8818f2be605041c182f31a9e08fcbd590c51a7e678466695db129e3c3c87093691e861b5c6408bf903a6538cbf995ed19fe6564d0f90a52df662d489f98972de6376ab87d19d25de3c1438b9523122e244467f970f105e60343b088d511b6517ab87d9e1199a576c4a7895919025c3ca719843313265649b78ddb19ba4f0a9a9c95526a664044a7895512b268ec11f9637129a) (ReplayFast.packedGroup 6 0x1c1c485895b07ea426c4a899d912a245e45e6952512aa1c1c4858d3f104a256c1fa8bf921362dfc8c799110aea237c4ab90cb32724a5c1cc94671d562dacd0593a71f3e2b8ca4d8f4f336e5c6c7cd97f130565a94afb92b71ec64fec12e825f0f3a21149be84af270a509478295e7291661a295bd09b12ae256ca338bf912962be495b8e2f28ea426c4ab895b28ce682c5718b6b22f635444a89179179a2fe467f8b7f22e64df4a4f8cdd31822edc9355297aa4a25542ba895b12161c1c46f90cb12a220941fa909b252e1b7422d884926fa404c2c08e4d2062457c7555297a2ce3254a92895512b664444ab993911be354484d918f12a245e45e68d3f07ea2fe467f8b7f12962be4a3a8095253a5d84742928d1f365c6c947982b320645cc9be972f256e5cfcbff929733ce2554d058ae316d6459c64a8d3f12b60fd40cb81991fb22edc95f9551319e376ca07949f24c24f12cf3ccdd1efa6304a07971eb3b3253401d83830282531caa2950933b208fca3389572d4e1634b1499e724c60bfc1808f411f9656c4c628f8b2e8e3d0ca419071129567664a68141070625444aa870712160fd484d943712961b7422d884933b2498c17f830105e63d047c58957048a520cb5395b133d64bd4b7359d9b3b24742a1bc94d0706050401d9545298e077471283f5012a50dc93f972f03f2065c0cc82ff05e63f647b693190222392489d501391be404a930d261274d5cbe1fa972eaa4b5494b908e8720f208fc4ad83f505ce063c3ce8379104a426c966936729a665dc4ab894d22be3fc4b71884510365024b6793a71e863bec368851d1de656dca228ffca0f3256c1fa818f129602547cc935103c2252c04a823f12b6063c17383f529e20de4a698393073e2594a7a82d3050641e2743cbf921362dfc4ad83f505ce5c840c7879d104a55acb388b6b1d2e3a1c4a6918f30164c3cc288ae3336e6024c158f51254a212422d8cff19ba45cc9c189571aa2412c1f1968720f649245db8ccb2fa26414c8c94e52786376c6a0972b060e1fbca12956d0ea64634a169a36a61f426c5bf895b07ea0b9cb90818f0f3a2094ab5967116d63a5cc05894d231e459c64a8bf919fe252c57c93b103e24c3ca1498eb176e05540a995b7251e64149b89809312a410c6658cdd320653948b98841319a4a549e198a3289639746a0930112ae35448258ddaae431e74b908fb130da66ec4ab4fb1929602544ad97211f62210484d895112b60b9c1fa8379047e65dca6b94171296025496694d312ae0a04141891d34023df4b22952d3282192471157218f3a2fe484d8b7f2e4261445718f4f1ef25c6cc158c9522ce49dc7cd928f12a2212422d88252ad645e45e6895b05ce0fd467f9811129a2dac8c79991336e255c6a897f120965a94c818ff529162edc66e955b2df65ffcad28d4111be4df48094ff592a245cc64a8b7f30a22b8c7a78f792e3660ac8bc894d231e2f345b599b72fe25a94c81999112ae412c6a8916724ee3e6c947895b07ea33fc66594e5252e33749e195c11e5a4a8c9398fa323064a64c1f959b19c239acb7d8bb72581404e8098ff524395c8664a909b104a55ac5e6895b07ea25448bc8af9251a2fe45bf8e852ec25c6cc15990322ce4a747cd928f129651d467f9811129a2dac8c798eb176e4b04b7d973f2ffe5c848b9905912ae35448258cdd27865694ae08d411e5a682c9518ae324e645647d1955131bf460c67098df25314166420894d11e21c7cd0093c50efe15bc2ff962f0ea21d4c82c91bb2bda3c9c7a453db85ce0de41fa8f2732ee474c1228243072e0e447a293db0399511e4ad82e707ea511ca3e4fb1847e0b9c1bc83f5129a05047d8837104225d3a7d8d7471f61487621e921cb0230b9c1fa981124b142ae3b8931ea507332ccac94131996254c9e192832156430ac99c3071a814e9e4a6843d0c064e9ca945191a4d263acc825529aa522532b45d51720a654d48d8894d1caa16a435488df2ac25b0cb1099272d16464499599332c96174c7f1568b929a3954c9386a92d86176c35258f5a33a49a2ad2c9592b4a386cc7a53d9a2fe4d129ccd86d129602544a883f527324f64b4551f987ea35746af908511925aea95bc94d231e252c57c9475256d5496420873b104a1e7440e533f91be4c242d58437129657947cc561392b60bccb095465929621147848f4d28ca67ca9c4d4e924d163464a5884931a13d267a49388ab47256c7d9895107a2634cad1933ea35f414c8d74f3192b2255c6a790c51bb54d16420873b12a2545cc16891d268a4c02cfcc84512a267e47989524a953333493458fda7aa63f2946d76117f24a3295bcbcd12a22dfc5b59a0b256d4e5e78293972951397e2ff85751cc6397c977858323f24c2446f92ff0c5e18d49eb8fa6b45f5b6cd17539983ba050492c8f492731522e4a8858129161b74257905d20895886ab08e3933e54f4698493d0aa5310f4a94571f91be3c14a12843d2e3e55b404a95ef12961b74b104e6592a2129c7328e5d30da1634a8b891d3372252caec9137012a50dca4197d52b6e5d42ab6c8df0aea4964a2591bb1e4e5db2a92c9512a4a55b480659ff8332065ccff538592161e749c291acb3ff070ccff528dad4a67dc92c8de8a6fb242c412870726f93e5e4a5947515f22fe47cb56bbb0da252c4a8891d0b1a)) (q (ReplayFast.packedGroup 6 0x15bcb179577111e1ee4b6850d99aa237bc5e693b112964dd486c845b09ca40c4813903ca0d7602cca9982b19ba254c8b98ccb12ae353cc80906b34024e8c6a08af92b1a4642bdbc9551a7e389cbdb91c515c666dcc8294e527865f546a88ddb293e505c22985a71c3a4e42bead82d2fa937be6658b6b1f3e526c5bf980b176e654c93e9919192a60acb66895312b60fd49c78def2d4a4f0c93495c11e5a35049518e2724e62b8c7d1955b23065bec94c8e4f307d4686c829268a14f252c22d90311e662104c1690a71cb63c04a38965f23415146783955708ba40c42c39450a58b2dac7cf949b192a256c1fa8bf916fe063cb2a99f7179a2edc71392a529ca504c571936f336e556c89e995d319e57046ed970b2dfa4a9c962927331c95f5684d9991129602542c688f1340224744aa99010aea45fc48592eb1d265f547e197c51e0a12b424594172bb251e47938ffead2f353cc808d411bb548be4ad83f506f25554cf658c1976e2dac7cf949b271e5a94d0f94e324d26304666913f1c4e48baaf7c94b08b657bc0a0895b07ea4554cab93fb22be5a5cac0c94b08b621243a3952b2b021c54d12571b9a7e33fc8b38c81213625544a8917f22f22f344ad83f53322252c04a8af9251a32545fc8b7f1d0a5d84b8d982b250657046659a17254a539483b8f2d218a54fc8c7972f24e62dac7d198eb23064a64a4c8e4f2df62edc960559592b65cbc04a959527f5459e39d895b07ea459c4a6814133b2519c4ab939905fe0c047a08f8b2e8e4d3a9ccd16733b225344ad83f52c6d4d3e9a7894ab3b3459c4a699d912a6256c9cc96132db6255c9c1894aa7334e648b3895b213625444aa990105e62534a1b98872e5d4e668b3894d33b2254c4ad83f520de6834420939927f660428b3d9d9199a254c4ad83f517f233fc84d8b7f231e459cb0989571a9e5f8c11f917b28fe255469f88df19ba5cf493182ff06026034869967116d6682c7cf8ae329363d3c93d99b7301260ac7a895f72a2e0fd499f818f22fe5f14b8f8f090f5a120ca6a948131ba252aafbcbcf23b657dca258f2729aa4e9ccc3894b15ee397cb11919d30f1512e5fc909b16fe2554d058ae324f6463c5b58f9f29363d3ccdb980930563d44afb90d311be60348628d3f12b6063c67f98dd2eda252c57b8bb7289653ac72f843d1c5e588caa3926aafc767644a991672c26255c4ad818f2eca0fd4837895511be4e0c420871f1296411c04a81f12db61d4cadb9028ae7b426c4a9823f28fe2554b0989572a2e3374862895b07ea4cfc46f8d3f22f6353cbb2918f17f233fc5bf963716d6682c7cf8ae329363d3c93d99b7301260ac7a8973d12b60fd40c7907312aa237cb09895722fe5f540cf95531e4e05540a997e3274e3ecc780997b26e64e5ab9ecbcf23b657dcb9e8f2702aa054c9d38fb3176e65ecaad96290eb21c0cbf495e51e0a551c7cc99c92df62bdc717926aae7b2fe493d8f512bee256c1fa963716d6254c0c7907307ba0f848bd823f2c2633348aa91d12aa60e4c1bf81f12e7a4c8c57b9878a4d749acad25879b23261e47988e2f31ed51fe4ad83f505ce5b2c14b829929aa570a837d61312ae23c44ad818f07ea0de4173821b20e657c438f906ea2cf67648b3947f22ce08fc4a899d912a6256c1fa837905ce086ca2396ef12ae163479790332b8551fe4aa823f12a60b2c4ad83f528fe255446f895312b6630caae8e93301a3992c61c95532022542a3fc95727f60bcca3f955d07324ee48509357341666acce9837f04b6097c1ba97191f6601acc61907323f656a40ed8e4322c539964a8917f07ea3994c36971f12964ad67a29719256940ce4a9895b07a2086c173837905960fd40aa81531f6640ccb7f908b23fe5734b2095f131ad459e8b38d3f12aa32544a89179179a426c8c799d9199a256c1fa8bf919fe2dfc8ac82f3268a35449fd972f16d6682c5db8f9f15c63ce4a4d99b72ab645b493e99052df660ac717973f2ffe39ac77796f3312e35746af940f227a5704a44970b254e49cc7d191831d1250047dc959b19ba33828acd90112a14d164aa895122fe4d128b3c95b05ce459c64a895122f22f34cec8ccd12a60fd45fc8cff21362dfc8ac999112ae35449fd904b2e5e33745b58bb729163e7c79c949b22da49f49c7982b2d4a640ca7297353476237cd058ae32ab65becbff8e6b1c363384ae08f2d254649cc7d19183253260fcacd9095343646749ed93a6a2b3256c1738c9512a245e45e6909b231e6764666895307ea2fe467f8b7f12962be4a3a80952ec23a14946972f176e5c6c5b5927d305663acc8194e525825becbff8e6b2de6625cae08f2d22b202544ad83d104360de44a89765059655ac38f8841208e1d443a990292bda1ae4964996927b244c2ab5c9513202353c478895b07a20b9c1bc83f519fe3504b7a8ddb1abe2324b5d93c4a2b3255c6a8904b1dde4a8c6a0927334163e8c571918322b255ac94c5a3b99ba412c4ad82e706f23504b7a8ddb34764f0aab5d8e7307d67664ad83f5104a6764ab5895b33b2063ca9289550e0e242c41283f5322215d446f895734660f8cc9c9613248e5cac9f793611dc650949fd956d007a1d4c21e8f0528ee68bc4a59a37047e42847b18f2704ba579c9e6556b929a59c43ce956ab46f560422d915f346e4632cecd52512aa) (q (ReplayFast.packedGroup 6 0x602c420918f0f3a45cc67f8bb71c4e654c571982b336e6414934940f2b2e67dca0b93a911ea5d02aa9d09b12a61e74aca884134022554aa28d5112b60fd469f8b7f2c6e2dac7cf949b301645e48b98ccb22ce3204d0b8bf919fe2f348b6982b29c63374c8c913d16d63e7ca4d8bb71c4e4e3c57196a52ab66564b7d93c3316a5704670970b2b3639e2ba0c76d0d661aecba04e79a54e50049398e891cf1551611f895b07ea64041cc9a27123a23c48bf94172c89680684d99092b2a08fc4a9916712b60fd41bc92cd2b865adccbb895702aa60541088f45340156564ad83f5213656544a6803b07060504aa295532b2a25344ad99092e5d554e4a8818f2ce25b6caa98f432bdd5656aca8bcf12a233744a991731996459c6409a1712b60fd45fc8cff21362dfc92c89551a7e5d4c8af88f122aa255c6a8814116d63e7ca4d980b29a260ac9529919272244f464a895b07ea4ff49e196a0aea72edcba95391976e4e3aba9d2591a7e2554aca8bcf12a2337464a895322e6332c8b38c8112b60fd45fc8cff21362dfc79c975321362dfc79c92591a7e25544ad959512a2063c5e78cdd1082254c3ce91731996459c64083f517f233fc38f90c525d64e44b238f432aa605045b58f9f2936573c9c7927d27fa64649e1913d2b8254fc9398fa323064a64a4c959b19c25d9cc7599b715f260a457197d31fe21ddc35c94bd28b55d4e4ab8d5127f659c45b58f9f2936573c9c7927d27fa64649e1913d2d43376cae08d5d1abe503cb85834d11a254dc95394bb341249ccb528fa328265a829c8c18f1e4e4e44aa98f4303e2252cba990a6a4b3426caca895124b22dac7cf949b06f22f3c66e89530f3a45cc66591671902256c1fa8bf919fe2dfc5db8f392b9e4e3c93e93fd32324f0cae08f2d204e23c4a6b89571aa21d1c82592a324e63e8c8c19299307e566c67094872ecd409e67f8cdd12a645cc84d8b7f2b2a2edc79c895124b22dac7cf95cf17f2332c8b38c81179e526c9c793fd2786570493e99191e5a0de44ad818f0f3a0fd481390fb1e863f144ad83f512a2063caa9815302aa0de481388410e3e44cc8a293a32c2a59942c49709277e456a899c71f305a256c1fa8951031e554c0a98379204e57047968bb724b253c45e78cdd1082254c3ce917319022fe48998b6b1f3e526c9c78c9519962dfc731994b1fe2446cac696a512962be422e80952cd66494b7d96a32fae393c96193c1258e49ccbad92991cf144ce7ef925f0fce3af4924901d2266025404c894b1fb25f4cb5b9253299144ce4ad8951031e407489991c71c421c7c1fa955302a64d448568f7124a64fd43a3952b2d5a1dd422e97972102085c05580a91f193dc64ad8951031e407489991c71c423dc40928f8529923c4474e81b29f8b255c6a893fb20960f8c9518ddb2b6e3f149398d411f46460c94c983f2b363384bb399b715c620a424998072f6543ee67f8cdd12a645cc84d8b7f1e723e7cae7895119962f3ca4d938f27fa4f0cae0927d32323cb44ad818f0f3a593cb2389571aa2412c1f192a31f8a49cc7d19183253260fcacd8ce12ece63accdb8af915c6116c414849321f63f82a43d48731d553266a7871f06f2256c0c7958d1bb63504bb7830b2992456c97d8f091fb1591e84d964f12a2063c42089530f3a1c7c7ac8fdf24be1f9ca868fc5214e4074488891703e2591cca890312b7e17e422e86050c025e5c7f28f1527e66502813c18f1e4e169ccbb95530e8e3d0c0f8894b08b65d14813903112ae4e44a388f3307c6597c9e9525992b6063c1fa92592db650d49fd8ef91295565684d918f19ba254c8b98ccb22ce3204d0b895b17f233fc5bf959516d63e7ca4d93c912aa34fcbea99011aa2602c64a895b07ea2edc713995324fa2b8cc159919336e44f4c8294e5282649a49e18d5d1abe503cae0834d2e1652ec6ec53c9a792457c84d895b07ea254cc84976d1e4e459c6409a172b2a5c64d008957209635445bf8b6b1f3e526cc058f7d22f2463c66e8841192a1e748b98ccb17f233fc5db8def32a649f45e6982b32320f8cb6692491f8a64cc7a186dd0c8e192c8568af9279e63ac6a091a0b267255c4ad83e32096354466e942f33ee548430198e91ebe4f0c7998ddb3266477aa43caf9290e66da9e4d09b12b60fd44a999092eda3c9c8b38c81342e5654b8c9a0112ae412c6a88f7d10821e748b98bf919fe505c8bc8cdd12a6256c1fa8def179a0f8c7e299f70ade17fca17962f2c1e192cadb93c8b3ef4ecc782864d225568067be879d123a6804478950d2a5a6504a0b8fdf0c9219147a1856f2b6e4932b8cc37902a63c9c5b58f9f293645e466e895322e6332c4ad83f517f233fc0c781992e3267dcb2a8bcd1fb23c34a7292a529ae4dbc9e1971b282e3df467f9a01305a51348428f172f8a223cb4b571b92ae35448258deeaedb426c5bf959516d63e7ca4d980b3212463c66e895322e6332c8b38c81342e256c1fa8bf919fe45548af976d2136565466e895322e6332c8b38c81342e256c1fa8cff031e065c0cc95c512aa34fcb8d99011aa24b12bb6d5532eda3d0c5db9953305649f4c8c97b7176e256c1fa976d22aa457c5b58f9f293645e48c78cdd12a645cc5fc8b7f2b861d1c835904b21b21d1c8af8f7d10821e7448e9a01305a5134ca093a306565434aff85a71f8a) (ReplayFast.packedGroup 6 0x3c9ca6a820f04d609a401e8f7eaf77256c1fa89552f7653baad6d59512b60fd40c790732be2584c8b395ad2dda2552ad6c95711e21c7c420982d031e0fd4cd1996b0b125584ad687df2e123a3c2558e95129602540f8949d27623fcca3c81552eb95bb64ad83f506f241bcaaa96cb0e8e0a5c14c96ecb1ab00dc14598d4a51b459c6409a1717f2565494689572c26426c5bf93fb176e3ce48b6982b29c62f346a891790596256c1fa8cff2e5e2dac7cf949b271e5a94d0f92d9047e45ecaae8399277266ec9ab90a129aa3d14d13838506fe255469f8cdd00d60a6483990192cfe0f7c7348ae3243e556ca5696fb227e5694b4280f1220d4b665fc9595251a255cb09909b16fe4fec5db8f3922da60ac8b38c8122f22f344ad972f16d63e7ca4d938f2d4a687cd0b94e31aa2463c1fa8cff25b2255469f995917f2459caca928d12ae354484d93fb12b65cbc96c8d3f12aa32048bc8bb72c262f345b58f9f29364e3cb528c9528262dfc79c916d3056687cd0b94e307ea33fc8b98e2715c6556cb7d9a1d2de644f466e93c32b82376cb8596fd254e58347385959999a6564cae98eb336e2be4571948b264247b4c1c949f233a3374c60595d992a504cb79913d2c262f344ad83f525826574b7d98972d825704b7e970b31ce39e2734c6b91cd25ed296cd179176e584c5e6909b16d63e7ca4d938f2d4a3204d0b8b7f1e7245b4c1594e312b65d948c783f519fe412c66e92d919ba412c1bc955512b60f446409179176e584c5e6909b16d63e7ca4d938f2d4a3254a09884116fe3ce48b6982b343e685ca7183f519fe45cc3ce97a93476522cb218e2715c6556cb7d9a1d2786570479692a324e63e8c8c19299307e566c670960d2fae5484c1c95a32765590e4ad8d412c8652ecad25a3ba2f22edcb098bcd21363e7ca4d938f2d4a3204d0b8b7f1e7245b4c1594e3343e3374bd4904b192a504c8c7895b07ea33fc4a58af928ea63ac96096fb343a4f0cd1d95c11e5a389c9518ae324e63cd47d1960d31bd4b66666995920ee68ec96c98eb336e2be457186b9099e4c3427e84f9205221ecbda52d9992a504c960995d2df6625c67095c11e5a4a8c9398fa323064a64c1f959b25b26592ad1d5a3032e49b2946c95b2b2a0fd494696131d6264044aa528da13645e4c368af912b60fd45e6894b012a4a348b38c8117f22dfc742916d3056687cd0b94e32b2a2edc2c6891d2eca463c1658cff2e5e2dacc7592c12df644fcbb498b5047e60544aa8d3f218a440c84d91672b2a61b4c5a98151a7e25548bd823f190245e457c895b07ea2f344a58095251a2fe45bf8e8522da60acd0f918f176e5cbc5b598eb25825bec89f9769342e538cb79891d2eca33fc4858e2715c63e5cc0d98971e6255749dc935721423a4c7a294d52c4e59f4b0d87bb1136547a881cccd2d82353caae839927724d5c85099a11d263d14a6a9a2706fe0dd4839806b0532586c1ef83db22064074a7a88b92bb2487cadb94cb2b21605611f895b06f2086cc0a96b6b16b56548b38c81213645e4c368af912b60fd45e6894b012a4a345fc8b7f1d0a45b4c159a1f231e2edcb978b6b31d64b04b7d913f2ed2685ca7196f319fe3254c5a88f10e3e210448e95950596459c4ad83f50f3a5f541bc821b07a25554b7883792aaa256c1e8821b0f3a23c438f8841305a24743a38243245e3eccac5944d0fd23c2cb1792df0f765f9ab78d6f12b8659940a98fb32c8a48bc922980f22fe38c496f58b5999a62d4c4b95c11e5a54fc478858d0596256c1fa8379043655546fc83792aaa256c1e888f107ea33fc12193a3245e3d148fc829920e65a5ca6a832b22a937e6ae196b71bf2054c8198fb30656418aa9fc9551a7e45fc862953f24e63e8c8c192992932639c7cb97d715c660e424695692d7556564ad83f52b2a6804b1b894cb403256cd008bcf2136565411f89530f3a45cc66591671902685c1fa8bf919fe2dfcb1b8b6b1f3e526cc0594d13056538c9c8985f12b668044a8818f07ea565411f95c302aa054c66e96b7073e0e4c8af92cd1a9e255c84d837932ee53c48b395c717f22dfcb1b8b6b1f3e526cc0594d130562f3c4a9917319963204d0b8cff302a0a041418279267a0844b7690d31e124d446fd8265007a00dcc2597ab1082063c3ce909b313e4484bf68e5d0c064514b2784532c62424cb07938d0b123af4371942130ea496abd5d7ab1e12255c38f895b031e53c43ce92eb06165d54d018f1f1c0a65ac8d585830b1237dcb2957ab9a8249a4bd596a4b0bf255469f857512164e4ccac936f227a617c69f895b07ea255411f879d2a6e0e64cd08e93344e46f4b36889d1132226c4209145204554de8629173342e2fe45bf895b07ea58dc5b58f9f2936602ca68982b1a9e3374934585f92ae35441cc99a1344e337493493c31aba357cae0985f2a6e5c2cd0492a724e63e8c8c18e892802566c67098b52df645445718bb72ab545464a9879d22a14e4e4a9890b21362dac7cf949b12a2463c5bf91db2d4a63accdb8be317ca652c57b8ae30d0602540f884932c021ae49c98f052bba52f29c8cbcf27213b2648e879d0dba21147649402b403426c4209595047e254c3ce8ccb22ce3204d0b895b07ea2fe4b1b9a0112aa34fcc8083993342689caa28d512aa63df466e890b0aea2dfc5b58f9f2936)))) (q (q (ReplayFast.packedGroup 6 0x255494e909b12b6063cb8699e505ce0fd4a78879d12ae0de4478823f2d6e42ec0de8393073e16a4420828105063ff43f787f31ec25b1c4a54ffd9ffa3af480e980523514a764a99173213625644ad895505ce255c4788d4f22ce16a48c792d7342e0fd43ce8d41199651cc67f8b7f31b621046408cdd2c8e1b5c34986cb0d221b644a58af923322064a3a96db253a5d847428ae3104e207c5b595cf29d266dcbbf939d24d14b5e4ad895905ce0fd4d0b895322ce426c36992d72136459c369861d12b6256417383f5342e063c4a985a91e7e255c1f1907b23ea44ac7be88411e0a5094c5884531ebe07c49f38f3322121954c3052d7929a5b6ca1a96bf0282252c3a384e725ae116c424917731a21a84ada5861b0c2490a79fd09b22ce16a43699a1712a61e7447895631e7e4f5422e8ec91fbe2474cdc894b2c8a1c5c0f888512e29685e8b39a17129a1aa44a9981d121625442ba99210b52256c4ac83f5235e0bcca0298f30f3a4e6c11f99a12142649c9d49a3d03723e229cdc9530f3a459ca02895912b646bc17983f5342e2534c0e857512161aa484d85a912a21874420939b332a505c9d4860322be608cbec96d5297e1d1c0dc94d5007a43047eb992ea737254c4a89a17303a46bc84d916731e64e6c8b3955f12b625641fa894d0d52242c2ba9921213616a43698f7d1e0a509422993a92c923f6c43797c50e8e4b4a9cdcd3f31b632044a686a9121615d4c90983928e63254947895b12b20fd4179939b12b2254c48585a912a21b4c30e8e932bc667c47b1889526814e6e6a8879d22e645e45e68b7f16d63e7ca4d980b2736463c6658cff293e3c14b008ae3336e5fc482196cd31d24dbc6ed98cf2ff6504cc4c8bb725813e267c49424a35f459cd0b894d303a254484d89572bc6414c2c686a912a6242c2ba99210b521b4c30e92eb235e4c7c47890ab32823d7ca9a8f530f4e3a3c3b4904f21821c14302932b2f2620047f355e3a0a61aa42d486d30c3a254caf192eb20416796168838907e26792c0ec95b12b20fd44aa8379303a459c4a998db1902426cd0b894d12a245cc8258d4122f22f345bf8b6b1f3e526cc05939b231e332ca398cff2cee23c4a6b8d510e8e67545718cdd336e5fc4821926931322edcaad567790821e748b389512abe426cbf585a90da6593c7ef96772766659cc00891512361c64b848f0121821164413881f25ed607684d9167342e25342d489510da6254c4ab88f127aa558c7be99b8b42f2564d0b81410706256c1fa895322ce426cc0e9a1702820e0c4ad83f5007607748b3895112a6426c04a98f32abe1e74bb582f328ce52548e9874722be2104cea90c125a247bc9e680e1242e666435085b30d3e55e2cccd5b508a63f7c78287052f2560764a5981d12ae0bcca33949523a61d1c8af999925eb1a84b96581d92a2252cc0e890b12b60fd484d91670da6187487a858d20a64bd411f96bf2c6e5a9c93196891e021bf4ad894c70b525ba48c354c7870600ec0ee909b298e439ca848fcb20e15daec808950abc727cc4a9890b0da623c48d793d51ea61e9caf18e8f2ed63c1438a94591f7a20244069046b42f25448b39a1712a6459c4aa970d007607744ad82e707ea50d43a3879d2c6e210486092d1279a67548f781410706474c8af909b31e6254407092172b2a1a84ada8453272956568b3970d007607744ad82e707ea50d43a390c125a24f340a0838323a6457cb1b89512136204c34f95b508a64e52d0bc94b09ce4dd296bd2d72869459e8b38958b38f671c060579f90825e7a949c6032525635606d98d4a2cf459c6409a172136256caca82ff06024a34999895131de2bdcbb08b7f1d0a53441fa90d32ce225348c78b6b31d62f3c6f4904329c62fe48ed9a1f2eca252c0c782f312ae0b9c4aa90c51a9e34fc9318cff2a4245ec66e95a5227e23c422d90651e4e5354a108f4d203a41f46669269176e5402832c95b2b2a0bfc180928d26662544c77894b2136459c64083f521a659c44a6918f15ee5d845fc8b7f16d663ac8ed8cff05e6353c4ab82e712aa431469f8e8529a22f3c6f4904324c65484d0f917b342e538c66e95a508b644fc4229065176e5f2c98d941120825c2283ec79d20fa5b5c3f687bb26295486d0b94e32136463c57b976123b6687c4a58957218a353c67f8c9511e22124a0997490e3e3374ad29521307246749348ccd0f3a6322c77c3f531de6372999c95b2b2a0bcc173990112a94a3684d928d12b60fd4aca82ff0602434c4a8967116fe2dac7cf894d231e4ccc9c882f305ce255469f916719022fe484d895716fe2dac7cf894d231e4cccc0594d11996685cc158953218a353c4ad83f519fe45cc3ce939319ba49a2946c95b2b2a0bcc173990112a956568b3895b07ea5654946894d00760504b4695ad12b64a344a699092e5d56b64a8818f2b5a5e0c839823f2922666a946c95b22ce5654946895107ea063c83995ad293a252c57b917b047e57c466e96131a9e255c5e7909b231e3204d0b8bf919fe2dfcb1b8b6b1f3e526cc0594d13056538cbdd90c532d6256c1fa83792aaa570c0a99894b2d734fcc7591db343e569489f871f32d648f42c49709176e4c6e84d8b7f15ee63ac4a596131a9e685c67f94112a024c6ca54549d847e063c16583f5012a661c0f8949d26a24ec4adb81e12922) (q (ReplayFast.packedGroup 6 0x6bca898ea4a5ab255ca1a970d12b208fc8b3909b20a6254c3ce85a91216685c4ad92eb31b62104a9a92ab12961b5c22d92d52ce64a4cbe98f211f9e5c24998976f2182524c01e930526494aae82992eb2a6a15d4354890b031e07c475e86930d1a4aac7a98e8f0c713af6420879d0b523d64b278fdf1d7a543482790310bf2244448b98350c0a3f92ab1c959047e15d4354909b0b52254c48583f50c3a1b4cc90956331fa42840dc82f31f1350142ba86a90b52254c48596373342649c9d49a3d1f1163f64ab858d31f95efe78294252f7d5c3684d91670b52463c4a994351216256c4ac83f5342e063c665947319fe2dfcb868d3f25ae0bcc1f1879d22e6636c64097eb179e52548af88f113be45546a88141037a2dac7cf8cdd2936602ca68910922ce25644ad92d705e60fd4a4a915f22aa06e40de8153028223ac47a89df2fd62104a029a17031e254c3ce8fef286a15d435485a9121661cc57c84e722a2139c7ec9a192b7a382c492869d103e3d7492686852ca14546c11992722a23d5c9d49a3d1fbe427c3829425094a1244c3f91ef0dae665ac39d4752fd6426c5bf895912b64b5c17983f5292a457c8aa814116d63e7ca4d980b29a2685c0c7815319ba459c0dc88f11aa223ac47a895331b632048b994050f3a3fbcb868d3f286a15d435485a9231e242c665947319fe63ac9ce987328ea636c640884122e650144ac8cff0e8e3f64cea90c11c022b8c968914d29d237d406c968524d161cec11992722a23d5c9d49a3d0c022b8c7ef909f29d21c14934942530e6591a884c94b15ee68b4c75901d094a44249ce8e2b295645c42ff9425293e614cb00926915c659e2b23c4911fca3f82a4ac841342e256c96b83e32e1a50d42ba909b22ce16a44a9890b12b20fd40c794952fd6459c4a998db190221048b99a1712b625641fa92d705e61e741f1970d1a7e426c8c794351216332ca398cff16fe51d4b6d8b6b1f3e526cc0594d119ba591c36b86930d961a4436c960915f246647b2874731d62b8c413881f273a53a4acc92691aa23a4c82990692e124d047a9965f065e4702b23d09b22ce685c2d492d72fd633744ac895b2db60fd417989532e1a34fca1a8ccb28e6591cb278d5116fe2dac7cf949b301653445e798db190245cc64a85a9231e256467f8bb7225e124c2488ae3293e66dcaad939d2e8649a4c8c8e771bb659cccdf93c2a92b252ca4a972d09ce1b5c96a9805070a5e24b848eb31db95faed0b895b25ae0f8c4ac83f5031e0bcca1a857522ce1aa484d85a912a6242c36999212fd6557c95e915f22aa05040de8f7d1e0a5094b248f5f0b0e442432a9038a57b5fac2d48953282e3df478252d7a86a15d48b386a912a6242c4ab905325d660b478096c31ea63a3c31c570da136459c2d4943512b625641fa9a17031e254cb86837905ce4b5c3ce92bd1fde0f8c9248307108244bc80884930922474c8af88f129ae45548ef8747048606f40dc8f33022e582486094d5229e3d7c96887b51c0a50946fa90db1e2a385a8e9d09b22ce685c96b85a9257a2104a1a895b12b20b9c0c783f507c6492418689530f3a0de4a4a91d312b2685c4ad909b22ce063c1fa83790b524af41f194952db63d0c4a99435225e0b9c92483071fde1e74a7899e52e1a054c0dc997310820b9c2ba86a90b521d1c1af8fd9218247848ef8f091eba1c8479991b5310221bc43e95e133e965ce8a799732d6d474e8e891d30e8e58228e9c1f112b60f8c4ac82e707ea063ca78837933ca5c348e9924132e657147848fc900f63cccc02908d342144be354890b225e572c34e86270d364aaa95ed43522ce254c4ab905325d660b495e8f00a86b256c4ac83f5342e254c8b3909b12aa0b9c3ce943512aa4b5c5e7895b12b20fd44a9879d06f23504665916728e633fc84d8b7f231e4a748258bb71e7233748b998db1082320496688f111ea23acd0694d71aa22dac3a38f9f33aa430474b95cf15c6209c40f938f336e556cbde939d24a54b364ad895907ea255494e92cd22ce254c84d9a1725ae16a4c6d8c8122e633745bf8bb71e72412c1f1918f031e1e741bc8d41199651cc67f8f431aa25254a3a96db20f62dac36b86931f3e2be48cc949b2b9e63ac571939d271141ee4ad895907ea255494e92cd2136459c2d4964f1e8635444a99a1725ae636c640917319ba2dfc5db8f39192a063c1f1907b20961aa48c782e70f3a53c41bc99e52e1a3504665947328ea07c4b6d8b6b1f3e526cae7958702a606e4ca58b6b03e2636c6409173176e2f3c4ac895b031e33fc5bf87471fb267547ea8ae31e6666dcaad9805273a39dc934594bad6e65cc8a795cb32962be4273845b1c5259cc96a9907262650847998fe10d3a3f9ca8986851e8d652e5db8bcf271e2564665895319fe63ac9ce92c124d259e4c4c8ae317ca652c4149784ab0f636c640917312b625641fa8cff23a2474c0eb8747072e076ccea958715c64a3ccdb9919273a3fb2a1ac94d2db650d4b5f814112961d1c27386d7109268648bb86a12e75494ec4c9268a92b252cb969a2d300a1d1c88481bd29293d0e4ad895907ea4b348b39a1725ae16a4420818f12a60f8c83d86a905ce1e74a78837933ca5c34b238f430dae1a4c348960912961d1ca4a96b70372494ccb9901d229e3d4cae592aaa53b254c4ac9a1722ce) (ReplayFast.packedGroup 6 0x175c01e9155028206e4c8e91f0a2f3459cd0b98db12b2584c4a8895b05e60fd44a5809522f2525cb1a894d0d525d94749915f30464124ce991b5347a05540e181b91f663ed4c7c4e93a136636cd0b89592c26459c4a8861d0da65a4c4ad83f505e645e4b1a894b1d26354466e916d12b6256417983f531a6570a8b6cd3f28e62be4bb09497129a463c5bf8e8522da2dacc758bcd1bd2410c952942f192a025467f9417233a51448e89045226e5e7c9e29839293e3334640935aa3a3256c4ac83f5292e2534bb286a905e658d4b49961312a218740cb81c3036e3d147d991d122aa65f49738f7f347a0c9c7da952ea8a3210484d86d31e0e555ca28845d1cae396427687ad095a17d4b4e94251daa4152749c8f11d2667c2948d4f5018145e68b398db342e2564b0989510c3a45e484d8b7f15f23a148b68bcd12b60bcc1fa976112960254165947319fe1d1c122824325223f64a6a8f451aba3c2c66e915520e64114c79915f07220e5c1ed832b226e35449e28c812d1a426c8b389510c3a44dc42098f30da6256c1fa9a1733da5cdc3d785a92c9e40bab46cd3f2d1a254430e9137108263cc36985a92c9e56ccab093b4ad1b25345b681dd00765a34c1e98eb176e5e44a7a98ad271e607c8f9904325826754c4c94a8a05f56cc9da569392b6256417983f512aa086c1e883792d26634cae1915525220a6481758d392b60fd40aa81530386634a948c95b12b20bcc1fa8245048653547a29155063241cac6dd8db12960254d0b82cb22ce256c4ac83f5047e4a440c799872db625342d486a92eca5eecb5f90d120e60f841ee9a2f3202457c797982333560dfc1ba9a3d041e0a5ca7a92111f1a09c4909590192b625641fa89572522063cd0b894b330e636cb5f90d11c7608fcb6597bb21362dfc57c96db16d663acbb08e85129a463cc04976522ce1aa42d481f11a9e0254a398cff0e3e6404cd192ab2cd22f3c9ce8ccd28ea1a4c34e964f233a4d1c3d782972a5a451ccd55347a136252c4ac895b2db62be46f4818f07ea41cc69f90c519ba2dfc5b598eb129a463ccbd8bb7268e444c96092ef1e2a68cc640926931322f8cb70984b033a0114bcb5475a136256c8b3894b12b24a44b6d894d342e636ccc38957047e5eec9558ccd16fe2be45b598eb231e5d84742980932024e741fa818f2d7e434471d871f2cd2668cb658d3f20a6431466e86a90b52353ca3a82cb28e65a2c64098f50ba6649ca5f8385296600f413c8264b1eb63d42d4918f12b233fc5bf964f26564674313926922026054a745a2f92ae459c84d905312b6685cb6d894d2eca0fd4d17951723625a2ca9a869320a6253435485a911be68c472a965b26c654a4b10874b0eb21d4cab097bf25de430438b92250ff2592ab10ce552c4145fe2d489570c3a1b4c8bf98fcb4671c0cd195815aa9a2b8ab5fc0492aad5b2e4ad895907ea0b9cae196cb052e5352bddc95912b6255417397baa523636cd0b916712a264044a889572522129c48e858d12b208fc4ad895504360f44b5f981505ce0de4cb7900b2f865bd2c6dc95722ce636c2d990530b12685c4ad895507a2426c4ab88f122ce256483783f505ce0de44a898f32d765bd4d01871f0da64f54c7f58dba136255c4788b7f15f23a14bb0894b28ea685c8b3947312b633fc4ac98db199a60b4c5796db129a2dac8c785a931d66024c9a89f30d26593c7ac919d20de255469f9901179e4e7466e92a532323cc49e194e529d22b8cb198c81176e66fac9ad09b16fe2be44a5895912b6459cd0b98af2db62dacc7597611d0a25348c798092eca1aa42d4818f12ae60b4ab0884131b633341fa88f1192a353ca3a947319fe64d49b18c812dda255469f90c53202668c9ce974319ba5b34c7a95791c7260e4ad298e9282641dca748f3115c666549e1506f92b25bb439d906eb32b66548ce58f58b52463c4ac8cff16fe136c3488ae32c9e53a4c7a58af9082255c478895131e662bc948858d33fa5c24b4d84a72dca3e02c6dc95b12b2426c4ab88f1342e459c3ce982d1082636c7a988410f3a256c4ac83f512ae0254d0b91670f6e1f043df92eb12b625641fa83d105ce680ca8652eb92aa640497589512d86063c0f8998724be51e40eb980320e53d4ec9a90c10d1227cc349869d0d425c24c578f531d1e495cb6d96ed129a2554b278f592f7e242c7ef9826b42f256cd0b895322ce426c4ac83f52e1a2534b6d83830282252c8cd82f31ec6525c3ce91550e8e68648af92f4a337255c47889572136459c4ac9a1712b65c344a696db12961b5c2738383007605040ee919b2a12439c4a994351216655c93182e705fe0c047e590d331963a9c3ce88451e425d24c70933d2c5248b484f87f32d5e605ca038ef71031632e4a584e73195655e4a586d709ce25641fa963732ae560422d9566ae1b254ca1a890b12b625641fa9a17031e459c2d486a90aea5c3411f94050f3a558c8af8ea725aa0bcc1f18f63334242847bf99271eae4ea4d1e81b9319a3f7c84f8f89267a1bf4788849132423f8296ad56311e2255aab1c9530f3a459cb86940512b208fca1a85750d5216a4485895b07ea685c0c7956325aa0bcc1f18f6328ce66848508f7f324e3d5c9d49a3d037263347ef909f1f124cf437e8f1109223f867f0987f104e3e347d795cb296243f408b95352c96))) (q (ReplayFast.packedGroup 5 0xfd416590731c760f841ee8f09233a3cbcafa982306fe0dd47bf81b9347a649c2ef936b2d6213f48f7519db1b6426c8b385a912ae1b5cb678ff1233a25644ad83f51c6e685c11f97bb330e61b40c78e3b285621142d489570dae5b3c11f84e71e0e555c6f8845d2bea43ac74d8ff109564bbc78292fb2c7150ae829963715ee139c422942b179e37a45bf8b6b31d6463cbb08e8530124e7483983dd07c23374bb286a9218a50146a782cb28e633fcb658d3f2176054c0de81b929aa3ecc786820f314a4edc5db975532f659a491e92c1079e3ccc780930908aa43a4640962b296a5ac480e984321e26264bce926921fa453c66650bbb1b6426c8b385a912ae661c4ad9a171c6e256411f97bb30da063c1fa8e3b20e60f741f097650d520b2c85d915532fa0dfc1ba8f7f347a21142d4940512ae1b5c273845b1ee61c7c93c827905025ac427e9849243e65349e891fd054a3e32784cf091e9a407487495612cf558dea02895907ea0b2c0ee803b2c6e3a9cce3803b108a08fc783955708ba09dc87599f33335671e868806b1e9a671c7db59f3895667cacc3c95b342e2564bb291670d5216a4c36818f12ae636c71b823f2f76414ca0283f50596661cb6d96bf21a241ccaf883e107ba3e7c8af8f2f2bea608ccd5837f06ea06e4d1e8f0d041e0a5c9db94f5247a642c8f74f9fb0da685c4ad895907ea063ccc38e372d7e4344c6d909b22ce16a44ab86d72d9e3fc48ce96db16d63e7ca4d8bb7047e5eec83995f128562f3c9c79a2f190233745bf8f3932a65b2c69f81f120a643146a784e728e633fc22d8ebd0e3e3f3c666923d0c0e5c24c6a984322d249a4c4c955b15c662dcaa68e751ec150ae4ab8f210b521b5cb6786a90c3a50acb3084af337245fcc9886650cd61c5c47489252d02259ac36d8db30da255abddd7bb30d938de4ab89592136459cc6d86d709ce685c4ad845b109250144788e371c4a459c2d48957213623c4c6d845b1cb6459c80188490dae139cba2982d0e3e5c24b6195610eee55248d18e911dbe4412712c94d03ba00ecb6d8383028238948738e9b2ace619cac08e1133365f04a2a4e37a13623c48b398db280a116c36b9a170596254471b90f5306666442c68f27129a17ccc0c81dd00765e448b758dbb42e459c4a598db22f255764ad955d012a0b2c4ac969307ea0bcca33823f07324ad4d1a8f63129a4284cd594b320e60dfc1ba86a92eca06e40359a3d07be0f6c9485179b1b6252c04a9a170596459c4ad909b12b20fd4b0982f312a21874369969322f23c2403581992c3a3d34839901d2be221047c19507226e161c98e97091e0254d4ad997a122be) (q (ReplayFast.packedGroup 4 0x3824775909b342e636c8b386d712b238dcb0989510c3a16a4726845b2626139c9f18925124e38248e8961312a212bc22d895b05e60fd43a3824504863d1483990451f9a44dc33593c71eaa443c7df9974a3a350144ad82f307ea070c8e8904928a13bae83990451f9a44dc33593c71eaa3bacbb89974a92f25340ee803b292e05047d682450486455493393270e2663cc9ba8e0921be556271bc95b12b2636cd0b916712ae38dc11f97bb20a661b40c796db12b661b40c7895722ce685cc6d89591c6e08fcbdd9053280a0fd416585a90d525d94cc388452c6e38ec93182e7345a457c14c8f4d28ca3c2480e95f1112243ac876922d0bbe4d0499e9707297d457e8af895b05fe0b9c93198db108a426c8b385a90dae5b3cd0b97650d52414c1fa84e721a253547839557253e558422e8f571cf643ac74d91bf09564d0c7825a2d92b6256471d82e724c6661c8b39a1731b6255c71b823f2f7661b40c79405345a636c84d91670b52255c7f888451e421b5cb67895b342e5d9482984e71e0e555cab0845d1f9e4dac8758e9b2842181425592ef1e0a3c0438b96d90dee1f6491a94e11dda4892d16d0d11e9a4074d1656db929a5b6cb1b4e3b92b6459cd0b98db12ae38dc4ac823f2f76414cc36818f330e58dc27386d70b522114bb286a9280a) (ReplayFast.packedGroup 2 0x253caed916731b61b5c2739a1712b625641fa8e372c260bcc4a8861d280a55741cc99ff31e612bc839904533f23f32a02c959342e38dcb09895112b60bcc1fa916731b61b5c273845b10925014a4b916731b6426c2738959342e38dcb0989510c3a4f8c493892508b61b5c2d493131092256c17983f5095e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040008808000000080000000000000000000044020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040008808000000080000000000000000000044020000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040008808000000080000000000000000000044020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 86, 90, 175, 207, 215, 219, 234, 242] 0x4040008808000000080000000000000000000044020000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
