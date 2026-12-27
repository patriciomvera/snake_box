import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023f44087d)) (leaf 0xfa1ec3585b)) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x110e1a432)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xe05b924c)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x145e84286)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xc4d82302)) (leaf 0x32c2d84f09812e24843016)) (.fork (.fork (leaf 0xb214424809) (leaf 0x12d653278)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xfadee25c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x165ec4298)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xb4561234)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11de34270)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xeb5cf252)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xd219431845) (leaf 0x153ea028e)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x123896)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13a66d4d8)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x105e04262)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x181efc2a8)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 61 [62, 53, 45] (by decide))⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 13 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 5 7 (by decide))⟩,(low h 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 1 2 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 16 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 24 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be35c678c7)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1368bc)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1288a0)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x10815f) (leaf 0x14c69128a)) (leaf 0x2023c4768b1)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x121812)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x134e6227c)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xffdf83ee)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1736df2a0)) (leaf 0x640a813024043084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xbd5732e4)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0xca15422843) (leaf 0x125643484)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x12c828)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x15deb4294)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xdb5af24a)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1428d4)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1338b6)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x2b7)) (leaf 0xee19c1b827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 44 5 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 55 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 3 6 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 33 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 49 5 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 12 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(start h 3 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2ec4e89b)) (leaf 0x1021f43d875)) (.fork (.fork (leaf 0x820e41a829) (leaf 0x113e2043e)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xe2dbe37a)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x148e8a288)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xc8589310)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13e8cc)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12f82e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x16c6d129c)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xb8569236)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xa611421803) (leaf 0x121e3c272)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xeedd63aa)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x149862)) (leaf 0x1fe3dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x124898)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1418d2)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x10960b414)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x188f0a2ac)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 62 [61, 64, 58] (by decide))⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 28 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 6 7 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 2 3 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 32 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3cc738e3)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1378be)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xe7dc8250)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x14f69728c)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x122894)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x137e6827e)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x102dfe3fa)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x17aeee2a4)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xc157b2f4)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12964b276)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x12d8aa)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x161ebc296)) (leaf 0x2023f47a8dd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xdd5b3364)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x142e7e284)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x10e615266)) (leaf 0x1ae33c63847)) (.fork (leaf 0x104177) (leaf 0xba15426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 45 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 4 7 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 50 6 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(prev h 12 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 41 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 26 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3544e895)) (leaf 0xf61ac2d83b)) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x111e1c436)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x12781e)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x144858)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xc6d8623e)) (leaf 0x115197)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12fe5827a)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xfbdf03de)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1696cb29a)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xb6565234)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11fe38270)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xed5d3254)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1566a5290)) (leaf 0x1ea3cc5a875)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xd5da4246)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x13b66f4dc)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x107607262)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x185703604)) (leaf 0x7e0dc0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 61 [53, 45, 29] (by decide))⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 27 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 10 1 4 (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 36 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 21 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 1 6 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 17 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 10 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 39 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 24 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3cc6a8d3)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x117e2826c)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xe6dc6250)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x14d69328a)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xce595242)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x136e6627e)) (leaf 0x10f1dd))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x101dfc260)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1776e72a2)) (leaf 0x12620c09803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xbf57723a)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xca15426845) (leaf 0x13b846)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf4de2258)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x15eeb6294)) (leaf 0x1fe3ec798bb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xdc5b1360)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x141e7c284)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x10d613266)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x2bf)) (leaf 0x1622b41882d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 15 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 38 4 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 4 3 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 19 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 12 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 41 5 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 26 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(start h 7 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec568ab)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x114e22442)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xe3dc037e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x149e8c288)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xca58d240)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x19e14427847) (leaf 0x133e6027c)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xfedf63ea)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x16fed829e)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xba56d236)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13a844)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xf0dda256)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x15aeae292)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd95ab248)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13e675282)) (leaf 0x1ea3a4728c5))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x10a60d418)) (leaf 0x3883906a0cc19031442044)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x18c7112ae)) (leaf 0x7a0d416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 14 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 43 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 2 7 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 11 6 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 40 5 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 25 6 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xb255d2b8)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11be3026e)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xe95cb252)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x14785e)) (leaf 0x1fa3d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xd1d9c336)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x140850)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x103e003fe)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x17e6f52a6)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xc357f23c)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xd212423809) (leaf 0x13c8c8)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xf8dea25a)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14c868)) (leaf 0x2023e470881)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0xdf5b724c)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x144e82286)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x10fe18268)) (leaf 0x1b232462889)) (.fork (leaf 0x1021e43a859) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 0 5 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 16 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 9 5 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 5 4 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 128 [124, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 13 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 42 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 27 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2b44e88d)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11161b434)) (leaf 0x1de344678cb))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xe0dba24c)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x146685286)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x11f88e)) (leaf 0x110197)) (.fork (.fork (leaf 0xd216424809) (leaf 0x13d84a)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5989b)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x14d8ea)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xb5563234)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11ee36270)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x12a8a4)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xea19431845) (leaf 0x148860)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd4da2246)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x13ae6e4da)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x106605262)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x184f022aa)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 27 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 13 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 10 1 1 (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 21 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 52 1 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 1 4 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 31 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 10 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 39 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 24 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee39c6b8c7)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11762726c)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xe65c5250)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x14ce9228a)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xcd593242)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13f84e)) (leaf 0x3b83f0700dd1a83304e05c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x130830)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x151872)) (leaf 0x7f0fc1f03c0700c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x11d80a)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xca13424845) (leaf 0x126645274)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf3de0258)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x15e6b5294)) (leaf 0x1fa3ec798bb)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xdbdb035e)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x14167b284)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x10ce12266)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x2bb)) (leaf 0xde1ac1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 15 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 8 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 33 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 49 6 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 12 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 41 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(start h 5 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da394568a5)) (leaf 0x1021fc3b85f)) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x114621440)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xe35bf37c)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x14968b288)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x120890)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13365f27c)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xfe5f525e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x14f86e)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0xb956b236)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xc611c21803) (leaf 0x122e3e272)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12b8a6)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x159eac292)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xd85a9248)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13de74282)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x109e0c416)) (leaf 0x1ca31461845)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1578fe)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 63 [64, 59, 47] (by decide))⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 28 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 14 5 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 37 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 22 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 2 5 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 32 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 11 4 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb155b2b4)) (leaf 0x19623445883)) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11ae2e26e)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x129822)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x15069928c)) (leaf 0x1f23d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xd159b244)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x13866927e)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1035ff3fc)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1538f6)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x11e88c)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xa212423809) (leaf 0x12a64d276)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xf7de825a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1626bd296)) (leaf 0x2023f470881)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x12689c)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x143856)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x134838)) (leaf 0x1a232463889)) (.fork (leaf 0x1021e43b869) (leaf 0xea1942a845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 0 3 (by decide))⟩,(up h 69 [70, 65, 101] (by decide))⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 9 4 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 20 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 50 7 (by decide))⟩,(up h 128 [126, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee35c5b897)) (leaf 0x1f61ec3583b)) (.fork (.fork (leaf 0x820e41b819) (leaf 0x11361f26a)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xe25bd24e)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x148689288)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xc758730c)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x130e5a27a)) (leaf 0x1be36c4d85b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xfcdf225c)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x14e86c)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x11b806)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0x10210418821) (leaf 0x1398c2)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xee5d5254)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xd219422825) (leaf 0x1576a7290)) (leaf 0x1141f5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xd65a5348)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13be704de)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x108e0a264)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1568fc)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 61 [53, 29, 125] (by decide))⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 28 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 14 3 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 43 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 6 5 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 36 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 47 6 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 10 7 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 25 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d239c728e3)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x118e2a26c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xe75c7250)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x14685c)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xcf597242)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xe214426849) (leaf 0x13766727e)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1025fd3f8)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1528f4)) (leaf 0x18620c21803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xc05792f0)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x18a19426845) (leaf 0x128649276)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xf5de4258)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x14b866)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xdcdb2362)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x14267d284)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x10de14266)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21dc33837) (leaf 0x1722dc1c837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 8 7 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 4 5 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 19 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 50 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(prev h 12 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 41 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec5b8b3)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x115623444)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xe45c1380)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1458da)) (leaf 0x2023c4778d1)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xcb58f240)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x13466127c)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xff5f73ec)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x150870)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xbc5712e0)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xaa13422843) (leaf 0x124e42274)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xf1ddc256)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14a864)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x12581a)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13f677282)) (leaf 0x1ea3b4728c5))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x10ae0e41a)) (leaf 0x1111c5)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x2b3)) (leaf 0xea1941a825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 14 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 3 4 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 33 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(prev h 25 7 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(start h 1 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0xb355f2bc)) (leaf 0x19626c45883)) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x138840)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xea5cd252)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x152e9e28e)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xd2d9e33a)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x139e6c280)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1318b2)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1548f8)) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xc3d802fe)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0xb212422809) (leaf 0x12c651278)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12e82c)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1656c3298)) (leaf 0x20238460881)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xdfdb824c)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x145683286)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x110619430)) (leaf 0x1d236464889)) (.fork (leaf 0x1021e434839) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(prev h 0 7 (by decide))⟩,(up h 69 [65, 77, 101] (by decide))⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 16 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 9 7 (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 5 5 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 51 6 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 13 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 42 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 27 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023fc4087f)) (leaf 0xfe1ec3585b)) (.fork (.fork (leaf 0x820e41b835) (leaf 0x11161b268)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xe05b9370)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x145e84506)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x11f80e)) (leaf 0x10d197)) (.fork (.fork (leaf 0xd214424809) (leaf 0x12de54278)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xfb5ef25c)) (leaf 0x17a2ec598ab)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x165ec4586)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xb4d62234)) (leaf 0x15a2444688b)) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11e635270)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x12a824)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xd219431825) (leaf 0x1546a128e)) (leaf 0x1ea3cc72875)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xd45a1246)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13ae6e280)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x105e04406)) (leaf 0x1161bf)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1558fa)) (leaf 0x7a0d40e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 61 [63, 53, 45] (by decide))⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 13 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 10 1 0 (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 21 4 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 51 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 1 3 (by decide))⟩,(up h 70 [69, 72, 86] (by decide))⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 10 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 24 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de39c678c7)) (leaf 0x13224444809)) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x116e2626c)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xe5dc4250)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x14c691520)) (leaf 0x1ee3d4798b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x121892)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x134e624c2)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1005f93f0)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x173ee02a0)) (leaf 0x3f07c0f01c030040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xbdd742e6)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x125e44274)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12c8a8)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x15deb4566)) (leaf 0x2023e47a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xdbdb024a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x140e7a284)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x10c611266)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x2b9)) (leaf 0x620bc1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 15 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 55 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 3 7 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 33 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 49 5 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 12 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 41 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 26 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(start h 4 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2ec4f89b)) (leaf 0x1021fc3d877)) (.fork (.fork (leaf 0x820e41a819) (leaf 0x11462126a)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xe35bf24e)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x148e8a512)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x120810)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x132e5e27c)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x12f8ae)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x16ced229c)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0xb8d6a236)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12263d272)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x12b826)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xda19422825) (leaf 0x1498e2)) (leaf 0x1fe3dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xd7da8248)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13d673282)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x109e0c264)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x15787e)) (leaf 0xf616c1d81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 63 [64, 61, 59] (by decide))⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 28 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 14 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 37 3 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(inc h 2 4 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 32 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 11 3 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 40 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [13, 29, 45, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xb0d5a2b2)) (leaf 0x15623445883)) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11a62d26e)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xe7dc838e)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xd619431823) (leaf 0x14fe9828c)) (leaf 0x1f23d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xd0d9a244)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x137e684ce)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1035ff260)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x153876)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x11e80c)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x129e4c276)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xf75e725a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x161ebc576)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x12681c)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x142e7e4fa)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x10e615428)) (leaf 0x19231c62889)) (.fork (leaf 0x1021e43b875) (leaf 0xda19426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 0 2 (by decide))⟩,(up h 69 [70, 65, 85] (by decide))⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 15 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 9 3 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 20 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 50 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 41 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be35c4f897)) (leaf 0x1f61ec3585b)) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13583a)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12789e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1448d8)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xc758723e)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xda1442680d) (leaf 0x13065927a)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xfc5f13e0)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1696cb594)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xb6d66234)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x139842)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xeddd4254)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x156ea6290)) (leaf 0x3e83f07c0f51c83505a074)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xd5da4346)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13be70280)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1328b4)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x15687c)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 61 [53, 45, 125] (by decide))⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 36 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 21 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 1 7 (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 17 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 47 5 (by decide))⟩,(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 10 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee3cc6b8d3)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x11862926c)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xe6dc638a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x14d693524)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xced96242)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x136e664ca)) (leaf 0x1121dd))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1025fd260)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x152874)) (leaf 0x14620c11803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xbfd782ee)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x18a15426845) (leaf 0x13b8c6)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf55e3258)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x15eeb656a)) (leaf 0x1f63cc6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xdcdb224a)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x141e7c4f6)) (leaf 0x1de39c71867))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x10d613424)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x63e)) (leaf 0x720dc1a833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 15 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 8 6 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 38 4 (by decide))⟩,(bitC h 45 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(prev h 4 4 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 19 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 12 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 41 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(finish h)⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3cc5a8b3)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11562326a)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xe45c124e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x149e8c516)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xcad8e240)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x133e604be)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xff5f725e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1706d929e)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xbbd702de)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xaa12422843) (leaf 0x13a8c4)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xf15db256)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x15b6af292)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd9dac248)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x13ee76282)) (leaf 0x1ea3a472865))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x10ae0e264)) (leaf 0x388350660c818a30842044)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x18ff1862e)) (leaf 0x15a29416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 28 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 14 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 43 7 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 54 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 3 3 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 11 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 25 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0xb2d5e2ba)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x11c63126e)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xe9dcc252)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1478de)) (leaf 0x1fa3d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xd259d338)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xb615429843) (leaf 0x1408d0)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x131832)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x154878)) (leaf 0x13a2340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xc357f2fc)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xa212422809) (leaf 0x12be50278)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xf95eb25a)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14c8e8)) (leaf 0x2023c470881)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0xdf5b736c)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x144e82502)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x110619268)) (leaf 0x1b234464889)) (.fork (leaf 0x1021e434859) (leaf 0xda1ac32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(prev h 0 6 (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 16 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 9 6 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 5 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 128 [120, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(prev h 13 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 42 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 27 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be33c4f88f)) (leaf 0x1f61ec3985b)) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x111e1c268)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xe0dba372)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x146685508)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xc658523e)) (leaf 0x114197)) (.fork (.fork (leaf 0xda14426845) (leaf 0x12f65727a)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xfbdf025c)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x168eca29a)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xb5d64234)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11f637270)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xecdd2254)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1488e0)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xd55a3246)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13b66f280)) (leaf 0x2023846e8d9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x106e06262)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1857032aa)) (leaf 0xea1541a815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 61 [57, 45, 125] (by decide))⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 27 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 13 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 6 3 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 1 5 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 31 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 17 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 10 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 39 6 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 24 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235c6a8d3)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x11762744c)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xe65c5388)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x14ce92522)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xcdd94242)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13666527e)) (leaf 0x10e1dd))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1308b0)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x176ee62a2)) (leaf 0x11620c05803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x11d88a)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xca15424845) (leaf 0x126e46274)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf45e1258)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x15e6b5568)) (leaf 0x1fe3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xdc5b124a)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x14167b4f4)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x10ce12422)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x2bd)) (leaf 0xf61ac1d82b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 15 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 8 4 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 38 3 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 33 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 19 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 49 6 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 12 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 41 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 26 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(start h 6 (by decide))⟩,(cycle h [21, 29, 53, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee39c5b8a7)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x114e2226a)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xe3dc024e)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x14968b514)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc9d8c240)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13365f4bc)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xfedf625e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x14f8ee)) (leaf 0x7506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xb9d6c236)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xc614c21803) (leaf 0x12363f272)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xf05d9256)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x15a6ad292)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0xd8daa248)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13de744e6)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x10a60d264)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x18bf102ae)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 14 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(inc h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(inc h 11 5 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xb1d5c2b6)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11b62f26e)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1298a2)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x150e9a28c)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd1d9c244)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1386694d0)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x103e00260)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x17def42a6)) (leaf 0x7a0b40e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xc2d7e23c)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xb212423809) (leaf 0x13c848)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xf85e925a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1626bd578)) (leaf 0x2023e478881)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xdedb624c)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x144681286)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1348b8)) (leaf 0x1b232463889)) (.fork (leaf 0x1021e43b859) (leaf 0x1a233c2884f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 0 4 (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 9 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 5 3 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 50 7 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(inc h 13 3 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 42 3 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14227c4e89b)) (leaf 0x104a07)) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x113e2026a)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xe2dbe24e)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x148689510)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc7d8830e)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13165b27a)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xfcdf23e2)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14e8ec)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xb7d68236)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12163b272)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xee5d53a8)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x157ea8290)) (leaf 0x1f23dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x124818)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x141852)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x10960b264)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x1887092ac)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(conC h 1 (by decide))⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 28 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 14 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 6 6 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 36 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 21 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 2 2 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 32 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 25 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3cc728e3)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x820f41681d) (leaf 0x13783e)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xe75c738c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1468dc)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x122814)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1376674cc)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x102dfe260)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x17a6ed2a4)) (leaf 0x12222408809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xc0d7a2f2)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xce12423843) (leaf 0x128e4a276)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x12d82a)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1616bb296)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0xdd5b324a)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x14267d4f8)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10de14426)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x20230440841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 4 6 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 50 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(inc h 12 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 41 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f63cc5d8b3)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x13683c)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x128820)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x14be9028a)) (leaf 0x2023c4768d1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xcbd9031e)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1346614c0)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xffdf825e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1508f0)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xbcd722e2)) (leaf 0x13625c49883)) (.fork (.fork (leaf 0xca13422843) (leaf 0x125643274)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xf25dd256)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x14a8e4)) (leaf 0x1ee39c6b877)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x12589a)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x142854)) (leaf 0x1ea39462865))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x133836)) (leaf 0x1131c5)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x2b5)) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 44 4 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 7 7 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 3 5 (by decide))⟩,(up h 73 [75, 77, 65] (by decide))⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 33 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 26 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(start h 2 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x11a804)) (leaf 0x1962ac45883)) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1388c0)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xeadce252)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x15369f28e)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x123816)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xb615429813) (leaf 0x13a66d280)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x105603262)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x1816fb2a8)) (leaf 0x7e0bc0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xc4581300)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xd212422809) (leaf 0x12ce52278)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x12e8ac)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1656c3584)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xdfdb836e)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x145683504)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x110e1a268)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 69 [65, 85, 101] (by decide))⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 16 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 5 6 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 51 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 13 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 27 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4346844da38f1e08043f081fc9b430c243c34d9f857e0aec6824d9d85420a9c6844d9b97b62faa6adcd5b14ad36666ad8a549b2f356c5294d959ab629426c9cd5b149d34b6696896c9b2334b44b54d8f9a5a25a26c6cd2d12cd362e69689649a5334a44af4d899a5225726c3cd2912b5361669489589b0734a44ab4d2f9a5e25026c0cd2f127d35fe697893c9afb34bc49d4d7b9a5e24e26bccd4f126135de69b88d89aeb34dc46b4d739a6e23526b8cd3711a535be6a188b69a7b34f44534d6d9a7a229269fcd3f113134ce69f88969a9322246a48d3310f535ae6a488769ad31e042ec4d678f0a12026b2c78300a5358e3bf803a9ac309b42eb87949abf1d542f786f09abb04043c44d5b9496344c5264d59833a1e326abc78901fa301c0814d55851a304414a4d538f1614f4402853a9aa322bc4588c9f88da02243c94d2f926a344449b4d2992a62554695c78d02a214743c74d3992861f6c4a24d3592de25c4698c17d0f1934b64b08d1912c534ee25180c10f213536490891f11e61f5447a4d47921203ac4854d4f9a9e246c484890b1a82353c6a28d371236351c46488d911d6353c69b8d431236351c48e8901120623cc47a88e711ae35344634d4191ba1f4446f4d479216242445f87cb1181353e6a78d471a6e236c6a288cd1a8222f469e88ad1a7634b46988d351a7234ac6948be917ce20f2694cd29109534ae69588589a7334e44314d359a6a21c2698cd31110134b669688909a7734ec44f4d479a6e35146a18d3d1a7e23bc47888dd11be236446488cb117e230445c88a71132351c6998d2f10f221ec43a8869193e219a6a3c889110622140798d469a9f34dc6a28d43120a241c47988f51a9623ac46c88cb1a9b22dc45787c51161352e47a88f311ba1f3c46f4d499a92219468688669a9334bc4344d4789a21e2269bc8cf1a2e23426a2cd431a8222ea6a1cd431a8a34dc6998d2f11162234442887910f621d44348c9d10cd351669f889a9a8734f44544d419a8234fc69d889c9a8334f44554d3f9126345444a4d3d9142343c4514d3b9a5a34dc4474d2d9a6234b443f4d319a6a34c44374d359a7234d44304d399a7234ec5f38be5107534ee69488489a7334ac42b4d379a5a34cc43e4d2d9a6234b44364d319a6a34c442f4d359a6a34dc5f28be3107134de69488469a6b34ac42a4d339a5a34bc4354d2d9a6234b442e4d319a6234cc5f18be1106d34ce69488449a6334ac4294d2f9a5a216c6978d3117be2f744194d319a522102697cd2b109d34b66968d2f17c22f7c41a4d2f9a52210a696c8511a571e0c4264d298efe20fa693c0091006002a692c0091002002a691c0090ffe002a690c0090ffa002a68fc0090ff2002a68ec0090fde002a68dc0050f6a001a68cc0050f66001a68bc0050f62001a68ac0050f5e001a689c0010f5a000a688c0010f56000a687c0010f52000a686c0010f4e000a685c7850f021e82684c7830efe1e7a683c7810f0a1e72682c77f0f061e6a681c00b0efa0022680c00b0ef6002267fc00b0ef2002267ec00b0eee002267dc00b0eea002267cc771001533de3b1800a99eb1c840054cf38e3e002a678c71d001533be38d800a99db1b1c0054ceb8bfa001a674c5fb000d339e2fc800699cb17dc0034ce38bea001a670c5f3000d337e2e6800299bb172c0014cdb8b92000a66cc5c70005335e2e2800a99ab14ac0034cd38a52001a668c527000d333e2928006999b148c0034ccb8a12000a664c5070005331e2828002998b12440034cc3891e001a660c48d000d32fe2458006997b118c0014cbb88c2000a65cc45f000532de22e8002996b116c0034cb388b2001a658c457000d32be22a8006995b10fc0014cab887a000a654c43b0005329e21c8002994b10dc0014ca3886a000a650c4330005327e2188002993b10bc0014c9b800e10b40024c99800e10ac0024c97800e10a40024c95800e109c0024c93800e10940024c91800e108c0024c8f800610840004c8d8006107c0004c8b800610740004c898006106c0004c87800610640004c858006105c0004c83882a0022640c413001131fe208800898fb0ff40044c7b87f6002263cc3f9001131de1fb800898eb0fd40044c7387e60022638c3c9001131be1e3800898db0f140044c6b86520022634c3270011319e192800898cb0c8c0044c63850a0012630c2830009317e140800498bb09fc0024c5b84fa001262cc27b0009315e13c800498ab09dc0024c5384ea0012628c2730009313e12b8000989b09540004c4b84a60002624c2510001311e1268008988b05940024c4382c60012620c161000930fe0af8004987b05740024c3b82b6001261cc159000930de0ab8004986b05540024c3382a60012618c0a5000930be0518004985b02840024c2b813e0012614c09d0009309e04d8004984b02640024c23812e0012610c0950009307e0388000983b01bc0004c1b80da000260cc06b0001305e0348004982b019c0024c1380ca0012608c0630009303e0308004981b017c0024c0b80ba0012604c05b0009301e02c8004980b015c0024c0380460002600c02100012ffe002801f000d2ff6002801d000d2fee002801b000d2fe60028019000d2fde0028017000d2fd60028015000d2fce000801300052fc6000801100052fbe000800f00052fb6000800d0005) (q (ReplayFast.packedGroup 6 0x3bae6cf830505f93ba668d8d089dcf28c46bb8a2e9dcb280c50289f513ee27a43f689e09dc715cc3c74ee18f0e036c3e680d89dbf16942c94d49852a1ee41484d7984d21e4a73bce7708a61e226a3c1a50f19352e39e87370f4934de3ca87450e921e4c134835a9a8b1e5413483e706b5350e337866b0f49353e3c380e30f72037a6bac72b0c521e4a6e5c78f08f6372a6bbcd771aea092c3c64d758b7a1e226bbc791048209143c785bf0f1134be23d84da9a53376c72a4d2d85be19cc3c94d399a1a11026edc13b1bb61e2a76dcedb1a7234b46948d8112a234bc6bb8d751a9e350c6a28d371262247c49988dd1a96351c46f88dd1242247c45788b1018a12dc3c34d47916e232c6a388df11ba248448f88bf1182039c26587889a8f236446388d711da24046a389169aeb35d44738d791a9a23f26bbcd791a9a35dc48089191a9e24ca69cced312f53b6e4c7898d1db625f469c897e9db736044a68d891b2234fe76989789b03360469f8d3d12323b6c6bb89029a7f24bc69e89131212242c49689210fae247a69ecedb11fe23f46a58edd9ae6238a76dcd731aea23a26b9cd731db63b7469e8d3f1db2352276ecd5111693b6e76288c49db33b643c4888308a6221276cc8831cee221276bca3d1a3a28fa76aca771a3629e2752cea50f122ce418e8b3a9d4b2ce43608b3a9adf35bc7528795171a1c445c74d6f8f162e341d98b8e9d4b2e347298b8e9bfb37f45d68e9f175537f63ca8dfd175a3a945d54dfd9bfa1e62692cbcb1a4a2f3269acbd31a4e2f526bbcd7511da35dc7628d45119135d66ba8d351aa235ba69acec5118d35464578d510f0e021c4584ed392de3b4c4b78d350f2214c44b84ed38f1625c40bb87969da329a42f88a6a9d9f020c03f87931d9b1a743c34ecb83ee1e3a764c795065a3742763c78d035e010c6dd4ec5917e37644604ec3923e248428184fd1a153b065598ac715922ae455d8aad0fee2a9275fc07d00e530d63c6819d186a068275ecd0b1d77345c6844eb9866209841b24eb78f3218bc74a4eb59a26097c12c4e378f0e0c2c1818e371b593ace5bc838516f53ac624a844508813abe2668dac9d5b0ae41578d089d5700cc15c828e9ccf1e3c0a38e669d531e6439288290e593a9e100878e9d4b0f64751ce9f0f293a8629c878a9a6334c429887909d3f1d0c1ee87989d3b1e2426f8e6d1d3713ac6854e7f840608141048d09055639fc3d14e99838e07246824e93852a35543ca836306b631847494e979b4a00c406e4e958e7e1b243974e93987e3422748c5ad04661e2a629cc531a113a3e1ce83a90f453a362f786669d171f1c0f44e898f1605bc3c5813303560642743c205026607aa742c0df01ca16a401a878a9d073694684803101c93a061f0820903cd39fe1ce82ad052939f60e480729cf708140e3812b03d539e605787889cef01443c64e758f2a0e94198835a9ce70dec1be8d089ce30cf419d8d049cdf0e7c1d587a29cdb1e2426f8cbf09b539ae6ce828e9cd3195c3c94ceb8cce33ac32e4e67840a07fa732c1f703fa30dc731c2071a11398604280da9cbf08a411b85929cbb13fc28087a49cb71c1438086ff0e06342c27c84fb0f4939665bc870716f5395e34286871a1539560f287c303d1394e1d387969ca3041c6858d1b1b49393e56f864915c1393623484c29c97151c2a587a49c9330d46844de18c863782723c7910a5a159c2c94dfd97562eb46fe87470f2539163c885b70abe165a721c5a90b253906341867d1a1538fe1f382cc9b7b1e346de83bf1c7b1f7c0d14e3b8446165a71ccded0e4938de23587929c6b26ac4e04e3393ea082c4fb4e318d721a52717c80709c938b63aa863b0bda38ae333880b0cc138a608287889c4f196c3c94e258cce20343324e2387161e8a710c6f510461be270fc5110a1538763aa8db30de934865ce8d21173d33ae6608cea9c372de45bd870b0e1a342a702c5ef0eaa381270cc789048e041a70bc1070f1138563c487c90201384e394881f0e5d37666ec847d0f11384656e8af09c1f2d1468f8b469c172edc7054e0d8f12090c0804d239a462f02705cd23177d380e70187929c131da43a885bb0ee5334e3c5853919a614da6fdc7551bf5381e24984649c0b37b432e4e03859e1fd41684e018f1a0ef46dd4dff96f20dfc5bd4dfd97560fa45d64dfb8bde19726fcc67f0f49348e5dd8d23177937de2b485671a0d37d66d987249bdb18f46f64df38b2a207c2cd4ccf8f1e18dc6e587591b9a15d46678d0a9be315942b18d069bd337a43c34def8f0e16a424b84c2997b32f46834ded8c76341a6f5c1a70f1937a6261880f0981379e3a787530f4937961af87f506c1378e332882b0cbd33ae6758d0a9abf36cc6af4de18c82341a6efc55f0f31377669183fe9bb704f428a87949bb3024c23f878e9baf08943c84dd5865e0cd46e9cd5f0f3137463ca835b06c630fc1bd8d089b9f1e340a783b91ab1373632e8ce50cc5372e3c787590ae537263c781430401371e2a085451b5137160e282249b8717b432e4dc18cca20943314dbf8eaa18a432e4dbd8e2e36ee0d0878c9b73349c3b387150ea21dca6dbc6131046185a6dac7450e920b326d9c6d50dae341a6d8c2c1057a19746d7c7550f3136b626387869b571ab435987a49b5319b43388d0a9b4f13243c34da58216) (ReplayFast.packedGroup 6 0x1e440b781811dbe1e2a74bcbf917ee1e1c0578e96a00734340258024a0031afc18f4ebd8572187431282af1d79381e31e84671a1e156423b8e069fff1b142444ffd8e32177a7fdc7190a413fe63b085dc9bfb1dbc2424d258eda1a9a6b7c3c300a935ce20783f09b1336246b94ec59b12243c7628d6f124d362e6c48d8b1a4a2442690cd211bf93a967528dfc9fef2ddc5c14ff596ea2e0a7f9cb7717013fc65ba8b809fdf2d6c5b54fed96b62da27f5cb291a653fa65838b1a9fcf2c1458d4fe5960e2c627f1cb0516313f8656e8af29fbf2ad45654fdd956e2b2a7edcab515993f6655b8acc9faf35f45504d5b9436356a7eaca1d1ab53f4e4f98a069fa327c45034fcf93e628226c0c9c913b53b6e76d89b89aff3b6c4db4d73921e362a6c4cd891ae623926c4c8e111f5366e5e18d9a9b232f0c5e34fcd9f9a268269fcfcd133d3b6e7e68edb134536366c689869f9b3f3469f8d911b1235fc6c0894e9f9b36344c54fcb9b1a26226cdcbc51b35348e5dc8d229bfb2ea46fe4efb974e3bea690cb8b1a413a965c48d209ad72e1c6b54d33966e34ca6b6cb351ad9383e5998e0f1d4a2cfa707ce0f16953f2657b8fc795c63f165698fc3957a3f065538ed19dce2a4a6beca671af936165328d849b0f298c6c34ed594be363a773cd931dce3b5452e8ed114d93b5676a8a7a9dcf2a145434d5b945a356a6ccca2b1b31365e5148d969daf28946ca4d939f7e364c76b8a231dce28ca76bced714813efe5068fbd93f23eee4f18fb9939a3ede4df8ed9935235ee4ca8d839da626026c5c9251d893b4e6b78ed31b16360c4a389231af53b4e76989729adf2434692c8e111ed35c643a8d709a6b21cc6b84d9b9b3634d46928bd09a6b34d45ec4d9b9b3635bc6928bce9adf34d45eb4d219a422e6c6b78b929a4334845d14d6b9ad62e646b78b909ad734845d04d339a663a945a14d339c1e2d3a6b6cd6d1d4a2d026b6ce0f169935466a88ea5167935467078b489afb35f46a88ed114e9354676a8a829afb2a145474d859b0a35f47688a729afb3b545404d85950a2a326c3cd871b0a3b445384d859daa29fa6c3ca851515363e6c78d871da229ba6c3ced514f9363e5428a889ab7356c6c78ee71475363e76b8a489b3336646c78ee71471363e76b8a469b2f365c6c78ee7146d363e76b8a449b2b36546c78ee71469363e76b8a429b1b36346c78d7f1296361a6c6ced312ed3b167628d8d1b0a35f44a44ec59da625d26b8cd711d8a35446b68d331ad63b627dac449006e1e1a7d9c3350d9e1e527d8cb950e2e2e5a7d7cb2f06162cb2629cd13052a355462982589ca311ec3c48dd908e639426bac3d707d60f9c6ba4e659cca1e3a73ecd0f012239f27d6cd1102f205240944fab9a2618042f585ce9f53343c03c80729f4f1d043ca87490e8a35e41b14fa59a1e02a404880729a6f1d0469b4e8b840a04cc7458e869d6334347584e1f9a22387a72dcd0f1cf93a5674a87989cbb1bfc3808e5d1cb539363c3849d1c9938266878e069bab0cb46ea4d279a4e38227d1cd770b8137163c882291b893e863c384c51012369a7cfc79518b231841af4f9d8f1606343ec818e9c2b38547144de59bca1e526f9cdf30f213e6e68b80a69f3315d43c74f978a7e1e2a7cac2cd0f253e4e68985ce9f231b843ca4f8f9a3617fa7c6c0df0f0d3e2e26187869f1313143c34f878b2e1e427c2c5930f213e0e32c87929b731adc6dc4d679bb2359a7c0cd2b0f0a147a7bfcd1304b13df61ad87949ef734440944f7985961e4a7bbc2cf0f253dd616987929a3f347c1954f7385a21e4a7b8cd0f00e53dbe06c87869edb036c3c34f6b81ba1e1a7b4c0e10f0d3d9e68680249ecb068c3c64f6386c61e527b0c3590f293d7e1af87949ebb0d743ca4f5b86c21e527accd1902cd3d5e0cf878c9eab064c3c54f53831a1e2a7a8c1890f153d3e0c7878a9e9b06443c54f4b87321e5a7a4cd110a153d1e0fd878e9e8b07f43c74f4383f21e3a68ecd1d049d3d060ff878e9e7f1b8c3ca4f3d8dca1e5279dc53d0f153ce629b878a9e6f1b9c3ca4f358e521e62799c72d0f313cc669387729e5f1c943cc4f2d8b321e42795c72f0f313ca639587989e4f1c9c3cc4f2581fe1e22791c0fd0f113c8627087889e3f343c2324f1d89ca1e2278dc4db0f113c5e27187889e3313743c44edd89be1e226a0c5950f213be62c887909aff35fc77c89291256248448f8d4d1a823be44948d4d123e248449584f10f12242c48788f91dba237469d88de9a831e1c0898909121e23e476e8d3d91ba02e446f4ef99df234f448589091a8234f44848f191df23c5c76e88fb11c235c47628d511ada34cc76c8d6b10e61eec43a4f199a7a242477c878711ea23e478b8edc9a8323cc47c8d411db93c5e46e80b111bd3c565848e4116153c4e3c885a91c8d3c460c5878a9e1f1e643ab855f1d513c3605e80bb1a093c2e2a48da89e1317bc6df4f078f1a05e40a48d589e0b1e24123804901f93c0e1998d049e03040c3c44eff982a342277ec3990f2d3b6676c88869a7b34f44894dfd9bfa2ec277dcdfd175d3be669e89149aa335444594ec59d8a230a77bc033182e0a3a73fc207040a34241328e7f05293bd60f387dd03d53bce55c82a915753afe68782bf1d7d3bc64fa857913ed3bbe584867316153bb61468c59051d))) (q (q (ReplayFast.packedGroup 6 0x35c44c9878d0f1625fc8558d8d133626ba7d7cfaf1fd534d669a8faf1aa1383e7d78e0e9f9735c47e54ed79e763b5a773cd711e76439c7738aae9b0f3cec6c34fbb9ae2439c7dd8a149b0b3cec6c24fd79e763f5a69fcd711a7d44ae6b88d8c9da7439c6b88ed29f9b35c47e64fc3a1ce3cec6b88fc315f13b466b88f3b21ce3b427dfcd7121ce3efa7dccd7121ce3ee27e3d0e71e7635c47e34fc1a1ce35c479d8fc115a93ef68738d711f793a968738d711f76283a6bdcd7121ce35ea6c1cd7121ce360a6c5cd7121ce362a6c4cd7121ce362276ccd7121ce3b644f54d819afe3602807cd711e76439c8074fb19f623a92690cfb11a4135ae7d88d6a9fdf34d47f74fed9a6a3fb26b6cfaf1ad934ce7d78b2b1a6544a669a8b56a24f34d45ac5125893a127c6835123829a3dea6e2c791047e3712890cf11181e3d326ebc7910fa6375a88fce33140544762c0857f1a15446e7b487b71f19446631886331a0d445e1dc814b1ab1431639f90c4a22b316c6844ea18f163e5c40a8ea0a2273d5c3f28deaa2231e2c01a823120553af655c8ebd1575443e3c3830900563db2886c9f5043627da885c7990abe1d6479751098abe1e3a883c4730cc1441649084f1123d34f646e88df1a7a126c3c351038f22157c3c88e450b6e20642c84f3d8d92412c79e5101a1ce35c44c98d7aa1ff0a8c15287a2a1fb180c35886949cd302140438e68a1f71e1c7b587c31ed143e622584431a7143de3cb83ad02de3d2a87ac07f040e07aa879c75507dd43b609c90eca1e31e1c01a83111cc143be0a78d46a1370f9c84d50ed806a0ec40ca4edb8f22350479684a91bed43864d290ab0a8e1e2a875cfb116e642e47fb8d211ad6438e6918efb1c16438a6bfcd711afe43ac4c890e921c23b6a875cd3f1db543a6855897c9a6b1e5c5a88fb316a535c64a18ddb1289439e8738d711f6a34d2873c78b1a6a00e46b850e5a1961e1a871cbc91b3543866c68fcca1bf1e2c01483a502723c4281ac1ab206943764908113123d436e25384ab1a0d436602590d899c3339c670866699c733a46718666a1b300a47b34caf9e4232bc78d50d789da13bc3d24e279012389a86ac7891a16113c74e50d38f1213a42378f20a1a3009c0208f669c1311d470450cf8bde1bf2729ce530f2943361388f7ea1970c4c3518792a193318c1728d08a18f310c68450c58d923cd2861c47b0aed421e0469086a1830e6c3d150bf89ea3e3285ec759217711ec32e50b996fa2dfc6ff8b6d16dd426e042909aa16f26940e089a69d8b27d42bd89f69a9b264c7e24d899b12353476250b5837642ce0928d1ca1632a6455650af934a150c4d350ad9f1a30347b650ab934a06cc4d3508fa11e1e3a854cda91c5637042f384711a15429e23b8d06a14b19c42388662a1472d845b750a180fe084c77a509f8d5e1e9284ec9cb13a5426e09c81e2a13304343c4509793ea15f44fb4e579612395c585509582723d6a849c08f1f3542460218f56a11f11cc3318cc51f3142061bc9080a11b199c660865ca117248448f8123024e3422844cb011629421e03a8f709e7729646b08a5aa06f013481b4cb39e7232cc79d508596ca2dc45be50839a5a3422840c3770f4541fe4e989e8a0fb36a468585e30ccd41ee2338f1ea0f33c744058edca0ef1e2427484711e4141d623b8f1e9d470fac7514e378c46187c3d24da19b420c242748e36a0e702cc05a8d049ac335841358792a0e31c5c1de860ea0df17547d5506d875a00d4146506b9e8e1f7c7a2504187aa4102757c78708d23abc70450699df220647c3506788de13a427350658f160eb409c906502ea3c42832c78b075a04e412f90611e21418e74882271f0d41860b98d04a0bf14bc2968d06a0bb00a473050559a0a3a6482a505b9aee376478d505982963dea82bc787016640ca82ac12d02d23dea829c28f0fe60a4a828c52d1c3d3a7e74f83d51e51413e6078c131ed141366828e991f59412e38187051a1541260bd816f0f1634c472150478f1a40f46e74c9f993e1e1a822c78b035e00cc7ce4e3d8f1a38f46dd504387b6410674f8f26a07f02d480f4f0386623c0a730c7870462398281ec23904921e8a81dc5b50b4237ca81cc25d1efd40de01480b502da3d9a81ac1351e9940ce3c3823100f23db2818c02d204940be1308f7ea05b05ac0b88ef8a0571e2c1d881391ea21f8c7885029835606bc6845027810a3e52812c26907620a3272dc0791cb53a7e74f83e90f29408e11982271c8940863c58231025a3c4280fc02b02fe3d9a80ec4a51e3d406e36886d31a0d406636885e91f25405e34f83130f2540561d18f4aa02702047c64d5196aa2cc46a85011961a2c7a807cfc315fd40365728afea0172b9457c5009957e2b52803ca9515513b5654a8aae9daf3b5c76a500593f6283a7dbc9fb14293efe76c89e49b2b273c4f24d93939e27aa6bdcd7b13813b4e769899c9b1f260c4ce4fbd9da6265a7e2c983132d3f267e38fc9161d3f1e7e18fc715f53f0e7e18fc515cd3f0e7e08fc315ad3f067688fc115813b467738ed115553b9e7738fbd1b1e364c5304ee79dce2a5a7decfbd1b2a3efc5134fbd9f763ef45084fbb9f723eec4fe4fb99db23ee44f34ed99db23edc4e84ed99af63b644e14d7b9b0635ec4d64d839da6360c4cc4ed39b163b4c4c24edf82f6) (ReplayFast.packedGroup 6 0x3b427e0d2291f81497e40d8f2aa1af1ccc86b51a9893246a292ecea31e55496e1888792a4b302f40248f66a4af0e947a552558f321d143148f34a4a71e643b586371e5d49463ca813706fa3d6a84eca031dca3bc484e4c7398ea31cc7ad524f87ce078a926cea30e82078a7d9cfb30f2d492e4d28549134d49262f1866d1c49491e55c86251575491671989fea4871bc441686f2a44f2de45bd870d244d49066bb8f1aa0fb429483e4d4f9a36342a614cc291a9d48fe03f80e4a47b0334068828ca47730fc7b151c180fe47028b5c76b22d548e610482030f4548de8f78f2ca46b1e3c102814722b148ce3c3810b1a9d48c628d8f48a45f1e6431f8f2ea45b3a8c1ea8f32a4571e2418c804b1ece03346ae5229944247bc50f4fcd9f9a264c4cd522796f245845bd52259d461cfc7bb522389e613d46855123838e0ce48915221810a08c40f1921f8fd6078290ec47b195d486e1378f7ea4330e8c12f828ca1b305d486c52178f0e0c4401a8ee0a42b1e340b78d58a42712942548d06a42306c40d687a2a41f11a478f520d8cba209c32f520b9a12398c0418c21985230c46108f9aa4130c0c1348d54a40f2bb45be920596022dc458a91d92311480e24b859c9b8718ec6e15201a38e47fe7778b109bf319dc6fc51fd8db21e528fdcda91a16179c33351f9860e1e8a7f7c9f5042e27da7b9c7931ee61f1c7ba4d878b6e3be27e7c4090f2d3f4e7e98fcf13ea27dc4f689e10fda277a893cdf31a82101c3cc4d339a66449a7f6cd331fd9365e6cb8d869a7f34fc4d94fcd9f9a26d2893d1271fdd47de8938b669afb383c5868b229b0b361479d8d7d154547d66c28a9ea253361454e4e0f9c1e44a26b6cb271ad947ce69d849b0f1147c669d84b10f1147be119878b046e16c43c351ed9a7612bc3c4509397fa424a79ecf3d0f29460e8c18796a04f1e4c1f39026a297090c8a55035a06a1e2a876c23121d9436605590d8a22f05e488b50c5a18a1e62837c6cb20dd47ae1d18796a03318ec80c503ba0761e4280ad0150f2d47a6751874aa27318e489c4f838c3a3ab43128f82a2c30e3c8b0505986724162889d1130f1941a68348790a3cf154c287852d1e9135a66b08d68a3cb35843c085daa1c343844d34d8f9f96363a809d0130f0d478e3c4808f1e0147863aa8f2aa3bf1d1479451dd8eb23ca2746c337067234127a2cf450ebe3a328edc73f0f31433619b90cca3b32c946b651d78c5611dc6e051d58c521d6433151d39f6a0a328e8c6290f3134ee05c8d3b0f0d473e3c48f010f7e38a27d7cfaf1fd947365488a98a39746cc8da87a2a37f46fc77787929843308461281e69a9f1e1c03f8d4ea3932c448e3d1291642383a725c9a51c96269a8e2c9a50386269a8e1c11709e21e22706c789009e3832835d06b0f1d30c66158c3103cd30a66148c2d03cd3c2e4d289a7215e3c2a8e0cbfd17f62fd47319092a333376423d9198a37f2c241728b0aa37b2ff45fd8921123e422c08b8787220a1e228ddcc031a0946e62db87889d231e4474891b79a8220747c251b595720adc55d51b395760acc55c51b185122ae28d7cab90fee2aea808d0111a6946b687b878ca3572d7c5b051a98d721a7434a4f558f163d543de8f4ca34f0c0c3c951a58f223be44088f2ca347044c27e8786a0f7153c23c907aa237446c3c351a198be34228cfc78f13be3bc48cec9e913fd3fae3c388f51fd542166b591272109466e01781af0329424e6d290929cc708147314f6f8f0e00d41188f6ea3333e6c103878ea0bb1e1c1828787016a41728cbc6350c72341a8cac02b05193b263ca83e704ce3b22860c3a121813b965028ee513be27a274ac7551d29464e2228d38a3233b1484b8d0a9c472de45bd8eb31c4544764fa911d13ed463e14887f1051d46361d18e6a9cff0e8c73f518b815202ac6825161871a342438591609def3bb477b8d08a313449c5b251878f1605cc8b45185877a35628c1c3bd2029460625a84b31a0d45fe79187cd1e4945f66ec865ca0b305e482c517b8d621972724cf4d224239228bac5570abe45d2721c79120be390a8b7cc89190a45bc3c84ee38b6e3b8a79bcf370f2945e61d28f7ca2ef011470a5175a2ca1e3a8b9c5a9025a1e2a8b8d05f1cbd327e0438c9ea2d31e2c1d691689cff414c0188e7ea2df169482f8f84a2db31c43d15145a28a1e3279bcf91102a3cda8b5c55f0eae1cc28b4c0351e21459e0188e6aa2cb04ac1028e54a2c700c487d51619a2a342a8afc79504d23a4a8aec5ed1f25456e3a08730a2b31e3c7a087c91e8d3d963c68f650f7e351a8abc12d22ab08c40f151539ac2174c7ca51519a623d2a8a7c23703c5453615a831100620a3a636cc0f180a3d92635cc6b18da1e8a8a5c7911aee091c8849068a2931ac47465147888a37da8a2c0432287091c6ac51418d921d543985099894212b484c8786a27f1e4c7bb8f7500fa0974682513d81063dda65ecd5d18463c8a66fccab19be32f289dcaa5158a2a448035139894e41d289bc7571e5d44d67b68c291ed53a6e2748e9a9b6b1d046da82690f2944ce13483a305193d4e7888c3b1ea530f60f18c3d03cd44c61318294a25f043c08887a29ef704ac0a08f7aa25b1e541d18d449aa330b461481e09beb1e643ab8df49fd736246c590dd12113e0e68c8d0a9c4f1e4c7138f829b1b)) (q (ReplayFast.packedGroup 6 0xe1c1c48da4a2ef1e240869176a6cf146c7714fa580f23e929a2c921123e4d14845536580f2453a771c78f08f63b8a861c75d0a36430a9b1cb1515ea2c029b0cda51ab93b5e0488f22a5ab1c341c792dfa5be4b5273ec07d1cf940863c5816920414c1e04593069d4b3a9476b50d582da43529afc389070e342297ed2fd16f14d763848b7aa6073ebc58a93029e4b1e248e18f24984b3b2c6128f40a69f4d3c9225327a64e398a6cbcaf515f9481e96792069f773eec6cb535ba0961bea6ebc791044e375a74ecca71a0d35c63c48e9b1ae23a729acce351b253d3e7a687b71e9d36366c692d0a6af3b549955355958a4b529a9c4970b6e4cd29a8cd771e594d3e9a389fe98f30c2414b4c7f98fe31e43d1534d86060bf29a5c90b1b114d264908119123d4ca6490891f2652422a6c3d2131b0d4c0648f811b26014d1e77889e0a00b401476b4ebb96f22dec70d838f071a3aea9a2cd1b24454d0e38185e50df54d061238f22a67f47dc5b85005a632401269ecab91576491c69e51618e1a4582992c97f0f161e344c990ab264944ee96a91af227546e699e80af23714cf68f680b71df14cee95e8e3313fd4ade3c58035256d4ce610b8f58a66f285c6cc53358a9a169c7c34e67a46a399a999cc1723414cc64d792d0a65f0a84898532d85f22c72995cac325a94ca668c9222a64f0aac91c53259f8a38d2991c1d103a63412990c2391a3937163c880ad1b894c7e3f58f42a5fb4bf45bd531d83ca1f640f3531b9c6a275298cce351b293c762378f1ca62f401c9329008a62b2a6c55653139b2a4a4a988cafd261f2b0c96a8ae8a61b3f2468d9190a57b27544ef919f13d24af2985cafd23914c265098d96a60f01dc7b8530591e61e1c3c48909220a3efa981d1d91fe246245b88b7d1ad63482980c11d0f454bfe14a87bd05254bf61c6838f1a114bee02480ab203d4be69098d0725ef114469c50038056400a97ac02b1ecd4bce8039008a5e30c24146517fa2fe1e22977c7890d7a11ec79052ed811e3422975cab91c6e2aea974c44709d63e82965c209040647e496552e7a3a63e2a7afcf5f0f2941f635e907ca5cb0c0c8af52e38bca187430852e19aee3d02883c671220d483e2ae8479241d4b7e75e8ac2a5bb11a496dc47720394b666178d08a5af080c7534e0988d23822875c12d2245434e2e99018a0b747bc2d4905a9e3b326464b8e9b1e3a201c8694fc993ea4a9c4fb4d7190163c72873d04b0df638842f285191a154a568fc92949e7714647104d359a2e342a865d0cb1b594b1601392c49c1f185440386189a7b18746854e0b8bde1af423d875d24193bee77d8e0aa54b3a8c39f8f7ca5574aac9528d3d1c1d48a69558d3d254a48a469a8f3b21ce35c47e48b1ea55b4ab48755101a54a34f48805009a5564022773d2a51a7a48a47734fbb9a7a4a947dd4fe1a5563f82708d2ab1c213b4e69e8ed29f874aac69e92a524523f0a768cd3d254a3b427dfcd3d254a3efa7dccd3d254a3ee27e3d2ab254a34f49148fc69f7b34f47de4ea59a7a4a947524d7b9a7a4a946bd4d839a7a360a6c4cd3d1b1138d69528e349db34a9469e8ed89b034a946c04d7fa54a35fc4e489dca01f4aac9528d3d2452403a691d2ad1a45382e9568e0aa5ab4aac56c52d3a54a271a968d2a513894b3e9558adaa59b3a8c1eb8f26a5970a546aa8c611cc54b2611581ad1e9938be7178f20a58f17bc37d52c5807e3d9a961c75f24193c960478f24a197432c14652c1805a02f480150d5805a496283bc789092e1af483b90d4a1c70c248364fc1a54a4aac69e8ed120124abc7e04d21a55a348487152bf9c66277a82dc78b02663d5462081e89ccf1e3c0a3878f040a399c82d8f46a57b28044e58d94a49b493495dc73f010a1e4a95cd2a51a7a3ef471a90e91af53ede7db8d96a56f0ec4788524f8262493a95ac35106aa3e52959cc4103d54ac63cc862f23bd4abe8d78aa4a55b2ecc3af8bb4a5572b3c9558acf0c5a2b42955c79305822b42772c9ef1dc94aa66bb82211f0d41061ea87991d4641044188f28a54f086c10b8d08a54b26ec95189bca23f1e3c4f089ed223d4a8e0e787910ac207343c752a180660a3a94fc25f1ebf3d8c3ee8f5ea53b398c77a529b861249ea842cb1521094a668c48b70a52f18043018d06a52b4a44146519586224652830c17520c13a2e745928aa527401476b518d9a1200c48c652919f6a00e43c5528f84d20a52946c031052d4a2e7318d09010607aa944c9f5041e27da943c9cb1c66274c8ce5285827243d2941c32f07ae425287ac23121e94a0640f840d0f2149fe0998194a4fb10243c8527b863202bc17e52799a7a1e2448590dd1b0549de2028796a32f341c8cb8f92a34f18fc31b8629234e0bf269dc1311f593fae7318ea69b1734f46c58fea9a7b237446f8d3d1a761e22922c9d513d2491293ad129156142168ec9084a12b1e541d29094a4e704e49105271810a1e1a937cd9d042643fa936c13703c9362e6c58d89220a242a935c47b0cd130366068c15052147e618091f8a4d32ae47568abaa4cf365c4ff8a12a4cb2ae47c18abaa4c73104684525fa4be3cba6ebc1c51bad49860978f7c98573e546158f749c1f48a47078d711e76439c7e48b229b2f48a46cb4ed7a4523b5a6ccd2291b313f569148fd49ab748a46ad4ed1a452) (ReplayFast.packedGroup 6 0x3ebc7f885ef1f62483469184d71df624246b58d8916fa3f145b88e35231236548ec9293162a2a6c9c98b00a3171e24027824725f6462c68280911c3204346d28e63274637242af8d74a78b4a8c72a8309183940560e49014983b081460e5207a15e492c8fd53c39bb217bc6df508b96da1e64314875523be01e46878e950f2a09a456f89cb1b0238cc3f9826516be3bcc7778af5174a125c25488f51b66362c7878f2b1d523f2c4f08ea31bee3f347e88c590bda275c84589ed14064cdc7ea93c30612081c8c653c3a63a25f46a69287261247d47ee8e111fc63ebc35e920d2786272c6c58fcb1f9a275c4f68a03266e47d47778af5263a39544be834d22022e145bc8d951fe24a4c7d88a9b240d4f0e2698908983f10143cc86290eaa33249cc91df27423a543ca825f1d3234ec68284090612099460f8ea32786332420287990c521d549cc91df1d2a1e5412f93a11d3209943f98c591a7634146879073092e12a46d98f0f1d5237dc9e28e9518b20fb41b986bd1d2a1e642f68403029e01e418487950eaa18a41de8dc31bb23ea496b840105e243fc9df9053185203348cc53c58d7a0c243aa8dc31bb241ac103918ca7871af4664840527321e64314875523be3a543ca82650812097c9d08e991a7634143f98c5906124f0a60fd39d1e561b5437786bd0ace484c2af814f00f21d549e1920d040a376460f53c3a206053c03c875527863bd49e291ef1b8635046ec8d771d4d4f1603c8c1f1bb23c229e1c2072319307e77a8ea723de35dc76d4c1d840e463294dc2071ca94b5e11c92d698373e4c6fb53618f323e14754849f1b65477e3cc855723bd40569d28f4aa56306dc66ec1b50f454c0e54c8ec115664b4c7ec8b01259e3fa498150b5a16a34228a7d21f229d481e6918ec1240d3a563cc86291d2931463d19239045a079a61fcc3f03c1332620287990c520ef43c7855f0eb233243b592531e523ecc39f879518a210143cc878f0eb2157c3148cc90ed63ca439f879504be33743c492531f660ef495880a9274a4052958d2b1080a332466e83190f114ac620287990f1e1d642af862919921dac794873f19ba3a8c95892530f2a097c3f98789009e3ecc3b583bd0daa1b5c8c19181274a452c9b0917f18363162628c7870942412480a4cdd8f321e3c3ac855f24a618a435a8ee30dda42f2664c4050f321e3c3ac855f0c5233243a293991e51332620287990f1e1d642af862919924e642048f290e7e33743ca825f0fe61e643ac855f27323ca4751910b1f660ef43c48319009e314494d80af202a4e9460e8c1f239e31646d24cdd8f0e16a49078f85093e37d2664c4050f321e3c3ac855f0c523b8c23d93990812442c8818cc92426337435e920ca78316a424b8df2a77f34246ce8047053d4ef61238dcea4af05bc92b53a582fe4e929ddcc3918863d929dccd2b1ab14ede10c82151a114ed66a690e92661481e9038efaa76716cc79653b18e1e1e929d7cb851ad53cfe3ca85130e0a3cfa610c07f184143e687c8d06a75b03941168e8ea75747bc2d48f6ca3331974715867323314ea60a78ecaa33b274c8ce93089a9b363c6a692d09a5f16dc69753a79b6645729b0c78918a24d8262cc795026e39546228f5a98a3314462c829ea74708149d1535da6ba2de276bc78902fe05e46828f0d1dad4e960bc8d04a74704dc72a53a1809a40fa9cfc5570b4a46429cecf2910623c9a9cdc7890216478a8c8cf8510263cb2923c7990d923c3a7edcaa51fbe3f6c55c8abb248e2ac430e9129232236664ff8d98a733102c3cb53979b2a362c992535f9242247c08c935ea6a736246c5890b26a623d29afd1bd26be4c029cac6fb102e1bda9b3c78f0eba4d9a9bad12926e94e4e76092d29f3311ec7cc52b18f321dac95852798f0e23d493c5391958e4b3a982c8f30f0e1e244849305220a4e3e9498ef11fc137c66f88cc71b954e367f08fbf1de24a4a9c5c1ab1ea945a63c5823122d1395e6488e56a7131e642a89254a70f0e9409c83e706c9366e68a8fc89a47348c6cd53858cc6208433053839cee41c2980d30112414e06751931ca6ff0eb463c53479f6e4d1c7dd4c79806a31e2718c4ad1c614df65888d6c9baf1e4411e8dd69d8b3b14761537ba3ea2ac29bcc02f1f3945ae39f916aa1d705cc8754f539ea634227a4c50d1e914b1e3aa92c6a33f467c98452239242488c48f51079042441a9bbcd891f894dd65589373958e4b4a9b8caf520154dbe01a83091ed94db61ed808503cd44769959355248e401c88e9292a4034034900516b8d9245aa921c75d0bde490a99dc9cb13a6364c99d536b96062c527f0c9cb1f724a4c95f8ea49b0b19c43325327a4720ac4993526fa4de084487f4e6597fa023c7324c6786020bf463392fea41f12749075207a40e35aa915c0b524553c7678e87889fab3f546c24d5b9ab636127ebcfd51fad36466ad8fd69a47348c6c852cfa59e3f8295ed2cf15dd4b4e9678aec9a7f34fc9694fcd9f9a4b4a6ccca191b314b464d892d09b0f361c3c84e85a3de3a1299ad3350f214ba69748786a5934b243c5509397f6424a764cbfd17f23b228bad2a322e943ce8798798a6a74d4c3c850038156400a954d1ed25514a0e9418794a22f445c3c650518ab61b3428d90509acb39dc6b2534fa69e4af2922d245257942165809084a6d3)))) (q (q (q (ReplayFast.packedGroup 6 0x4f947d98f0f0f1e4a6c3c4804f0632091c79186290eaa17bc6ec80911e5e3cac32e86611e06159c2b4864b1a1a341c303915c987304dc61c8f60a2ab04e48aa5161826e078294dd39927ca3ecc93b93db065a3c3c3c78e3313c2272c24b88f51b163f2c7e689d713da280c6c08fd10f0e102450593371faa12b458e84a509522db48f68ba50f3218a474a87551fee2d7c79592a31bee3a8c71686710c9e2b7c94d8b8527423c0c03c936f12fa3534943930923ea2a449f0529b96f22dec1a1929b22c14f968f692770f324f6c9cc8cc9077a4f943c4804f0632491c1238e950eaa4d841d193daa6c3454420493611ebe1e2402783191c2a31bc62b8da5026e0e0c1c48f7d07c6100c8974c6f8632013c1de829f18de31846d283890802100c89753618f0e16a424e849f26c237dc6898ed71df9491e9f291ed24ee1e649cc878f1e1e1b5c36a9125248e0e8c9ed5247877a49dc3cc93990f1e100c9238cc91ebe45443c4878727b61d5c2af83190c5247746ba92a5026e4efc62b90c11c1a47bc1848e9726a234229dfd2770f321e3c3ab93990abe4f6c6ba87890f0e0ef4923804f19920a7c63090c126a24efa9f2d2770f324f6c9cc8cc9092e12a4252878727ca4a8c2af85671bee1e3c88c8db3278a344c3cc83a306124e846a48d051c5a0a84200840300f21d543398c1d1dea3cac91e8ea327c637a29f2c4a5095249dc9cc8ff6a7c702347cd528d86fa36749468e729fef1e646d98ff6a7c32bd477793029bd33674937926ca47748ec7be50c1821e04446d281371efa3d741c490c09873310c61c81a898f70b7416a4c7d871231f463d83871b4a37a468452319b6648c29a8c789246647bc706c789009e38349a88d5ca7bf17bc6df4dcb9a56372a9dccd7727714f769d183a31a920a9c1508c20a7b71e5420293d9a7323a52901c5b70abe480a9ebd2a3038a390a9b7c78704624dba8b5c62f22d54f567088fe2a7a71ac494b8694a7a30dcc5b653cf873a0a946a4526f85420a9c93753cd811a41aa9e5d2111a8d4f26857924b1a154d962d493650f0d49be9db926e9e0f091c78353c7a2564cc44c9899aa29f47bc8a74ea78bde136426b8dbea15342bc9258e4b0d5e42a28ccc6550ca637be18191d31bdd429624b88f4a1ff43fc74782949c4f1e642ab918b8e8a4e72610ce63184234229c9c353069e39527fbc7551d5136a63268668a78b071c69d4f199e2e204c78c4de980fe3e6a614cd051d3234ea845c7991e1e1b5c36a8fcf2426440a7d4c5a91f51480e2d49202a3af1e1c8928e42999310143cc8d61077a18a46648d310a5e475c3c4804f0eaa422c7d993991d2a442c75487950f1e37dc19682471ab217b48ae8d2b0c161bc2845ccc9080a0ef48a893991d2a1fcc3ca51dd8f32157c8ee51d79992264c2978819080a1e643148eef15ea2e948eb8557103e16342c5855f1bee272c505878f13c238cc6c08fd11de6422c7d98c2904ca09a4196834506820d1c1a48adf16da2de45af87551c5a3cac323864d1bd2157c3c78557278937a647992e91bd2362c6d48a910a663f2c8578d9112fa3f344cd93311f8a275c88f92871c6a4cdc9848d9522522a649498fdd1d823b5470892d326563f8c5808ae9162a2bf47f68b111fed30a6202879923ae207c74a8794a3534a5c8d4508b880a1e648eb8cc9103e34c48c18e950f29475e9cc8405199214b429787990c521d549ce8ea90daa36cc90990750c9a1af48eb4cc9880a1e643148cc92732422c6148fb30eaa3aa49c9840527321e643148c291f66462c3aa8f2b081236b29c9c789048e013c3aa83331f66097c6b083191e1a3c8c6ec80911e0634346fb915d0c0e370a6d6c787092e1e643aa85a90c5236b49e04c29a116332461483bd080a33248c587872732422c74a8b5f04d22b7c4798d8b1f9616a477987990c522bd45d28d61092e4ba49c985570ad2157c4e589e11c6610245058d411326266c9da92872612389c8c587872732102420287990b524e4c24b8d410c521c8c6d64e279c4e19c46d48e1b215e1d547958db324ae11144be8fa11a42133c26690a516d930a63c48247009e097c18c8ed7230538668929048a14b1bbc9064d219dde23cc6c58fcb1f9a275c4f68a031afe3f4499b8fd523ea3f747088fe31f8a38d46ca929315363b049698b01162a3fb47fb8b1115fa2ba49958a911da936b635e85ef1e1238ac26686470c9a36b27fbcd6d23122dc47fb8b7d1a422e146b5509f96f22dec70d8709213e42928c6d3a51a0a01346e7539388124642845d399080a3a543ca4fa9a24a3e129e1c1b91a11307e6bb823d2781462e66484050f3218a43aa93991d2a477c3ca826523163ecc1a28347278a3aa28c5c40519924e6474a879504be1fcc13287990c521d548ef83bd202a34ec8c5840519924e6474a879504be1e649d08e991a7641cc6828c1f0d6a0be49e18fa8983f1014664939927423a543ca825f1d3234ec682840914160ef458e8c1f16da422c5c2925712fa1af42028799199218a43aa939923be102488189e11d2a1e54132825f27423a6403c830916be3bcc5d290a5240e4e4c102820723194e4e8958a0b04d22b7c71989cb1dea47bc6a0899313364cc4943930927262de41a6834b1ca94e4e7778af522563f344eb89ed140636047e893371faa47d47ee8e111fc6) (ReplayFast.packedGroup 6 0x17bc31b908ca51f0e8c94751ab974a47dc74a91ab255933966728ce90c2149be6ce926f186f020c98e50e59d460f6c7994e538e22394a7c4cfa11b4e3e2464f90e51f2944266bb8243048e1e4488491a4988330cc0f08c41186e444a9c6d38d1d8a4a4a808c6c90f29400e8018d049f873f0c80892291eff3bbc5704ed18f2a34241328dd09ed71e1c018810d1ed5405688690b6a7bb1ac46fd517da2fa385a8aecb13238d4f861318296a2b7155c8ad4c5185c63a3a619cc331876444a850ce430f0d4c9e1028207264e0ab415a8d089cbf0dd48ac5247809a38f29bcd3791a113eae3c690291a1205147b24de19b66341c6f08faaa51b41146844e4f8f0e06ac8148da50102446a81ac16f206937060d58dc09a430ef487b4dc18286351a60ec795074a49869308794a15330ac749509f877a495a8a0c7410c6e45029edc78d02de0ef49ed5207845607a26d6c3bd1b594b2e1dc90f6a57308c47318c210266395273ac795027239d2783c78d077a013c78353b59f961e344c9899b27693a9e4e9911f13de4272981c1b90f193e2e8f792a3043a3e126d6d3e524ae1e2a7a7c78b074a04e4814816f1e9d40d61d29034a69f09a416a4ed99b163f2c4cd933113aa3b649a78fbaa3330ce419b90729b430f7c84a53cf8816101475453cd8f1e3a6473193cca68f3ee49a34ea593c23a928a3c6bd08e219a29a0c78901224d027a7cf4f0f153cd67d9832f1e69310e03c9154981b0c6c18b92109e4b49646824c578f12242c86e8fbca78712948344c299e0630a2872c30d21c942de4d289a70f1a42dc9e153d99bb2135c79151378f32157c89b4c1b986630ec7b24f118f1647bc09c8f10a7bf0c0c8994cc98abe3cba845c7990eaa494a86fc78b0462437a9edc1af008e38f2961c5ef25853ede15e922ea42f1e1c0428231242d4afe47a87870f12242c86e8fe0a627272c3c789e11c664c4a7ddcd8b1f96266c9988fc51c6a4cec4e58fb91f764afc7db523d9fde4d129f2d2770f324f949cc86291c4d4b7682f939e9ebb04dc1be8f5ca7cb4f9496e923d0f12013c9cc92770f32452c1de8d311ab234ac18c93db0eaa460c7d98331065a0ccc78685ef1e461bc46ec860d1e1148f696e878906324e6493b879927ca452c02793db0c5248f43c385a90eaa17bc845878f19923ecc19883331d523cac7868f231bb202449ef86611e06181c3258d0d183533269cc92770f0e16a466493db0f121e648a593d921161e3c1de83a30632013c7af8c5724ee4f649ed83a30f120c6402787992732332415082a71e49315e14a829f18ae3c9460682ed1ab93c963c385a90f12452c2048f5f278a3e147928d090286310c8894f258f0e16a43c48cbd1e4a3c347d08d13228d422e7e791b6a47b4b743c48319273249dc3cc93e52296013c9ed8cc9015e357465e875507463524978923d1b3a032409b908b0f1e081477a81e1254635d2845c7990c523c3c8ee8fb325494b7693b879925ba15a49cc908b1f663c3c3c78e3313964f3c4798d8b1f963f344eb89e113da280c6c08fd315223f5c66493db27ca1e1c2d492e90ff636841968b6d174a2bd477786291d2a1d545af8f2b23322b7c6d6858d20be2e144c98a0b1c5a266c99b864d0c8e4ed48948f8b250e474c98482ef260536b69e7908b1f6649dc3cc862927321d5479584091b594b769cc927721163ecc3cc87551d51368675d8e1b1b423552845d2772732422c3c78e3313c24f3c4798d8b1f964f943c385a925d244144e58ba50f324f6c66483bd15ea18a474a875516be4b7495185691de60e8c8a884091ebe40ec60f8d4114163a9c4c9890913364ae49da933b26124b2c5b6925712fa481c2dd87550c522bd439d87352332427c8548c1ca40f3cac6d984451f4213a426784cd1c36481c6e08d211c9e2b7c3288f8a983b2b7c69052cb87461e3c201814f06ee0db49658f40a5bb1e643aa86291d524b7436a8fcf1c854f3e93b879927b64e6466493cf1f660cc43fd8f0f0f1e352418493a1054e0a847818e99183a01e431487551dea3cac91e8ea3274634240468f9b0ce617bc71553cfa4ee1e643aa92772732422c3c78e33139636044f08fd10812282c5488d911992438c4be912b1f9a275c4f68a03266e44a418493db074635249788fb5054635541de9151279e4e849468b6d278a10049f28ba50f32491c3148e95250e2d7c9848e5f2546159c2b48b850806428418483e7010a457c6cf82d505c23142850cadf21424f8458e86b50bde4a5c715869525f2191436a915c9cbf3bbc57a92772732422c3c78e33139636044f08fd10812282c5488d911de63324871897d22563f344eb89ed14064cdc8948fdd077a1e64923928726122a6476092cf1fc63a545af862927b60e8c6a4915106124f945d290692322397c6ba939d0b763a9c2d485ab13264f747498b850e6a242447a90a9202a46f47688fc11dce4d5457592bd16062bf458a8b111fda35b48c492ad16c2471c58e82f905323dfa850d2fd1c4608b485052478c524f1c78585ef1c554c0e58e9302a16b376c8a7528da4ee4e64845878f08124f6c2008cc9077a100c1d18309274245446a482a31d2a3d7c1bc928d210242d403f811f25463a648c890cd05ee3a1294dd3a3184142d61bb837b06fa420491c903d045a428485a53e5a4ee1e649ed939923da)) (q (ReplayFast.packedGroup 6 0x114469251eb8f221e5c2f786b10c6e34343ca91eb24ee442c69d878e9d9b1e5c76684090f213b3665390170c0617bc35887550c6e34343cb852f1d9a180c3cb852f0f160eb43c6816f0c6e329c2f786b120e2410c2028efd1f66504482287551e5e161c6dc8e1319f23a8c2c1910b0f1e493417c8ca1202e343475b91e921fa44c4731931d193e3b3c6d390291a12397409981431eb23d941b38ebf0f113b363c5878d0f2a0eb40b7907124ee3bf47d983331c263a8c8888ecd1ffd3afe37d871321ad4c8e057878f04c609749918ebf1fd6341409f8da49d231e4480b91b71a5e3a448b584bd1dc249c43c95381a5221e4480b8445097a1e2c7c283ad02de4a8c776828f1f3a10142008403264e40a47098ecf270133b682186031a72110c3ca86c90f2217bc35887550c6e32246428ec5229219746768d630d521aac6fe8ff91ace349c81d87a50e1e1c4c30d8ce323ca342a810c795080a3a529fbd0430c0634e494887910f2e405c2f786b10eaa18dc68683a32432414c9ef93f70f261c4c38a869d0d361e343c3902127ca185c7628f831d9e3fec3c891b71a5e02bc9d54ffb8f1e30a4059914921f6350c085903b0f1134ee3ca90170eaa18dc7978e1325463a8c69d8fff0c8e199a7ffc7950f2609a46cf8f95185601f4781915e9a4b18dc3cb87550d92349435885ef20861e5c7388ffe9a4b10147954fff8e7e33e436487890f1a1e3c1238791208617bc35887550c6e32146438ec5229219748258ced1ace120c2438fff1a4a3fec2e18d631be616a43c5816f277a1bec7108717242937ce364878f0f121e346f993d919ae3e8c38a86fd199a3e029eccea102de4ef437d8e210e2e4ee2738c7910eaa18dc2af8ef91ce235dc3c49017074649dc7978c6f23ba3ecc75182fb05ea32f49ec915f1d9619a2738c795080a31ba765c6470f254c7e98f8ecaa7ef183c30d8d3905524fda926d2a3249950463aa91e110363cba821c4b50f2210243cb509ba38e4dc69b88b12a49b0f4c79750fd8f0e1e4c3b58637096a43f480b86030bde1ac43aa8d0d1912321482f8ca70f1a1e2c3cb816f20e20bec92687870f263ecc84d8fb30f0e1e4c8ad80851cc208c401790431f66456c11892a30abe1e3c8f48f2b07a25042821d0431e5e3edc73883d3187a4fb284dc795065e426c797524d9dfa0e943ca86c922b639841188183249a4a8c2028f2ea49b02140f1924d07b63caa84dd2a30aae426a8f4c2310f263a8c8ab8d9f281d35a66b491e91ffa1d326e2c7910fce3712883c4730ce21d64314910723a950ae3c5905f1e714d46109935098c7316c6318f609db347bc10f8df29a4f1c546934fbb8c663aba693c6c31a4d43be3c683b921dd4f369488da699833e746008e3ca13708c484d53e987ce4fa2928c79524a21fcc7ae52239932325c86e92230f11425e71990970f1d35d61eb8d750f31330e6618cc11e314f766ec93dc9d2f4eec60d8f609a7f34fc4d28fcd225625fc4be87e9134d358e3c9878706221a927dac78b1f6a358a946c5a725194fb69f68786989b313474b4bf197e24f329a3d3471f7546368c6878ca197432c3c34d7b9af63b62918cc8724613c969d28f24a0b7169c82d4dad9b5a1e5a7d4cfa90f214e9e64693a69cf31ac473c52cba5961e5a9ded3bd0f19427e84f87969b8337043c64f118b523c4292bd2570f2d50a62048796a73f4e7c3c84f5d9eba1e5296bd2d70f1d34ee1998d3a9a5f34bc3c453c1a7821e42793c7991e6620ac7934e139c261e6281ad0350f1534866908796a7b335dc9ec53c586664f1278ccf190f1146de8db8790a32346443c84fa583923e92907c62b241d420e8418b08a84f0c0c81851e1a3c21e6271ccc89191e1e643aa8e38a84b10143cb542397f22fd485b50c797fe2fec85b50578f1e3a647f550218f0e1e2c81090571a09455e75187412576455a7adcf5b218e3d32a10c79502720ec46a2541f87463552a0ecd6d16222c4c7778ae1201547968f28f3ea8373a8c7ca53f1a7e21e4aa0cc6c923c1314616d8c50999333243cc4ce199c2342a85dc75d217548a668c8f14a1af1ce486b5411a8221e4a991d3231d3248a2a0bc4691c85498e6a38c0924c54e769ce8798a82b1d5433354138f2609a471f541187b6072ca07c793010a3e547bb8c3d18b63082a06c79507ce1e541308e74a8172c248e4540980fa07240f152159a564852a03ce9b1f113a766638e9c9cf31afc35e8e7905f9501696c8f8ca80708f46bb82471db61e22981c20503563d62841cb0b237e420a71ac8f50f0e24243c48e35220226944d390af26064d12a00cd2d216d4ffe2048790a7fb178c308861d05293c5e3c48e9b1a1611c478b53fb82de1e2a946c5a920b64a329fcc5570e823cca863d121218d4fde948828ea2631e4c131913127eb317c7b953f38f2609a481353f184ba3e529f7c7890632013c65e53ed8f260c1403d93eb22363ddc6179114a027042c80953eb8f260c1403d8f94a7d3020c0f253e784b6486a89ec79307c20b8489e4de984ba43329f1c3ad231d4d4611d81151a393a5e1308c529813351c6048d589c1b1f8c7ab50c1a3da128417e527b860a49ea637cc6f0f313c6e78d811309cd4efe61593331ee93fae7f5878e9daf1e643b5863718df4774417910aa6c3406c3cc5229a26e1e3a762c6b10eaa) (ReplayFast.packedGroup 6 0x49863ca83b10f2609a49308303284e367c85451df8f3218a48ef4ebf9c1a356272ed09f0f293b3e086802f01c943f63cb90fd1b193e663ac8f98a1fb16a4956c4090f2148fe085923e9d8300d41d683091dd939a67539336a21f1d7c1e68f2ea28f19c48a3518582de461277fceff0f193e2e7d9875f079e384a7c7c5a30b5e1e927eec5ed232d48a691490829d431e2c2228ea0a2f717bc8bd5339835604cc99c4fd99fb23f749578ab09f8b362c7e24cef809e0c648bf51ab8f2e0eb47a551438f1a053c8a14d6d93364cc292ecb791cb20d043ca536d810a079c9b6925ca0131b24845531387ce4e8a66acccd19aa388278dc7871e363e327f4c40b08123be2943d1c11a11447e76a911ea48b17842e89196a26b27b4501511da6924c3288fd11f2239480e82f92029a6b492c69a54178abe3cca71acea325763e5277fc14303563bfa736c789192a113c7368610a05f0b5c1318f78a82350443cc4cb1996218629a1c6c926853ce66ed812d1e7133f66cf93f09e93145c7a44ee596120b6c5854eaf8e2e1bea992c2a12649418e3cc856721153c4638b8d58a0f341e43c4502b84c64bfa6e4c2051b91349694693cca56f1e2c09c92b69e133a8c1eb939ca22f39dc88b4e3783761e8a81fcc0f05253ad631e90749d6f3a8c1ea8f26a04b0c4401a9024a1970b847bc53cda79a432a771c78f0abe3b8a991cdb3282132d6123814f222539b67368edd196a342a7c8cd6104d21e5482586c91f21447e957932aa5bb4b743c84ca185de32843c9862f223e1e541d1878d03961e44256876b25464c8c88f8795038e072475b8d051e0632843c98eb5223e1e541d181c703923adc682825f052a1e44256876b0f1a32843c993e50d724a8c83485b50b7618bc0e586890d3640fc39a8e371b6e1354784503f8ed64a8c9ce4eb585f23ad42f88791095a18bc3b586b90d2a180c95181cb273a40fc3268d24a07f3fdc3aa903ea6471e2c888816f0f0e1a749918e991a1a00b48158f1120c63abc7fb53238f2a1e2c951825f264639d281fc4770cd1349689c8ff69d6f1e343c88ca10f264f9435c876b095a4a8c83485b50b7618bc88f87950746072c75b828f1a4a1a6c34e86970f0e40fc7728cfd0e6a379c7944ee59cee1a6c3448e371b6d349688f87950746071c0e48ca10f261e343c893e51d6e0a346b08eed051e2fbc7928adf1522282c71989931a7e35fc256876b220627847e88d911a4a3b9499b9129154a2ac47ec8e11276a05fc35c92a320d216d42dd862f16be072c5d2869505f618047b38b851cee40bc71a8791095a1e4c317876b0d721a5430094172272390a71ad0fb1c6a43ec7768231202e44d271ac97d1f8a38d492289931f8a38d447a8a0b1a7e35fc3c884ad0ed6440c4f08fd11b223b9499b91290f1a4f945528ab11fb2384435c90690b6a16ec317905f273a1d1439a89cb0e764a1c71b930915762a645638aad25a64cac5748b031fd24c4c7778477200e2c5478c90091fda13dc80691ff1c9635b455d89090d722a94505879123563bbc89c84771afa193478c8fc709ee4ca43d285e30c2233bc7c75245a48a3e2c9cf9309221e4c4c54c8e69200e3b54760935525a62ba45818fe915ea4ab28f4c32d1df94ab639d87351c6e2aec9958ae915fa2c5c7f687451f8a38d498990072012402c8ff8d6d23124ab45b08eef1af940be83487910f0e16a47578e429d6f18bc3c884ad0ed64a440158eb69943447c3ca83a30f2212b43b58269194218bc9ef8303252240bc3ca940d20623a62817c78b0d7240bc8ca8eb6a05f0c0c0e381c90f2a0e8c90483e704d234147818d9f225a3d7c81781d7026e17c49a790c928293ade3c3869d1e2616a472691a89943447c6508fb3225a075c3ca830305f2504a650c1cb0f224a8c845511f8d92072c3c892a321154c961318292a6770b649085287a76a4a1c99d932513c13b964c98d3f276a2764772911f13aa4c9688193249a4b36246c5890925f623ca678c60f19e2185a64ec79504be39d2a0dc78d02fe01249de4d2f8f121af469753239d460f9c1eb87930c5e4e7269cc5e70cea199a77fc78d1a8e1f046f54c23984630b47a14d35a15e34d485b5135a26a3bfc8295369a6d244ba6dccd070bd2465a810cf151a2a420a67cc78b02de45a29c0c79920361d047934e91876a0eec3d152f9862e0bfc17e5017835604d40ca4d3b875a00d4776515b9d460f2c7994e7184ce4fde6968f789e8f376423d8f46a3d71d5432e50438c6e1ac4301904323d61e5c2058694a3d71a2c8f54ecda18e3af28f5d1eb20863b343cb85ef0d6218dc36484090f2a4fdc73b84510f1a1e2473882fb05ea1e3c12393dd1e4547ae3cb84090f1a410c3018ecd0f2e321c64286b10eaa18dc644879123d6456c69d901708a24be49488e910f1e4e0467c90210f2d33e617d8cf8a02f34ec31b87550f221e348f5915b2086180c7668797202e1ac468687891b7239dc02187bf1a724a44748878f27ba4e043c380af21f640843c984052646021470982f9283536e63c691eb1b723b3464e844d1a4936e63c486370d6217bc82186031d9a1e5c738878f27ba091c3aa879123d6456c69c93810f0e0bd48bf4ced984641aa67cc6370eaa1e448f58ecd0f2e1e4c20290f11c261e2c67c873319d934ee3c691eb1d9a4fdc73b8c9d089a))) (q (q (ReplayFast.packedGroup 6 0x1d548ef8793060609a494792612732477c3c9879506064a3c134879908120e8c6bb93531d6e322c233849d20f618f4a2c878f273a3a7c7d98fa7215248ec63082f705e241d46054eb78f2a1e4c134879927320e8c9918db30c7e37b475b91e721520e549dc52618f16317c7c28ca7199649847d98395245e36ec61a93be9997410475b8ccb1bd9317e9cc87990eaa477c3c98795251e09a41d1849f093a4c8c6d9863f1d6e3dd461590a918be40a41ca8dbaa5a74ed4969548b8f2e3a3496554899b663c3a60ec07d274940c63ca8269206230729bacaa526e94fe63cc86c927f1521e05a90d09c2f1e24047810b1c2d39963c78bf51cc93cc635d8f309d9b36549498a9125e63b347e0534f87ce4d3a9d4c78f048e4ea2a42c0d501ae3bd2a37c7951ce651ba605ccbd181540163c789e11c6640128cece332339520e4f491c79c66499a8ffd1ff238d422e7d9908a99db2ff45fd8bf523de16942d48c210f0d30b66168ceca90346f485b543ba876272c753534795324d1aa3fc23102720e948cdc16f23355186a308792a6e31af485e517d8f2a1e4c1ea830322f942ee35e90ba9dab2a6c76a51ffa3fe4dc261fc7890d6a12b490ec5b7243931166228c3ea43734146cf921aa5db1e3c9768feaa8fb06043c6547b8f1605bc1d69044a8f31e646f68c6ea2171e6431d910aa8ef4e4495792cea8eb125c824878ca0a70c248295473a6ee4c62936c20524d930de1038c3698874e3c62154719a6a4c62969d37325a64abe9578aaca2ef1e2418c9176a3d73fac6ec91ea983b34147818c1ca86f0a84a1b4c8d991632342b48fa89cff4c9c73f4e618f0e0c14730546f8f2a0cb47af546d8f2a0e9409c8f5f1ec23ecc75191e09cbb3ecc3648e5ca8d710243cb4d8b9b164b444c98fc49d7f3afc3c6546993264ddaa12c6c9284a1e62829c03120a5519e31f91e0a8cb3ce47d65463a6b2499c9848e33289551861829026a8bb1e24484945ca8bf37b48f0545da20a3ef2a2dd33121d23622a2ccded2821515e98c90e91b29375e0b58dd6a8ab0f9c9104d8588e23612a29d0690f1547ee84691faa8a319ec685544f8d7a4832a26c63922f5512e4ef9318a8931e3c4f08e33288f27a46cc509d8aae10149cc93809b133624968899326ed3e0e6c7931b1f0625f2734cd811cd13b4ea208ed2a5a72b2496952bd95924af2967cac9259d3f6656392bca3eb47d47ec53b5a3ea2aca894d1291fb14d1e8948ab2a61328049844c4d93da281269fcd3f13ad3f367e689d69b273f344ec4d7f9f9a35fa880d1011b2536568808d949b1f44044ea4d8b9b16363a7e5cd8b1f9536266c48d8ea48b49146834c4b98963132850c0bf214133467d98cd0a6474c8c3cc4e6d992639b2738ce710f2536e694b8db897e32fd45f84d7b9af64d1a9a9d3530f21485690a8796a30b46143c64e019c021e328f4d1e90f2d5066a0c879899df33bc3c45009a0121e626e4cdc90f1d32d665a878ca7f34fe43cc4e358e7e38d2809d0130f0d48c62b19230a6cb16949b24e7d817639f2717ce2f0f11323e6448c8ea4bf497c3cc4edd9cee35dc07c8edc9c1318cc7044fab9f561e3280ec4750aba40727a4c6cd1e914b1605e92c4a49b3ecc9264ed9a3da3b629a9c49f22dd50c650589931a7e1e3c4ef943126a6356c9da909ca8670aec92d507b8c7a41eaa1ad3c5287d39a67e98e691ab5427684e9336a88b51144c98d3ea88b35fca229435286551164eb8fd31b22282c2048796a8873bdc09c8194a88336247e5543f8f26367c9f9543588121e5aa19c9cb14163644a199435276a4e649a9543d8f1e27847199134a8771e3c4ef8ef1226950e62a68c8b0a5a143c918543784ca3522a1ac9e10f1e35fc7198fd0a86735fc4ec8fd2a13b27644f6909ca863277c3c78d7f1fa23f4c77889cb13ad50be2f79414a71f3a8c1eb8e12a7f74f949fd4c0b98163422850c791015e47b48504fb99f724e3a73ec2bf1cf950b620493992349375638b83b91abd4d063c48319268132fe3388cbf270933461968cd11ba947563fd8ecb1e053ff6202879699a333449634ea59a2e4bf28bec7950f2609a415e90a89af31e5431f86291af242a26aecd5d0d7e45f29c7d38f1d493b2e13491949f03097c62953418f12013c9a04fa39fde4082774d1bd26923ba47615395a7760e3c1be871727293d6e62e8f5aa3ff40348ff4cd787721bc27bed06d0f15317662e8f7ca7b310149cc8e26a74f35dc11e90689c1b0b947bc50918f1a07048484ff98f1a0f040a78ff9048e013c70650918f1a091c8484c8f991e37b49d34f538f16098c1d68f52a42b0e940b78efc9be738cc949537195c240349b84cb19962183a9d5c7991ff71e4424b91029b9f34c46e74f83a1561e3289dd13b265547a61dc91e89e4706640cb8f229817302c60a8e14a3cb1e34908816f1ec9401e31f8798a6ab4cac9aa92af200d338e9498d67a846492c98653f38f260c449f9525ba4b64fc27fcc78d009e0f048a14dfd804e34126a3c7990c7a31ba6a6c79127ca1e32704c5651c114d2e9a58d4ca4d71d749354e3f8f2601f471f4c05981e3014889538385ba0b5c9084deb8f1a37ac9c18d469c03013c7004fab82de2ffc5fd8bf707723eaa6b1c2311d0d49c66d987989dc30214740516b9242247c8de91a324c93ffe2bd820b0f1d) (ReplayFast.packedGroup 6 0x46fc98b900a9c7f1e4c15f8e3e9f473ffc7d1511d93964a4c88e8fb8a9731e643ac86291e51312e68c8c4aa99b2bd486390af1d7a4084a664fd1954a2bd47e850859afa3f1ca119082a99b4dcca664fd19532317c5568fe71fa23ebc5748ff126563ec4a488c911a4648a484254af8eb252baa66cfe329994aae7d892aaa19326944d391c5216e06f47b14cdd99ba362a8afc4d71211520698c948128ad31465848c51161543e686d90f8a39b47347ec541fa39a51da7b1c2d705ba1e8a713d083037e38da812d32b1922386a9c4d389204a189c93b87990ed6389aa66cfaf299950962b6856f0cb945de3c480af22ed40968129389284a18dc3c9876b0f2a155c820826906221ac43cb908b07463d8c91d941f22be02047bc90c9285d53167f2936b1fda5312a61cfb129854aae9558d22a17717bc85d4cdda1d235b271bce371a2a3372769cd8921d23b4a812c799284a45f43cb53898f2e4e24812862927b140963cb84050f314e26a1287950f264e24812878aa7134e243cb94b90aae1694a0886d50dae52c48535411a7121e5ca5c8409282218f431d939925b95046a12879722fa4e64a0854b18f2e14bc9cc84092321429e35e90a71c094e2693b93890f260c1493b87990aae52c43c48247015e1e5ca128795074650c416082bf05e24e648ea939b294950c6a1293f30f2952c63cb94250f2a1e3c2049399080a52c43c99431273e40943c554318f2e10143c79399296250943c98789286249ec15f82bb274a1e542a6875d245e3ecc8c1539f8f32440c9cf94c7094a1b5499a54318f2e10143c7939929621e4ca128795286240943c54ef195d23f42a18c79708124e643c79431132616942f7840529621e4c3c48af51216510486e830515c21e645058ef10a9a277c5c28b1d284a2d7c3ca83a304d250e43cb878925f650943ca84050f1e4e64a588793074602bc3cc854d0d7e3bac8d38333273a04c469b5439a87214bc8b79353152241b494792091e5a4ecc6528cab11ea25f42dc8cf10c2e183c6c78d890c4a0abc30f861d13d2467c6c98ebb1a6a352c6268d991fb62a6462f8fbf1e4e384488f86eb15d22db47e854398f3250e466384791c09533684494c4a10b421477d54cb9fea46246ff8b6ca97f2d84a5f54c9952244a2635c2e318d533765848b0b21060b8c16d8cdca17b17a485e54c78b4a391425292dc9fa33f9c57e8faf1fa253167f891d91f624a64a61cd231fe72df4955cd6b1df53f1e7e38b13255535f65888d7ca5a3266c96851f7a3ee3fcaa60d1f716e546268c48ff2a97f46245b94fd396062c5a7f3cb011fcd3f465808b169b0336047e84d7f9afe3f4aa5ecd811fa53ec65d28fb09df72e9477d546d8ed61e62a32c1c728c94cd62c593349fbb3f746835283a50651b2a44d4890f31517ea2f8798a8b351643cc5467a8ce1e629d9c54d27655286a508796a1170cbc8454c8d991a1e425f8cbed17e1464e24f9192a9770aec81c54b9880a1e6298fd31f0f1d375e6eb8790a203363c8805231991648c26c7cd8b1b1d4fae15f93ea9a3b06b41178239023e3472961c6bd258552de0218d5ca96b0c5c7485331a18e4082a12d4250f2d3b4e7699330a96738447f25425881610143cc85570e82509479354b18f321d648ef53e185424f82729ce531e9552be23c865ca95b02347f554ab992248a2766d0af1d9952a69cc840527f140ae181902aa94f09a48ca54a5a082457a8c9c52f2325528e6488eba98af23d462b5471a8e24a4aa50c3a323d14abea0693be9a9f42bc9258d4e9fb33f6495792bca93f2484281891ea93b00d41d8825f25e1526e54d8aad22754ece2cf93b2a93332449795497a92652549944fff93ee3ffc4fa549597fe2ff49344c919922324c69e54939932326c69e549197ea2fdc9344c5f95224b4a9c0c79707720cb490a4d4f9a9e42da8d0ceed2051487690e8788a68b431c9a24df391ea3f1498c8df2a89b1d7423c944ca8e71e2c4be90af28e5447e949911ea4ab1e643aa92549a3b083468e4d5fa6aa2ba2a2dc99b28b542765bc925d25fa0cfc61553358b1e38e482f5261a4c21e4c99a93898f3218a49cc8e26a66b10143cb531b93c24c6c3c7548f854e414a930c5a724c2523c2aa849d0f2e329e9cc84091f0d523ea478ca70f321d5c3cb854d0606498499a8497093e1e246d99389273250b48ad909d245e51f46af87950e2e09a494783a3283e3a5c61591a11ee94cd63cb948f24c24e642049334994f10143cb548f860649842d38e770f1e1e5ca4787990aae4e64204942d1f0e329ca3e84971b661e241238e392702417c62f878aa91f10143cb503f982e40fa8a0c5570ed6450283bc24720ed49863cb92610aae10143cc548d8f123c349a08d04a77f39f46144cc78f3236cca1c94589abf1e649918d5f198e37b26ddcf250f11479e570937298174cac95e52ffa412468497f4e9f96120b8c5854eb7a15e3b0a969ca9925a5520e8688d08a2fb1e5419783a322f949869cc9261290610143cb54838f321d043648f269c6f2c24585922905c60b6c71b531ba636520a76fd31b26b14d6e846935aa88f274ca2352618f2e1e541d1939924c20e5c0bc817f1dbe127c24e92771d6e0c0c1348d9f1fee0f9c8544eb78f2e49dc76f849d093e3fdc3c95261a7321e5c3ca8d770b4e39dc93b84090f32)) (q (ReplayFast.packedGroup 6 0x3a9c7eb94cf14164cdc8948ae11c220e8c904830304d21d547868b8527de2e1458e8a9111e63f2c4e593e91f9a25f46c58ea71fae533c505933722522b84708879507461e4c904830327323514199878906623c341978fb316da352c3c5890b0f1a2d7c2af922f1b1e264c84e8fc51d6e3f429f7c78f13c2091c8cf8a9925a63bc48b58aad154a0ef49f794091872342267bc755223e128431b86b12292418c94b8db923c233dc67386950d4235a26a2cd450f2d45ae4858789265644eca4a916b1b0652026a2ca9111e63f2c4e593e91f9a25f46c58ea71fae533c505933722521e2c6a5878d1a8a4f9455292750f0e1e549cc8d7913c2467ca0f86290b522e1493b840308022bd496286d50dae44947828b1d25ce4a8c6fb8d0d0f2a0e8c54894cf14161e346a593991a8a3bbc3c3878b1af21e3c9e288f31f96272c9f48fcd12fa362c7538fd7266e44a49f28aa524ea27848cf941f15322ab45c2927715ea3c1458e93bf0f1e1e5412f8e9926e94efe7af92c50dae1b5489284030f12091c314875516da16a45af93bf1bee11147d08cbf204a1e541f3920927be4b947da8e65007a31d46b990f2a04b2b7c9698fd1204a3bc29dfc7951aea4efc9ce52e79dde1e541d18a0b11e64e74973899315be526a782c7871af21e3c31482fb27ba0bd47828d0ea58b1e346a5878b299e2bd43ca9277170a35149f28aa5152225f45058787273235e44f0919f15322ab44798fcb13964fa47e68d8b1d4e3f5c99b912924ea507c3c4878f048e18a43aa83a31d5232ac88f938f2546159c9e98b1d277e34340bf92c524b23d2c38b8dd5258e34ac91d879504d246c456f937326563bc291dcf5f24760e3497653bf95ea1e2c3c693e5154a25f44f0919f15322ab44798fcb13964fa47e68d8b1d4e3f5c99b912924ea507c3ca878f278a3bbc1d18b6d0f122d7c9ba8f5f24764efc56f92d31fa23bc496f8b7aa77f0e8c3c385a925ce4efc6899124a6eb25f44f0919f0f1a1e243c7824716da23cc7e589cb1f9a362c75393370f2a09a412f8adf1a0a4dd4969809116f22dec7788dc925bf1c3496f4d0f8c520e8c3c385a909421a741778e4727a6343c7268c2904be474a6bcc6290eaa483c93b855f1d5237d436a86d70a5e3ea26a2c79507461e243c983e704d20c0c6a292e5215235e409880830576367c7bc8f0d009230bc1728c271c52534635f942e9e1f3ecc93b8f0e9b8f371c6a154cf88121e5a9bac8f31f96272c9f48d911f9a25f46c58ea7266e44a448587890f1a2d7c7088fe31f5e3fc47d88d231df635ac5be929923b24224969919f221a277c8b5948d26e93e4e3258f92a76f52449db91ca9a974ab43cb53018f2e10243c850bd8d7a18ec85e51338f2609a48994da18f2a0cb4896535f8f2a4d7c6d09300993b1e5409c8d0f0ad2483c6ba878f193a4132a4dcb5f1fc63ebc5528fcb13963f346c58ea7266e2db448587890f2a317c77890892936476494c8ff51f62348c77d8d6b16fa2de45bd8eb3071a1c2c9af8d4aa23f15a431e8f2ea903272c3c789e11c6652027dfc3031b3e0bf275bc8f31d6d32f665e82f1185532667828c289f333e643c74eb7a21a46f44e588f312fa362c4e9878b28c63adc64c8d4e9d8725f4479878728e63b0a75bc9cb11e625f46c589d30f161e1c8868eb728c55206a4092929fb7125c2db8f1c9eab05eca3e93c0a55f4abc3ca502d9bee3fda9a8c1ad04564d42a56c78f295a3422a37c795074651ba811c7912206408c2af85b7205a3d5284bc8f31f96264c66e50b99a6a40126a6c79728d63532886c9cb12fa362c4e9878b2202360c8864ef196be3f9c7d78b6d0f2a3bc4574908915fa42e2886d267221a272ca319267212e353aa55d4912955481e1019206989b42dc8024d4b9a6a3f829a4d491261d467e4e5890b1b12274c4f4878911e6467c93393091a363f249a48d94a33f36244e988f30f0e27a493393091ffe3b0a9a7cd9f269d30e661c879498c71e4c6318794a9332ba4a62534d86324d32955c7930f2a509c6524c6398c6099c7ba54c596be3f947d78b6d0f2a531495594991d75363e18c879727ca1e4c134934d27320c0c71f8fb705763ecc9d29182a27346a42b49138995718a48f04ca58f2a1e4c1348303284238fc78152e78ca64b9a9f4cfcd1afd50261d1826505420a528ddc795074644b477e94bb026246ea601c79306061e549ef826907ce0e8c8968efd215204c46018d9e9e9b47bc2d48f4ca4db1b5c83152ab96be1e549b5900d217347648e4929916c23fd485c92aa9ea3304c7a84f5d8f2a0f9c7ae82c924d93fce7528ff29de32db45af879516122c2c8df8eef0d06489c5708ef09917322c2b18df4a2670c0c71f50318f2a04e41f390312266061ca044ea59d4a4fa29abd00526ad531e47987870f122424a6354319fca47247d79430a5cf09a4181865525cd5176479945d0f0d4e364e588f31f8a4c649c68786a7672a9499b927518be4dcc9338fff1d794f4e250869d27a54d4ea4d8ae8a27311a489c51a98c5e46a269bc4090f2150c65b09430a23b2a94a4d932b22d63ee29f4cb79244e0d0c10393e8a71b4e3464a911ca8731b2489b54c7a20a3f029cfcb632981529680292f2a3ab4d24a4f9228a8635304a61d1f7298552c65488fc0a82339648c44ec39d8636528aed1c922ba) (ReplayFast.packedGroup 6 0x2d749cc8b6129823964a61530382864c0a601c7990eaa1b2439f86291c25529685b94a49fa71e341238e7d1e0e463284dc82f1e51433615d90cca76f52549db4df18f1e18ec6f88dec9eff47247bf900d2135365e6cb8fd2a60704cc9814f3b8e0a3cea988d1cb2621338e4e5897d13be36543c7878b19c63f826b8ce771ae14aae95592770f313b0e94994811a363b0a955c78d0f2a4aac60193810f15300e6018eef15ea23cc7e589cb27d22a448be8a0b1b223f343c68d79212e3a9c99b91290f0e1e54955879127323fec3c78e3313a627844f4926715324ed4a3b85a9092e3c4c7dd8b1d029e264c6ff8b5f0f2e2e149c09277294235341d183b9065a25f4a3e9475154a3f1460f92a3155a44ec7ec908923b250c457e8ae915be09a47648f5d24124f7c7eb8f5f295a46ec1b58c24a2fb10243cb545d91e62424a2e945698074aac601878c9faf1e5413483a3241251ba601c7950f2e0ee41968c02a5572a444798fcb13964fa47e692ab287a3f5c3c78e3313c245f45b68d790f1a2d7c3ca87870f2e2e1493b83a3289204e4980816f092e349c2048a0b212e4cdc4e9912913d2499c54c92e9276a51dc82292c92732100c57a86bd0c523bbc9368fe3285e2c74337866b1f5e32ac56f92d31de242248ec92991fea3ec46918efb1ad62df45bc8b7b26ba3acc75d838b1f1e3244275932b1f422ab494a8aa524ba36b2655d4210c9e32aa936d26d22714ba6955878f1c661e343cb94492602102450589e1139635e484b89d313d2499c54888f31f964fa47e6943d1fae4cdc8948787092e49dc5c2917d16da2d7c6a685a9154a4ba49cc8e471f7649d458e941f0bde1d5431491471c363f4456f8303281a40c2a24c7970f2a0e8c93b8b85152223cc7e589cb27d23f34955943d1fae1e3c71989e122fa35e43c3878b12fa35346c58aa513a651244f4912924ea4e64a6787911416125c2d492671326391c54c941f1f8a2ab489d91cd1f762c7457a86bd0c523bc4a178adf0ca219241348dee9f771e1c34e8fbb235132ae7d98caaa277272c995913b292a524c85c4fbb8f0e1e4424b85691f763e1a955cd791c1645f63cb87930f2a44cc5708b6d1af22a445af88f31f96272c9f48fcd0f0e0e8c8be920925561e2c4be8d8b13a63a9c7eb8d4b25561e2c3c3939908123fea6a5c78f13c2512471989e9225238446a58fb31e06343469b849727322bd467b8755163a50a45058f1324ce264c6f68a9925a63f1492693b51d4a2e147e88ef1299a46bc9ab4d4b8f2a0e8c3c9830304d20f9c85492e50c7e020c35e8f7905ca50ba6bcc7951af2352c19687969a971d543c687891a9635146bc9215194a18a43ca8fb31e1e4e649268a9111e63f2c4e593e91f9a25fc6c58ea71fae274ca24912913c227a43c7824715ea43543c38797170a49dc19883331e061024957911f1d5252340488a0b15be159c5528dc9233e38449e993b315322c74556916b1de13c3e3c68d451af23ecc3c48d4b194a157c3aa93cf0f2d329686a8ca50f2d48566bc8d451a961e343c392151e1e1d5431487950f123ecc9c79399249a17bc3c7824721aa1e5c93b816f06620ccc781911f1e5e3c3404885671b924f4c9038d15035e010c6ab8dbd0d7e33448fd52078f2a04e490383b1260e306498e81e31cc6061c132829118c24a0a983c795260e3424132928318ce100c2008381070e1e8a787c78d1a9635146bc921527323c3a90ac78921aa32943cb4d799a8a1e543c69381152223cc7e589cb27d23f346bc897f1b163a9c7eb89d30eaa3514a1087931dde18a43c687890f0e352c86a8adf0f2a4e64855890b0f2e2e1490a8d2124ee533c64e947b076a0eec5528a0b08024d7c99b8d832252518c7088a9925a62ab4a628aa515322ab44798fcb1f9a362c753933725a64fa47eb91291c223bbca44904313262c747dc911d29315316802916b15d2531458e926d27a535e66a2942115be23cc7e589cb27d22a443c3878d1a961e4c3ca9399299e282c6c88fcd1af250f499b91291c221e3c71989e116da1e2486a890b16be1e5c5c292151a4249dc68783b507762a942008af5163a4d7c76989d313d2499c54c92d31fa22ab47788b7925aa2dea6a2c7951a8a368419687969b431e5c4798fcb13963f344be8d8b1d4e533c505933715221e2c6a5878d1b424f9455292750f0e1e243ca8d4527320e8c1dc915122123bbc6ff93e91fae44a45af8b8524ee52840bf93d10f0e352c3c594cf1b424e646bc53d18f1e27840a78d0f233e2bd458e8a99283e3f8c5568faf22d6473484491d9231250c47d88afd1a462ba477d8adf1ad60f9c764920927be4b9473e8b7d1cc6023c8dd929927a23d0a6d0c7870f1a1e2c6a287970f260c0c3ca826907ce1e241d183b9065a36848a8939925ca42a409891090576367c7868049197935163cb93990f2a351419783a31f662db454888f31f96272c9f48fcd12fa362c7538fd7299e282c99b91290f16352c3c68b5f0f0e1d5488f93ef27ca18a47778d791d522a94926878f13c2159c93a919f27a62a64a0f8b1d155a45ac8e68fe51f5e2bd484491d925323fd45c28795065e3bc47d88adf1a4648247f953ef8f0e352c6a28fb30f2a0cbc9cc91331e0634343c683330f260f9c19893a519ee2c7457a878900922a444798fcb13964fa47e6897d1b16))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40548348c450f164c0c6e59323010a04cc72e90e5188a488499c8f98a02b47bc1148f86a26b3f347539135202a35b2a23cd89288d51863c9826128c1436e68390db25ed48f6088830f01c93ffe48487891396471c9338fbd1ffe48f28f9c8f51fc13fee66e945b1ff623d2868c17f21a143ee057923e9ea31e2c118802f1ea243ea8efc791234a46e48784f5d80fe042c7c65033806a40cc8324c839f8a4ddc47a93c112154aae8c592aaa713021411a83e503cd4c8e99193890f2131de63b8c831eb9462e8c587930f2e4e6420484050f221e643aa91dea3171e1c8c591f322821e5c1818e070f321d549ec92550f123e143ca83a3065a09a49cc8409080610043c8849d093e155c8ef8db31f6e3ccc8ad8c2b25f23e9c6e8836f06d242043c68043047606ec7ab52558f0e462c3cb849708121e429ecc79708124f647c2879504d21e5c1d18e070f321d541818787231647cc3c8849d093e155c6d992552732456c92f8f33245e469c6da8c2b0d7e1e3493094490e2e38fc0ef8c63225a3d841cb94831e0551267c2879504d20c0c6158797074651242f7861121524a3c1cb83951d2e3ab2a41d3bb29053e163cb8f851c0e1e643aa94a90f2d3e162048790a7b31e1c8c587970f12125c20487909c0f10143cb518ba3161e442048796a3171e5c8c587991c0e18a49ec4e07a3161e642ab87550f0e169c3cb8e0727321024a548f850f2a1e34a3e94a09c0f1e4c8c587990eaa1e5c703878f1a9a4e6420494a928421e1c8c5879920f6155c8b78cc6a8431e2ca10878d21aa1e543cb91331e0535366a6878c9c0f1e4c8c587990eaa1e5ca548e070f1650849cc87870b4e462c3cc87970812381c3c587930eaa52a43ca82690746155c7c2947d194e35dc1818fb3072a3edc8ad8dc118564bfc7ba4e078f261e5c8c587990eaa52a43ca82690746155c9cc87870b4e10247c28ca71aee0c0c8b78e471c0e51646658fb31b66119c9e692e52152470c17b82f123c5462e2028796a28345042048796a2831e5c9cc9141080a462a8a0c7910f2e45042028796a2831e6417782f9228151263cb840528921e442048796a8931e643aa8797289251ac9d783030f0e460c3c4849704d21e5c1d187990aae169c3aa878d077a4e648ef93f928ea39147038e190f1e38ec3c5922d245e4f6c6e08c2b1a1204e46315449a9521e528c1c79708124ebc3cc85570f0e1d543cb830306321e341de93991c32497c9178e39223e469c8608e43017602f43c58f03235938663cb87871f661b5c36a8e1923054ebe3cc87970f2618a49ec50658f1608c401a9064a7d33f9c9f493ae984b4c8c3c893890f1946ee1748e149ebf4c547798c0a9faf3bcc7f15041a6461e449c4878c9f773ec47dd8d23a732348a9a2cfaf268945063c985570ed6450431b879504d20e8c84590412151482698a8ccf9de64c3a7a9c0351ea5423e8478cce9ebb31943d15317a37a488c98b51aba3561e5a764c3af051950c672c8fe69fb34ddc8e34f5b8f2a0e9409c8f5b212944ee57e8e9f2391515e04082d902423e6a991c4090f2d462e3cc862f2316410c9915345a3b2428a9b5ceef26d553068218db2a63324244be937728e64c627dccfb929814c66484878926324d14a2b518b8f3218bc8c54d1f8556347a991c559264535363c392611a5d49ae720926aa3570edc8d54dfd9bfa3c92a38caa526f64af26bcd1c91af14e069c090a2a2fb4c3ca4a949322fa51c29c3c2691e064e1a851d33f1fea3ec48518d22a5134cdc9444fbb9fce3bea851cefb28973f9c9d7944b214551de9498d5e9caf2b7c9a98afd1cad359e9338d67238d48169028fe69af352fc7f34d91a3b24ece94c8fe6a513317c94493b29b4f1e1c2238da6a89739645af4da789d6369a8e3cedf238e512c984517da92a52447e44c9795ea4caa773d0891b2e3bbc773532ba656365c57e941ca10b431c8424e5795be395a670d08d19c14af655292bd152242c29aacaa5262a4d526afced51abd395e72b8c9722b94d4e55293529caf2b7c3c991c91cae4576552915ca7d337fc5b690a2a6ab2a449aa4dab95224d62681ca911abd3b9e570930ea543398c99392a0a59f2bd49674fb98cea392a6bdcd7b1f722a6c7734cfb99f6340c6d54c8b8f32321c6454cdd9f9633743c6545b8f1a5104a2d53af96fe4eba7f3cb7d275d4ed654d93b49f632e147d85391a7223f9a967d2cf1fcd38467088fe69fc74e447f152bda59e3f8a7f2d3911fc94d569aa92bca6b34d54575532ba6562baa982d1ef04523e1271dd399092e35dc71d538da71a4c12816d02d0f31447e88f8798a8af515c3c65467857a519a62ccc5925553f6e7ed8788a21f4e64887515ba732456a5f8cbfd17e13e0e76989931f7a3e0c9ac878ca2033f54a6450e9a66e39a4a645359a6b243a48804f119a563c42795c7990e661d3c7954ec391e625f47e289e113963b0a766caa51d99373668d8feb0eaa37646e64dab9b561a6434a54c38f3218ec3688e129d9b3b34a5854c19c9619dc9e452dd8f321d142a894b8a1a718048694f1384ba4332769ced30f1946ae74691aaa5134a249334e078f22125c7034ffb9ff6242aa2ec9930f1a1e1c3c4910528b9333666690cea7034e045b6509b8f32426c7975439a8721e62703c7991c0e3c4c96e916f0daa51629c0cb852702) (ReplayFast.packedGroup 6 0x4a969528798a5774aec3cc51a7a34e1e62912d2250f31370e6e18798a297452c3cc5175a2ea1e6288cd1190f31440e88187989db73b6c3cc4f3d9e7a1e6280cd0190f3140ee81d87989c5b38b43cc4e1d9c3a1e62723ce470f31391672287989c0b38143cc4ded9bda1e626f1cde30f31379e6f387989f0b1d3c3cc52558c761e626dfcdbf0f314f6636887989c0f1b543cc51418e6a1e6297bc6290f3135b631e8798a80f1cec3cc528d8ad21e62948c62f0f313d1636487989b771ce43cc4ca18da61e6280ac7650f3132ee3b487989f77207c3cc536b8dae1e6294ec5670f3141964c98fd8a69744ac7e6943d1d4e42ec9a554378f3215a4319939ca91f523c1d19437061241043c5823120da419403c81c92539418683090eca4034034900936b26fa428ca5f8b6d299637fc7dd54d18c9e5344775544386120e8c118816f006a405c9429442a11f10243cb4f318b723cc28ddcc03255545fe8f680c30f213e962028796985b01fc61680e49b8f371c9c2509395ea3bbc9854f538f1651ec7a950999b96282a612cda51a12009c7b453059326516a618c5ef1c5530f661e8c30a2e31e4c04287911c86417c8b89305186145c66b18c3d22e21e2a7add2ab0f1608c47ad4f6b8a5a14bc853518d8f1a3c1c123918ca46748cc7b552e19c4a1e2a61fcc3f25c232ba8f8cbfb17ee1e5412f946ea7ef530c3338ea327ed37de7a68d089b8b3c0c7c04ed19da237143c78df70abe10143cc4df788121e426e2cdc5095a49f2869d0d31bed37162028ed10f12371425084b525461a3c348868d23e238943c587990abe37dc6898c250f2a1e34123909927ca17a484983a325f630a47d2809105e637248bf8e770c2e406c18491631a11406e13282af1a9142663c687891a261e4c73e92fb185136ce3cc8db323c130963c48dc5094247c43c68c252132406c02191ba984b30943c48ed11b8a12d43cc8df70ace1a4c8698793010a423c9844c258f123b446e284b50f3237dc61292a30d1e1a343aa8e6329863a8c39f8d290f2632ec68485e923820b94333501ba2c61e2265dced10e4632ec25a901b1bee159c2c585850d1e1a347128d191b72336436e8cb319c1423e76887231d461e4c1828cbb20361a3c346908f1a5a17a4333508f9ef235846dc4c159bee1e62768ced1080a1d543cc4ed19da2101425a84b30d1e1a4c3cc8db31e5d3b462048790a2c704348b14fa39b3e51827e3d00b1f8e3e8c6be4f939f26199a7b5c7951ed649447684e259c4a10243c84e259c4a1e32871d0e31d820eb401a825d231e3a646828c15025a3a2aa29c20700fe44da91ad2a30abe48d2a2ac13928a942ce07284f11ed9434605a90d0a07b4a8c0e5939c9cdf06bc118839f1cde40f491c90b2a6f302bc7674e89846205bc74493789c4b38942028798a4ff08c40b78ec1075a0c2401a92331ed640a493f8d089c4b38943c7855f0eb2514c3c48c3f0d6a16dc8475453a8a60c2401a8ec11c4a1e3c118816f015e48fc81490ed0f2a101476b4e25a8a6102471281c70392072c3cc90150f2a3284a4e80351b75405671292a303964022712d399080a1e6431b8e250eaa1e5480a938f1aea15a4a604e25a8a61e648048637208637dc83790e2a127081c03f8789048e023c84986731c4a3d1294dc7990ed64c269848798a02b514c99182310f2a405409c83a523364a6aa29d2ab080a1e6436487550c6e4ab47098ea318061e4c8c5900925463b5c3c78c3706061dac7e790630f0e12843c6816f075a410c94b8df7248a344c8378d55051a00b417c913128a61e1c3c98303051a4a446aa91311a124a3468c9406a8a734243c48143048e4f7482b50159d824aaa62ec795074a04e462e90949da71e2448590dd1da530466088c1501c944de77a81e11d464a8c7944ffda44a316c71a4dcb88121e5a85ac7330f313d361848d0500563bb283ec62920f94aa631b8798a61318dca0c4ed187463b427ffd32313962424a2d907f1ffe4c2485593189eeb1e4c1318d2d1ee944563c9808305ca3dda847c78f0c6e11ec8474c319eee42b46189114a0473b7497a4df583ba4132798c75b1e6133263cc87591991505ea0b8798a2af1e648ab94189f9f1e6432185691e5d511e3c78e3313c2272ca208fcd287a511a61acea721d1505e3ac9416a56730ec9594c1b8f1a4c8c60d8796a6474c8c8c54c1b9836157c61a8405010a306c3b58fcf0f12157c3ac8df520463a8c31b8f28986b4aac2029008a0471dac81183bd009e157c5ff8bfb1e9e452c61a50239dae1e5261acc41186a34c49824df58abe306c3b584b3096a1a3c6fa4c1b9f9e1e2418c9399183647b43cb840528721d642af8fcf0f124e648118796a8734aac8d3943898371e5c7e78789080a0c6420483bd2732013c2af875920461e1c2af9049255650e46a3863b234e390c60d8c350f164aa40d583ad1e99408e2028319015e4bec93d91a71f7e3edc84d812b1f6644b27e7d3991f9e1e1c24b87970812440c3c581330356408a808c3e7202243927e7d3990f2e16dc2af8fcf264602142db855f0eb2439485a9323010a16dc2af875921ca10246e58ffd0952129489b8231202a1e2c25484a51b664cd289bd137266a31146f893030f1542d62048ffd23223be471c921326ce42d49184fcf8daa1b5c72e8fcf2426514a6e5d323010a)) (q (ReplayFast.packedGroup 6 0x3e52612c7870156309267fccff1a0233ea71fce3f1f4a3ec266cccd919b63382761d18b1d854e368c5938c9d133a243c54f519ea21e1a86dd29721b552069919480a2c7458c3c34ffda5763ff43cc501187b640443cc4f5d9eba1e1a7ebcfd725793f3ea368fcea0c74dac8314e399c0e38e2667cccf26a53d7e7af9354a41348249a9503b880a1e5a785d0410f1a1af42f791d11e16474485d4f0b8f1e5054601879523764444785908f141614bc3cb89cb0bde47446d78af51c16513c81d9399207a510c4c9897d278e457c98d90052376300c3ca86731a1a1e5c9e2934f15be44447858a9117fe0e8c1849043163a47446d78e571dea40ec73f8e1300f201fc7d98d05189235547498d491a121f747cf4ef58f2e300c3ca93c523762ffc1d183091a1a3bd403c807f1b8a341277ad1bb18061e543398d0d0f2e4f149a78adf22223c2c73f515f9906457c9bb4e7f98061e548dd9111211e282c297830919121e5c20089cb20862c742f78b5f23a23bbc6d78e0b289e40ec6ec9399080640f473f94431dea34fc4be91ef287a4f1ca01933721d2368c62f947116da42249a2534f861202149a7503b98061e541d191bb0612501c7518451095234348e88daf186219b4705878f0bde451c69386bd22222ffc204852f2076350c3898cf10c22328c311901b0c4233cc14790531a92342c01a8d0904be334c74c8cec9f2717bc8e88daf208653048168db30c023e4a94fc79507463c0c94f8c2897ff4e645ff8bfb0f2a3d3c20491d119921e3c2f791d11b5e513c64092a3254933266648c8b2206381c9094c8182864c8c102879526263e2c7a352a5a49a443a7c5c79326461e547c59399074604dc8e8875f0bde4a943c98f8b0f2a0e8c9918c810812282c2f7813718e64e649e28bfb17ee4bf45af91d11dde2b7c3af81431fde2ffc4e592a31bbe4a349d189e11d464e3c6c08db31c0e53046868b1d18b24c8c3ca91110a5e4e8c1f189e114164f94552939916be3bbc0a190c717fe272c6ec90f726461e5488893e527320e8c09b8dd923a2050c1028d190e2e0eec1da910f2546377c94692d7274637247518d77048e066c6d987891eb212a422886bd08e20d2c7368d0b23f24ff287bd2d71b9243dc8e58247280625f448485a922564f1ca2389931a7e23d46f9913521d22a447ff93b526aa4d4c97994b32401316662c824715ea4b0c7f5890b012251046828fcd287a4cdc7ea94c927aa3ebc8f8930498b34b0c3c452a59e5e3ca46ba910f254a316412f8e991a1a4bec9388789094a41d435e8da8a60b1e4c7778adf16da3fc47d88d231df63f9c94c91d92112317c933930520fd48067d79200a21f1e541d19323026e47447978f291aea4a9462c825f1d32343497d927108ee1e227c5d1d126463ecc7c58ea323b61e549d192a3221d3eb6991812b1f5a45947518f8aa7ef1e4c13193f69da3264c768878b1a62417c93b90a29da3282c95591910f161e5c9f291b71da249846648fb313261e5417b8fcb15be4bec89682f102623efa7e5cb1d26461e544e588f51f963f344be8d8b1d4e4cdc73492ab21ba242c88691f51dde2d7c17b8c5f29663ebc88382f11e45428e3c5879727ca282c93091dd2146420499188f508f24aac86e92611216443478f50a3894a440a78fd323139623d47e58fcd12fa362c75390e90f2e4cdc3c58eef25562d7c3ca8af5270a51c43278f0b0c9a2b7c95f8f1f18be4d4c768908915fa2c748ec8fed2392428ca508b6c989f0bdc9308d130576313c62482c315ea1e4c56f8eef21524e6417882f905d64b7458e89cb0f2e10243c88a0b18de4774a1c879516be39d475190dd0f1625f4704912b1f9a3a9c7349337152248641d19129006e4a9474993d51bb6345c085807f1f5e3a143c6899327ca4dc43c88ddf0f161e348ee94072102483c901905f2856473c7968f9719ea37642dc8dc6a6e317bc9b88f2391ea25f43c58eef15ea242c8868c5f2112476479194cb1f62348c77d8fe71bfe2db4851909326a6386c92592be9e4723d4485910d12fa1e2c94c94bf16da424c9a992bf19c626946a7808f1e465282947ceef15ea4b4c84491d923123ec46918efb1fce52fc849930f1abe42c495f8aa51b5a264273ac795273242042048e750f22377c6ba4e099b12362c4858e0911e942a693090bb0f1138263c885b71c12417c9e0548391ea3e0a71fcefb1a45512615d8e98a4c30b14803501f809a407a69fc9930f1a4c8c4e58d3ea08341048c54db5a316272c4798fcb1f99497e72c92aa9df73e9477d54d1a9a21e62869d0d30f3148d691a87989837306c3cc5439a8721e6283ed07d0f3142063ac87989907320c3cc4ffb9ff61e62a60d4c10f3137366e687989be337c43cc51eba3d61e6285ed0bd0f313e667cc87989eab3d543cc50a7a14e1e62a57d4af0f314dc69b88798991b32343cc4dfb9bf61e62a17d42f0f31323e64787989c1338243cc510fa21e1e627c5cf8b0f31480e90187989dc73b8c3cc4f919f221e6271ace350f313ad675a8798a6874d0c3cc515ba2b61e62926d24d0f313b6676c8798a20f441c3cc4d279a4e1e62821d0430f31435e86b8798a807500c3cc5109a2121e62a0ad4150f314f769ee8798a46348c43cc4dd18c521e626f0cde10f313e9e3148798983f307c3cc53c1a7821e62963d2c70f31) (ReplayFast.packedGroup 6 0x307a74ad03b1d294e7681d939ca78340ec9e052c7a0764b1a95dd03b2575469e81d91a6a50340ec9408798a44b40ec9125253a076494a917d03b245d370e81d8dc2a29740ec8a55175a07645d2803d03b200d446681d9118a20740ec8814edba0763b6a79ed03b1e79431681d90c4a03340ec80c5361a0764d82754d03b1d5138b681d8e2c9c3b40ec70e4e47a076391a722d03b1c89381681d8e049bdb40ec6f64de3a076378a60ad03b1829379e81d8de6a4ab40ec92a4dbfa07636fa9ecd03b27b1381e81d8e06a4e340ec93852a9a0764aa297bd03b25ed35b681d8d6ca80f40eca034ddfa076377a946d03b2519374e81d8dd29f0740ec8e85291a0764a4285ad03b21693d1681d8f449b7740ec6dd4ca1a07632828edd03b23b53cce81d8f329e5f40ec7975015a076405265dd03b19753eee81d8fbaa8db40eca364f29a0763ca294ed03b2539479681d847b25563d146d787970f0e47942f786bd0f2636c418193ff1bc63e0c3c88ddf0b6e4e648ad8ca7275651d43c691151eea4e2a7c1c4090f2d4ffe3cb8787092e4ffa9c5d1ef28f64e2c6844f11a07617bc9558f451b5e4b1c78886f4a8974e64a25918b13963e0c4bf90972076242c3cb878713c210249d55097a12e41fa7c1cf832316272c4798d8b0f1a264c8558edea12f425c3c64f83a076512c485918b139623cc3c3878b12fa362c83f89e1275610243cb544ba8961e248c589cb11e6264c7c18cdd20fe27844ef9399293f40ec3c682470f2e4ab46ef8787293e4aac490891f2346412c2f78f451b5e426c8858409277a40ec3cb8409255a4aac7a2910b1bbe1e1c28c851b0ad63ba48928ca720d241248f7938aa77b1bd41dc814f277a40ec07480ed234d4ef69de8ebf28fa1e2c70f8fa8a897462c4e588f30f0e44147c14f399ca63ce2a3bd39728ed43e682f90f8984f309c7f54ff58f1e1e344858909275203dc8a153918812282aa55c79315be4b4c9b14ee795ea3b9a66dc9cb0f1e27847198cda98af315c3c34ee79dce52ac8445359a5e64d649c8533fa67e3fd4a258e3e9d131e2c8148e88a86347fca08d4bf282250c471f4fd99326516c3c5897f1fb1521e3c492131a5d3fe64c98fbd1f8a24247fc897c9fb31e344c990ab1fb12ffe184802b216552266ef879727323fa465c94889f9f36bc358946d1f9e3e4aa26c6b128da51347c9529fa37601e403f8c030f2a1e5c1d1929f06660cc478193a525f61e245ff94871bed4a7e3cb91bb18061e541d1932300f21f0c8e89399253e4b6c9518ddf251a30543c78db31a264f146148ea3274a4e8c7a652dba53e4e6464f91d11fee4b6c99191bb0f2e300c3ca911127ca4e6494f8ff7202e25f403f8daf1aea0e8c1848e9304ca42dc8478a0b193e4f1c93c807904be4e948e88f2925f630a43c7920f08f240744c98f1ea5b74b6c3c44f4d9e9a521c610529f9522300c3ca93990f2e46ec88893e50bde2a948478a0b07464c8c4e580790f8601fc5af91d11b5e3bbc6438c891a1a14bc78590430f12242c184901721ba02bc6fd944112fa442417e8fcd1b124bf47538c35266e49d494f8ddf23ba313c8a08d751f52501c9d28c291d2623d49198ed11dfa277c132910d1b2a2db42d087171f924a4c79892eb1fc94a7e3ca807f25fa2c7454893231396021456f807916be1e3c8ce929f18be52cc7398faf15ea2db490250178f2a0e8c3e1807f027200d4a3f816f202e34241328f9f26fd37ee6fd91bb010a2b7c03c807f23a21afc6d783190bde423482089cb154a2bd46018b5f0f2a3bbc3cb8a91061249942048a0b0f1a4bec78182f505e22c74a4e8795074647a2a4ecb6d25324764844937324ea4cdc9a5897d293a3b0481490609bf746ec0428adf00fe300c3ca879708020c6c18b91d10d7e36bc18c85ef211a50bc3398dfb1bb23acc5528af51dde3f9c71f8a9124ca51147ef93d50f1a1e541d1830900f201fc5af92fb1e060bd41788b1d1f5e3fc45b691e9a3d24e948f88f809d67489c03f8b791d66388c913936904263e6a7f2cb1d26aa3f947d78ff11c7e3f9c94c91d915ea422290fc07f243d50de8e88daf0d6245247c986950c8e50daa65cb5f0f2a52fca6593e91c7d44263c49163021a010c8848d5c9dbf3f1476f4f998f1e16dc7cc536fa3da125c9b75155941646729b1ceef26c552ce96994b29fc72bd47f152798c56272c8ce91c7203a483c93c521f827208c490f91549f0b01fc7c254b797f21e2412380af1b4a52da8afceef29654e2e3c5813327153d6e3c5816f1eb551fe955947f0f29479e5ae91d91fda4ece5b6879516ba39649d9539195fa3dfa605cc0b1dcd3f8e7f193911dde479a902cff1240940f67128b1ca57b2b8457a8e10a33b1e3c4f0919c99b741fc66d4c3fa6461e32a02d0ad280940ae3c982bb28c133f60e38cfca7eb1e4c13193f5205541ae8358dd91a32050c6859159187d33869bb900499b7499c6e58a0a99fb33f474c4fa58f1a011c8278f5699f74e84a1f4d018f1e053c1b98f40a30f1e2c118812d230d3e1610381e0a28345047c28f28a3cb4aac81d93991d2948169028e3ea05f40bc3c94e919d224792990c203264136467d78d90a7673fc49d94d919fe236429d9d3b31c7d36466c88e3ea3ef41043c98085249e50fa9cfd39f23ee3f9c71f4d7995fa35e471f4c3d987a))) (q (q (ReplayFast.packedGroup 6 0x474c3058d971d6251da8accaa521623b9c8f3814f06e23d1c7a0915924814b1e95593991d2a462c4e58db5297a4794a1e944b0f1e38cc6cc8fd51416499c8fa8ae115224b4c95e878d21561e5c0b789e10f0e44147a288f3258e0e5475591d31b2e357c949900528ba4e5c7fc804f27824ee46e94eaba5564e6474a8ae1231636d48f2943d28961e3c7198d991416499c54892d3258e272ca5e8fd523ea4af435e85ef0f260c0c3cb83ad207a52843c68aa50c2242c47558ee723ce0d9c1b88bf12915474e8f2878f0f2e4f6c3c6816f207a52848f391ab06ce0dc45f8d30317e23422963d2ab27323a548c589cb1b6a52f48f2943d28961e3c7198d991faa282c93391f5257a1e5c81e94a10f1a3d149658d2123ce4b1c5528d970e0e1c148e993031d7949be3cb903d231647943c78e332896282c9338db5287a366495593991d2a2b8493792ab27323a543c983030f2e0eb4997878d23ca1e3c3cb93db077a1e4495593991d2a1e4c8c58c37139636d4a5e943d289638cc6cc8fd51416499c8fa8787092e05bc81e94a115c2398c6849029263a4c0c71e807d277601346498c5f257a2bd484491aaa4df317c9378ab9154a474c6cb91d929422d744e594bd1faa47d495e8faf0f0e1e34855816f1326441447991e727020ee4965837123fe3fd47de900515224bca8e9d1e50f1e38cca258a0b24ce4e649558e9515c2474a8d5d1ab23cd49be3cb840125564e6474a879323ca1e3c8c58c37139636d4a5e943d289638cc6cc8fd51416499c8fa87910f2e1e340b783ad207a528457086bd1a4e100c993931d00fa49bc3c887970f1a05bc8f2878f25563d143c3930320b61c1c83b871706d24b1a83bc79723ca1e3c3c6816f035641dc3c683bd053638f283bcd190f22349c35e8787092e4e649558dc11c7a35dc83b8e771dba449c971861d1b6e1c4c65690d7180549be934926f1d5a2a9462f92bd26661af42f794a10f1a4aac7a287970e2e0ee430891e7258e113c3828f1515ea4222999d3330e263d2c9088787092e4e643c691e50f1e4aac0a7948b06e2343486a8f471e82300c6bb90d71e4148468f391d31b2d4cce75691e50f1e1e5c201932725564e6474a879306061af42f7878d02de3d146c586111cee113c71e90292666098c63082ab1ee648448038ddd07da4d6a8e9d30f152242c2a50c78d0f2e47943c793c525564e6474a879307ce09a41d1878708120c0c8998791092e52840b7817f072e4e943c58d9f227e40e42d491d31eaa30ac7c485f109d6133c2668de318963902a50c78d29421e1c3cb84090f22125c95593991d2a44cc3c9830323ca1e3c9e283e704d20e8c7a28d8b0bde4fc43cb84090f224e649558f451b16447c3c384971d2a1e4ca138d0d0f2e10243c88d270f0e125c95593991d2a1e4c3c691e50f1e3d146c5929d182a517c36d86df27be4b1c7108c8f18021c5c3898d2b277218246ac90d7048e41e2a13ce391c86509c3c553f198523c0c6cf913f27e23d2c81c8c2b193e1c5c62a86fb26861c1c3828eb91d36075c69253e1805a4f848144c03a5563d146c594c3182a3c9a84cc9930f1a47943c78e3321323b0a60ec79325561e5c94d90431bc23a8c60a8d611f2a344c60e4e0d8f26020c7064d718f1a1e5c1de8d9d1a1231b41494c938f2e1e340b791e50f1e1e1c5848b0b237e48a4841867d05be40a46498dc11c7a35dc6b850778f1a47943c787871aee41daa27c909296145f64e5917d24113c2e6898e7d1a09522681d94889b5f40ec7058daf1e161e3ca278dd908ee300c3ca9041237644449f286bd1f262c748e88daf18622bd42f79147211e36bc64d8c9520f9423e9e4908f199227847198aa514160e8c4e58a9116be3bbc7fb902d1b664a8c689864f2886264c69f8adf12fa50f49e390e920fe4f5493392891f5e42c484491d923123ec46918efb1fce4a64a5f8b6d1cae424c1dc832d2942053c802930f22a205fc6419495292235dc82b529fa0764a7a6fdd03b1bf550de81d94369f3340ec7cc51a3a0763c2a76fd03b1991362e81d8dae9f4f40ec7d35097a07646ea7d6d03b1f593dae81d8f6b0f314fde81d93f6a9a340eca68536ba0764daa947d03b251d514e81d9452a1a740ec8695235a07648d260dd03b18354a6e81d929aa82f40eca0b5309a0764c227fed03b1ff9455e81d9156a26f40ec89b5081a07642029c5d03b19053fee81d8ffaa98340eca605381a0764e02795d03b1e55373681d8dcca98740eca61509ba076426a6f8d03b1be151d681d8c02a3d740ec8f550bda07642f288fd03b223d4eae81d93aa991740ec6454f55a0763d528d4d03b23521e62a5cd03b2971429e81d90a6a95f40eca5753f9a0764fe272ed03b1cba1e62a3cd03b28f1442e81d910aa8bf40eca2f4c8da0763232a17d03b285d323e81d8c8e9a8f40ec6a35419a0765062804d03b2011480e81d9202a0c740ec8314ee3a0763b8a7c8d03b1f2138d681d8e349d6b40ec75a5343a0764d0a8add03b22b5493681d924c9daf40ec76b4ed9a0763b62883d03b220d329e81d86c90f31349e81d8d26a08740ec82150d7a076435a637d03b18dd38e681d8e38a80740eca014f27a0763c9a709d03b1c25505681d9414a3c340ec8f04ec5a0763b143cc53dda0764f72918d03b2461374681d8dd09bc340ec6f04c1fa076) (ReplayFast.packedGroup 6 0x47943c792ab27323a54570918b13c223cc4c9926f12fa3f1466e8cdb0f161e5c2048a0b210a2a943c88f451b16390c94e8a91216245f43c391051c66272c8a189091d9a40346da94bd287a512c6cc8fd523ea317c95e94a116ba365c7f693ff0b521af42f78da30f1a47943c7814f0f2e0ee49cc92ab0806100474a8793040e4c9c7319263180a0e4c8c74da39b46376457a8e051bc64cac228852f1d42464c6618abb192234f482586051999450e8c591e511e6264c66e926f12fa3f1466d8db5287a512c3c78e331b324aac9cc8e9515c2421462f89e10f161e5c2048a0b154a1e447a28d8b223e390c54890b122fa365c9ff87870b52272ca5e8fd523ea4af4a5087930f1a091c73e91431a262fbc5f9825d0576305482f90431d422c748f383b9029e0cdc90d90912072398c6805143a5564e6474a879323ca1e3c73e878d048e1e5c204879127fe100c1818401274a4cb41dc814f2836450c8a28e8d01ee3d2c82693a91b463fac96b839d07da07640ed902f0f454cb68c591e513c24aac9cc8e9515c223cc4c9926f12fa3f1466e8cdb0f161e5c2048a0b210a2a946c58a91216245f457a8afd139636d4a5e943d28961e3c7198d991faa47d462f92bd29422d746cb8fed0f260c0c8f393b3163a4cb49be941d25524c248a48ec5237e3a8c7ba9265294942168c591e511e6264c66e926f12fa3f1466d878b25564e6474a8ae10f261e343c789cb1b161e5c2f786bd210a10245058a911abe42648028909249642bc78382471cfa013c18c8f0d25564e6474a879323ca1e3c8c5926f11e6264c66e8cdb210a2b843cb8a911abe42644848e7d1e264632786cf0d24de1e2c479899312fa3f148c589cb23ca1e5c2048a0b19ba336c84292ab27323a5457087911e8a362c88f8a911abe4014857924b213224243c983030d7a17bc3c38d1304ba0aec82f8f732782390426b865e9e1b3c349d291a719d63c42842d18b139636d4a5e91e5287a512c3c78e331b323f54479899319ba336c8fa94a125564e6474a8ae10f261e347a28d8b0f2e102418187911c86447c94e8a9125a64af46cb90851c7e091c0278c1d25564e6474a879323ca1e3c3cb8de91fa530768f38b1d261230748218db90db23c4271fd08525564e6474a918b139636d4a5e91e5287a512c3c78e331b323f54479899319ba49bc4be8cdb23ea2b843c5879708121e447a28d8b223e390c94e8a9125a64af4a508b5d1b2e3fb469387870b52125c505879306063bcc3c689e11212426476a8e3f163a4aa49848c1d20864a5c6dc8f2b1d4636ec60a8cff22a6392c64f94c71b4e325c9d9814f25564e6474a8d6118561af46c5942f19b23dd468c8d709c7f4aac9cc8e952316272c6da94bd23ca50f4a25878f1c6636647ea88f313263374937897d19b647d4570879708122a4496992bd29422d746cb8fed1416100c20087930f1a278492f91d9231238fc7f394bf23fe531c4d290c71c4e472457a8afca10b4aac9cc8e952316272c6da94bd23ca50f4a25878f1c6636647ea88f313263374937897d19b647d4570878b0f2e10243c88f4515224b4c95e94a116ba365c7f68d2714161af43c989e124be401c996946705763cac8ec91e71b7650bc8c48fd31f7238fca638fe723fe52fa995d18b23ca23cc4c98cdd24de25f466d9099262a36d4a1e944b0f1e38cc6cc92ab27323a545708c5f29422d744f08787220a272c92f92f32656402c8c48e3f1fce52fc8428fc69e733a349d28d051e724132721d39925563d146c58791223e1e1c24b926f0f1638e472153ffa7324aac7a28d8b223e1e1c24b926f0f1647943c792a31c724f5a937c7971b164aac9cc926f2546426c2018e950f260c0c2008f45245e4ffc3c391e50f1e071471c8d6d1c863c9c3c6816f075a513c1de92c119824f84041913d26764892960d18b1b6a4794a1e944b0f1e38cc6cc92ab27323a54570926f038a282c93389cb11e627849518d8b21364ffc3c38e391ada390c62f944f1de625fc3c690ab220a264c96089091af64c3c6cb94bd1faa47d495e8797039205bc81e94a123554b063cb8d8b25564e6493792a32136100c74a8793060610047a2922f27fe1e1c8f2878f038a38e46b68e432022071c3c6816f075a4b04123804f1c0233f489f9185010607540eb93831c91513ea508b5d0f2e40f495593991d2a462c4e58db5297a4794a1e944b0f1e38cc6cc8fd524de0714505926723ea2b8447989e12546362c84d93ff0f0e38e46b68e43272e4a4c62f92bd1f5e25fc0e4878d2156264c88293531b2e47648f39381291647fc86a944ea4df1e5c20493990f2249bc7518c0308a21af42f792ab1d2a3d146c594c32316272c6da94bd23ca50f4a25878f1c6636647ea8a0b24ce47d488f87970f0e1e34855816f075a40f4a508b5d15c2264c4f0910511e62a4496992bd1f5e4fd482f8cad12fe4e5c83892931e96357c6cb91d923ce4e041b891ff1fea52c29fac797075a1e443c3849727324aac7a28d8b24de3a8c6018e950f260c0c35e84512316272c6da94bd23ca50f4a25878f1c6636647ea8a0b24ce47d45708a9125a64af41f284031c26401c9fa92a11a1a1e340b7903d29424b1c38b8f4b22b24aac9cc8e952316272c6da94bd23ca50f4a25878f1c6636647ea926723ea2b8496992bd08a234344f088f30f0e)) (q (ReplayFast.packedGroup 6 0x38e484585ef0d62410c8c082fb05ea483485393a7273652dc81d910ea96f52dc684539da5561e5417c93f2a65b2ff4804879504ca4cb4a3692a9273a3a8c3ca87970746422c749532d86124aaaa37cbfd17f21e54132946ea0674aac819878aa25b04c4199912ca5574aac3cb932d0f121e34956918b25363a8c7a28d8b24a64a8c9cc8e250f161e1c250914b1dae0bd417d906305f24aa488f90970f260c0c2f7929720864f748cb8d571b9235848a48c2b1eea34228c5cb1d2316272c6da88f31326337475387970812282c99b8e69265a1e243c692ad212e2b843c9910b0f1e467473e91f5199e3b0c86a948b270e479c62f92bc9d872c7466791d92316272c6da88f3132633743cb8409141639a47539337221646748fa878d265a1e243c7824727324ab484b8ae12556317c95e8d331d863434a0d817f0092300c9d986db1e213b0e58e8ccf23b21e5c996878923164ab484b89cb1b6a23cc4c98cdd0812282c7348ea7266e442c8ce91f515c21e3c719890b18be4af4699897d0f0e2784761925f218e448c57a8afd267e1e34996878922161e3c123918b040a050c3cb92ad212e1e4c15d830304ba3dcc6898b1d13c2272c479899319ba1024505919d272e4aac7a28d8b2732447c20184010bde1e1c19b94bb06e6397c98f923527ae376485090c125f21afc07a8de322260b8c958533f96da4cfc8ff91c923aa52c2891c797265a1e243c692ad212e1e4c73e8d0518524e94095912323cd497e7618b1d199e47643cb932d0f12462c3c692ad212e272c6da88f3132633742048a0b1cd23a9c99b910b233a47d4570878f18be4af469982470f2639f4201840124be462458e8ccf23b21e5c996878923161e349569097139636d4479899319ba10245058e691d4e4cdc885919d23ea2b843c78c5f257a34cc3c98e7d06063c1ca468d9f1e2609749d983a307ce3c0c6158c52a3134624552897d0f2e4cb43c4918b0f1a4ab43c3878f13c2272c479899319ba1024505919d272e38cc9558f451b164e6488f84030802425c3c983031216497c68982bb04ba417c7b98e43253a3d248ad8ee91d7a30ac5488ecd15ea43247e1900f1efe4e7a721c797265a1e248c5878d255a425c3c982bb060609747b992ab1e8a362c9cc911f0f1e27844e588f3132633742048a0b233a4e5c689905f12fa1e1c2d48e3308061004570890b1c86341c9518ea119aa1e5c99687890f1a4ab484b879304ba2fcc3c782471cfa0ee419b814f243642449764cd596da4ecc66a933f07ce3ba48ff8c2b219252c28c4cc29274a2d748f390ef2312389c57a8d789d871e5c996918b0f1a4ab484b89cb11e6264c66e84091416442c8ce8ae10f1e38cc4858ec31522357a667c797265a462c3c692ad22161e3c4e588f3132633742048a0b233a38cc6da8ea7266e425c570890b199e1e34996878922161e3c123879723164ab484b87931cfa272c479899319ba1024505919d1b6a3a9c99b8ae10bde4aac7a28d8b21aa05bca458ec70f2e1e343c7918b139623cc4c98cdd0812282c8ce8db51d4e4cdc956909715c24aac38387052606408462f8af521113b1e37d87171b823b1c8418c5f15ea4222667cec318be365c5488d5ea72f462c4e58db511e6264c66e87970812282c7348ea7266e47d43c6932d0f12091c95690970f2639f47198ae112164aac3c3878b12fe4e5c86a90ab02de522c9498c5f257a4e1c8f38d9726a6333c0278eff1af63c443828ee8a70f1e34996878921aa1e5ca4592ad212e1e4c2f792ab1e8a362c781938724ae1c1c757510b963a462c4e58db511e6264c66e8ea70f2e102450593371cd24cb43c4878d255a425c57087930bde242c9558f4522161e2c7ec90d502de47d47f08c5f28f64af47d58c1b26a6365c8f39133272a4e1aa3dd32d12161e5c2048a0b2316272c8858fd91b6a23cc4c98cdd1d4e4cdc3c692ad212e2b8462f947b21062bd4844918b139636d4479899319ba1e5c2048a0b1cd23a9c99b932d1216442c7ec91f50f121e34956909715c24e649558f451b16377c917879328f62bd484193d51fc21e2c0b790d5163a4764699938123922bf49a9934d1a4202ec78191aa9fc31e34885878b215625fc3cb840914164e644c9932d12161e248c588f31fc24e34a4f89dea2171e5c956939925563d148858ddf1b16447c204905123ad397e996878906e6397a681cd0318be365a9c3d3870f2d390e3c38e391f514cb69968e4325564e6474a8ae1231647944f088f3132649bc4be8fc519ba336c3c587970812282c8428aa5152242c48be8787220a1e3c71989cb22862424766900d1b6a52f4a1e944b1b323f548fa8c5f257a52845ae8d971fda525457a932a9c87390c95593991d2a2b848c591e513c223cc4c9926f12fa3f1466e8cdb0f161e5c2048a0b210a2a9454890b122fa1e1c882878f1c66272c8a189091d9a40346da94bd287a512c6cc8fd523ea317c95e94a116ba365c7f6840308021e3411c8af527fe4edc99553ff8f2e10243c8926f0f164e649558f451b16447c3c6878723ca1e3c60f905f0472053c74a8ae123162784479899312fa3f1466e8cdb141642145528a91216245f48828e331396450c4848ecd201a36d4a5e943d289636647ea91f518be4af4a508b5d1b2e3fb49ff840308021af457a8dc326563d1c1f691ca9c87) (ReplayFast.packedGroup 6 0x3e0c803941316ba272ca028a0b121651047e6927b186a2a946a3925520be2b84a1d933713be41fc57a90dd163a3a148db89931b36317c95e8faf20a2449447a916321e2338c7e4897d24124c546818ecd1f21338e47a90f119c550fe955878f27324d9c3c4879128da02bc6ef87950f1a4bec896943f1ba25344a5c512da25a1e526cdca0b24ce366c98654af9ada52baa02c90b1326516a7f4c90b1326516a9bcd2ab0cc2197c8038e78a61b4aaca2d8a0b24ce359c986937712fa08c49bc53678f224d9c3cb54878d7a11ec85e8e0508a2521a9b3c78f0b6e377c85e93671ed6484c7f45361a5561e3c3c885b71bbe420484d9361200e37c4a0b8f7723223ff48f794049e7b0f9c87293610f29477e9cc91de9a834aac8f782291a8145e63ca813922f151b6a36878c98172bd47f18c0b1b213b268e494109f232bf45ae879523b23dfca084c219d1e3bb2945d2ab06224a2c6848c211bb6345c7518f911d923cf2942d2ab027208c49428f8525464b32809d2ab07ce021480990ad22c23422927d2ab20e64cf4951924e9daf42c4505917d13264dda8b0ce6322c1513695593231396242ca208fcd1da63a9c99b8409141551b6a36878f289a3b5c3ca5355a76a4d548048c5ea8e34f54a389009a7ca2b82a26d2ab28da1e3c17c93f320765132a36d46d0f2e4024946929d273a1e2425690db0f2a4a5ca1b94a6a1b74c8c8048ddf13964e7448494411f9a50f471989e11b02436ca238d891faa33646f38cd9264638cc4e590091bbe27846c0939d121251047e6943d21b6511c7ea8d890f2e2bd477792e1152244a493a840922aa3f5a6f3cae11bce4c8c4e5879723ea4e448ce4de79bce4af266cccd91dde4aac6f08cd92106402495192a90f2e2c24585867d0d064e743c486b5095a4c8c1028ddf20d63eb43af81430d0219e4914946d06124a749468793010a3b9474f82df1ac61e2c94b90f927b240642f494c326da35848f5925b045a09247479194a4b74aac3c98d9f010a1e249518ea31b76503c92d8d2923de34148398e5b1bb232bc2c385bb0b6a4ec46594cd9a1b633649ce89091b1240246ef9323288e2bd4844937d15ea4e744848d892012377c99189cb0f2e1024505919d20124a3494e939d0f124b845488ddf12124c8ca2389e11c66272ca368797268e524c2048a0aa9274aac7af90b12526302ca4a9493265236548d488f4a6fb2b846f34cd999b21e5c8ec937d207a264c804929d251a4a5c9ce878b0f2e36ac9f28ae12012377c2048a0b253a4a3471990e099b334cc991939d121240246ef89e113961e5c66c8d7d1c4a10243c5897d141636248ce90d325564e743c493231f9e4ecc35a92a92012377c48487971c4a25f46c489cb0812282c8ce878b0612378494e928d27ca4e843c98ae1010a3c4c82192ab010a4aa4951946d1b16506475191751a0a367c8398f711bb245ea821d29720862bd45488c1526c2491457e8d5f0bd24fdc3cb8e250f161024505897d273a24248048ddf2646272c5fe8d3528d14fde6848d8b27ed434e552904315ea2a448698afd21622b848be899326ed35f68e48d7d1f9e402457a904321a62b848058ec50f264aac0428797207a4024946929d273a1e246f0878b252e410c9b08db91ac230542f4924525522bd435c93b3061251b49f293a115c2402c8a492ab0f2e100c5489009253a4a3494b946d273a1e249548e310d72053c2048a0b207a25f43c583091bc212b44848ddf13c24a8c9918e3313962ff48de8207271234d48f58d770472264c7e088f5097638bc6ec8f4728ae0fb487f51499b1650649fb8ea31c6a34248ba8d9e9d8b4aac3cb9009273a4c8c81e878b253a4a3482190d326c236e46b08a910812282c4be83091212377ca368ec52552362ca0c91491d463832762caa513963b146a79265132633849794cd9a8223f3c5ae50db8f2e38944be4de7a646272c3cb84091416467467f52e18f2e2a949f292e099ff2a4496950e1a5564aa43c484ad0d6a51b434a890912fa4ddc6c49323139646743c589e115ea2a4457e8d5f2526401498c9473134a269c92590e111ea152c67f84bf0d42379c86d8cd92031436e82f90da9b574aac8048ddf273a24244be8d892646272c3cb8409141646743c5878913c24a749468e3328da2a9457a8a9115fa42c479c8ae1235223d44c99319252636ac98b8ecc9e732a94505917d13264dda7e7c79720124a347e794a7a5560e8c3c994a7286933ee95593e519f552b6297814f0772307c22285a9295a3ce274ac12b20b151a6a3490049bc34aac6f08795255251b4a0c92bb1d463a543c9939d0f121ad41848797298240fc12491e10062402482185ef182a50548378d5505263de41d48c6a9bc34aac3cb9009251a3f3c8689434a9834aac0a78d2b20124a74946946d0f2e3f3c82185ef29824344a1a945f1bc247f470e503fa55651b49ce878920124a74946929706121ae43cb8fcf208617bca608793182a517c6f08d131d46358481f93eb274a37aa8f0d2ab045a06ec0929320a86b50d4955539da5564e743c98311010a091c804929d251a377c951946d252e4aa46c59043298247847ee93dd015e3a8c6b08dc91f2a3de48a48e0d05be3694684804305e604229ced009251a3f3ea60903b1f9d402680492ab0f2a44443cb939d25224cb4a368d8b20c6)))) (q (q (q (ReplayFast.packedGroup 6 0x282c8408af51e764adc95590c50f26412c73e80af24861c5c3c6830528621e443cb8ddf029e506c746905528621e443ca90c50f263d146ef8f371ac248dc9558f45060a4f3c71a5237a7323c9a79bd2b7209650c43cb87952836490c37490c520823d1479b8ea325564adc3c980af010a0c143c887971bbe33f49e79399285a48dc61e50558f1605bc87590551eca367c9f3942d1c9d3cee5b68f3b1a7a3aa49c590c50f2650c48ef538b92fa44ac9c592d1186a3a9c99b8a9124ea4dcc7f18c0b23ce42c48449331238d3aa68ef878aa09750c466f8790a3bf4aac3c88ddf23bd490e95587951e8a43143c9830528621e446ef90810bde490c95585ef0f1a3d14862879328621e443cb904b1d5232c479790512462376c67c4f2f8f22377c84093991e5d412e95592b70f1a053c1dc85ef1e8a0c14840904b219e146c2b8851926f2342c7208d1b1c0a33a42f790bb0d7a383c6f68ca919c938163c48e7d283647047468e051cf20aec6cf93a5209a04ac8a24e0599d217bc7028ce519521862921d24321ce146c77c8e7927323eda77cccb127323cba66fd4870f113cbe7978cdf1df14f3e6ef908127323eda754d2ab1e8a0c146ef90811cf24e647db5145a28a3422862c78d1f06431266bc71719ad4316a1887910f2e377c84090c50f2a3aa4505939908064f3c6458f091f66381c90f90691dbe47b48929257289a47bc796899328fa417c65c92ab11ea4c8c3c490dd12164434794903b1e3d513695b92ab28621e449cc87971bbe420486287951e124f3c7d9921f1dbe1e241238e07191641a489291ed289a3d74173939aa89b4aaca3692fd256e50c43c887971bbe420486287951d522a949cc93231e124f3c7d9921f1dbe41a47038c8b224a23d4a268a0b0f124374485840323da495c886937b12fa272c7f494411f9a30d41238f29278a2d7c6a79227253e04dc9348fe30bde3ebc54890b1251e2b7c18294d10c9e302c686804926f22db46e79488a53f1e446ef9081218a1e549918f09253e4adc955946d0f221e5c6ef9081218a1e549918f09243e3b7c3c4824703921fac0fa91371e021e246fd87909e033c0464c80cb189e0bf294fd29f03c5495e95b92ab0f12091c99187950802495ca3f8c5d046204e484a83b525723e149b481f520523c049908c7d2969487e95b92ab0f2a4c8c3c5921f1eb53aa63c893e527323aa2a18c4090f2d4bf6a368b1ca6934d2497e546d8f2e51b42048790a6db3d149b64c97a5e62b849878c9728614ade95b84090f2d4ade3c792b71d0a1e34a1f939925561e443cb878b02de0eb401a8f9d1bbe51b4840909b1ba24aac3c887890b6e125c72284b925dd37469559007006a0c2411880af21f6374417e90290f2610046068263010a0f8463d52b7a5563a143c587950f1a1e5c0b78231256d3b268ec8afd1d913aa63c8878b1bbe420472e8ea8a87f4e6495587971d0a1e2c82082310f221e3c6ef9081287e1e4c182808520ba3794a1f87931d0a1e2c6b692170f1137963ca83a502720f9c0f08de525563a143c58231206a1e326f2cde525561e2c1188ddf1ea24484a3e91b89bcb379495587930f2a0f9c182878f1bbe02bc17b878918c64a9c7cc4de59bca3ecc7818fb727d935b6955878f0f2216dc6ef90812136401c820943f0f260214a3683051d0a1e2c1188d6d24aa3b8c23d8d2b1be23a742548f1b015e34ba78dc2fd0d7e3c6a695d2ab0f1e42043c88ee31a56377c7cc909b1ada16dc3c98085060a3a143c5823123723be42548f3d0f1a4d846229338a87f1e443c78ddf287e476ca5c543fa5561e3c84087911bbe3aa47d9943f23721e546ba87951d0a1e5c3c5903322f13796955878b0f2a04e41d28231060a02141f38de51ea2446c6228c5d1aa23422a1fc79725563a143c582310f2a51f495b5033a5560c248194e859d0a1e5ca1f879326ce242c3c8878f1bbe282c84089df27324f3c61f94051f66272c83f92671ace1e347d3911921021e446ef9399279e264c62b85a9191a46dc24f9270a23314b4297899322324ddc794897d1d4651fc62e8fc89f4f3e9c84d4e859d0a50fc3c987950f221e3c6ef908125ee4312742d0410f1a4d9c3c790810f22377c3c4943f0f261e5c7428c79a55605bc1d2813904620c246e8803521da431487d902904ca31e46308f9f1ec23a8c79a4e8593263a12849d09328ea532a742c97d26ce242c9bb8d890f2e1e44a1f879327ca2a9456f8a0b13be3a148be8a9121613a163c790810f22377c9b3943f0f263a144e58a0b121651047e68c3515be50ec99b8c5f22be51b458e8d9723b234cc84994ca9d0b3744862543f8f2e4aac3c793990f22377c840943f2136401c7c18085060a3a1413190111f293a1695593990f1e1e446ef9081287e426c803946d26ce1e240578d4724aa417c18282fd187e02147428da501da03bca0980d31f52310465090e4a8274aac3c8946d060a1e3c9cc8c3f010a4d9c3c480af1bbe4204a1f909b1f06401ca098b5d163a272ca028a0b121651047e6927b186a50ec99b8ae113be41fc742810d1f92499c62f92bd1f5e2a9486e88f521e225f46ca929324124c5468191d925561e243c8946d15ea2bf408590b716ba43744858b1d1416264ca588f7f28213a16955879128da0c143c79399187e02149b38789015e377c840943f2136) (ReplayFast.packedGroup 6 0x1e342048a0b291e24244be8d892882364c99189cb1d4e4cdc5708e5915224b4a72cd2fd0f2e1e342048a0b291e24244be8d892882364c99189cb1d4e4cdc73491f516ba39645b6899326ee2b8457a8e1123ce42245848b0b237e0b7c85b9005276a3bca783d3992205521e8289486a03f4aac3cb878d203e1e5c3c684091416523c484897d1b1251046c9932313963a9c99b8e6913264ddc1de948d1e0e518499493db23394ca6a47890912fa36243c687970812282ca208d932646272c753933715c24ca454892d2a6534bf43cb878d0812282ca4789091b1251046c9932313963a9c99b8e6923ea52341de899326ee3c1ca308f451b162b8457a8e1123ce4224773915b256e4aac042830519fa4aaca468b0b16120b7c33e9329237e42dc9cc92ab256e3d146c5878d264638cc3cb84091416272c4c98085060a523c484948d223e306c7db8e3913c23e548b890a51af5518695592b70f2e1024042830507ce4f146cf9461204e4ad49cc8d051d320d241ab915126ca4642783d2fd256e1e5c2048a0b2646272c5708af51bbe46748fa8cff1c223134a1a91e6989b377c57a90891b2e2c2458591bf1abe0b7c626548fa8da4adc95580af06321e5ca47878d1e0e49ec95b946d25563c1c18c80af21b23baca3a8792a4f71e2c9f28793203e3baa9e1d28d2785357e5488d5ea91f51b495592b70f2e0c64057948d0f2a523c9cc927b08120afc15d909f200e51543c58d8b249a4adc7838796a49b3bac9268d0d0f1a4f942f78dfd1e4a43147158e6326264a8c8ef8e3926d649c49098eb5196e41a426c8db0a6274adc95583e7010a0c149899393290a3832926d46d25564adc6c5948f0f2a1e5c84f94550f1649ec80383e7010a0aec15f80af27320c1418c948d1dd61e341de93e50bde4e946fe8f25218a38ac7a58e63249a0794a429313068e38367068c24a91f4aaca4787931f061e543cb8d8b0f1a4f949fd8dad0f16437c9cc8fb3a5563ecc9268c431e05523e991878ca13f4c8c3c6548da91a1e54a3a92b70f2e427ca4783370f123f4c3c9548fa8da4bf495b92ab15ea523c47a8ed3121651046c98cef13963a9ca468795213e3ecc3cb8789015e45dc20494751b16282c3c98ae11cd24cdc9cc927b1cfa0aec8ef8c1b28ce0e5c951919d1d4647d462f8e1123ce42248419165200533be991878ca91b4aac3cb909f0f1202bc1cb948d00964bd2a46d2b70f2e427c1998331291a1e3284fd09f26461e3284fd46d256e4aac3cb8789015e427c3c98d8b24f6401c15d8e7d2732523c18c878d1e0e013c1238cef077a4e948098eeb1ab21e5491581ed03e24db2809d46d25564adc3c983e70f1202bc6c5927b200e0aec0428e7d060a091c67785ef18524e949158dd9202639c4330509f8f2e427c3c593e50f19427e84f94750f29427e84f878ca2af455c9555169a5560c24057878b22d208c469d8035026648fc6845287a56e4aac1f38085060a39047389286a91f51b49558789291e1e4c3cb927b05760afc76a946d25564adca4787970f1202bc3c983191c2a3c1c7754e15a56e4aac3c48319015e012c70a80cf1ecd3b569d2878c9de74bf45488ef31daa302aa47d48f28ea1e52a47d48f0f164d043cb515f98be457a9a0d2b7255651b43c48319015e1e347839341009e4f9470a8793019e49ec15d8f24a1274764849548f8f2e4104a2a8793291e4f943c6548fa56e523c955515fa5fa457c9b18d90a1274bf484950c5a556362c1f38085060a39c42f78e2aa8634aac95b94310f221e5c8628793282e377c9cc906923da49cc703936b24261e2418290411cfa449479d8c4f07ce021484085ef0f1a4f1461482471e4a34340248d071bda11e46ae9385019a39c48094c4fa556313ca3054179e7643143c9878b208251569559455256d49cea18879124e64e64a0b5273a5564adca1890c51e7649cc3c58ea30f260c143c88ddf21024e649178c3f20d2447c8f691a520764cd28d2c085204e46947968e0304ce47bc8a78f8d215a04dc96c5273a56e4aac7518793208249ca79dd2ab256e43143c9830528621e443cb8ddf21021e547a28f3b23be1e249ed91ed05ee100c9cc8f3327f23e1c8348ea325763ff4912914f0f1604b48398d1325561e5c200830519be0b6c73753db8f261e549cc8c1ba8da4aac3c88797060a100c8408ddf1e8a477c3c48f33245e447c9fc8e391d464aec17e8ffd244a100418a8cdf0f16414482f8d8699bf4adc95587910f2e377c9108ddb19be4aac95b8231183651f43c693db077a342490582e103de07cc9e54cdfa462361a8efd46d255649ec9cc8fb69e771e5486294310f22410479d91df19be51b495592b70f260c140578231010a3b3c3cb84011e8a377c84093990806456c799922f24424be47fe9225281e04cc68481f30f1a4d441708e9099bf1e443ca878b20a214bc9cc9478a3bf50c43c891df19bd3da64c9945aa7571e4488193ab23da3da28efd2b7255643143c98789217641043ca8f45060a50c43c887971bbe4204828878d0f164e64201915b1e6648847fe81331d1239be84085ef08f64de2744d2b725561e4c18280851eee1e2c200911505c60b6c7448e6f1a1142ee80390ba9e771e54862879328621e4479d905123be1e2a79dd2fd0f2a34fc4c9904113962a947a28e5916ba431457087932862)) (q (ReplayFast.packedGroup 6 0x214815924ea67b49f4955933d24fa410497e92cf1ac638cc90492ab015e2424a208fcd1afe377ca1e80b714164cdc88089e125463b6405a8ae11326516c8ce8c5f257a47dc9559041259e482493e80b7141602bc48494411f9a377ca1e93371326516c8ce937b0f1a35fc88080b501661e4c3cb94552156522c7af900526ee25fc9e08f6ea3ef1e2c4be93c111ea2a448fb931921622d749498f391f5e340c8ec941123fe4bcca4b8ecca0bb48244be8d89233a1024505509ba4fa42046ef909a9edf4adc82092ab010a0c141188f6f20ba438a93ed27d0f2d38ce71992b6a41341044e552cf9ac62a927afd2fd0f2a3d7c98a92cf2412479a6b1cd630f1931be9cc8c6e9ac74adc3cb8d630f1610243c8901f278a33ea815d02b2555407e9cc92ab256e407c71687951e8a362c3cb8d630f1610243c893e50f260c148b39323010a523488f922f2022417c8c891ef281e4e8467e501fa56e51b49558e2d0f2e10243c88d630f161e549f28793203e053ca4783051a2a100c8b39323010a523495192811bbe4a3494e8c1520be484c6868e691dca3a7c9149083089608149c492b11d2a3bac35f8e6706da3d6461992b71aee307c6a090bf20f130ce14e8c329cd34bf495592b716ba1e543cb840914164c8c4e58d6312fa44ac7e68791291e24246c48ea7266e39a46ef919d23ea1e2c9f28ae1291a33fc95e8faf0f26264c9bb8c4d23b2504468689e12546407c8b38af51c66472457e8d5f2526401498c9473218e492c47a8dd7295a346c22886bd1e2d38b697e87951b16358c4be879708121e44a47890913264ddc5ae8a0b2646272c8958fcd1b123a9c99b8e690f164f945708793291a2bd492a8e2d298642d46dd939918de38e48ce91f519fe4af46268faf23b2504478992b728da4aac9cc8e390f2e100420487911b161e54a618ea31a26358c3c593e50f26345420191671dca3a7c84191752562491c5f682bf1cb63bac6ec86bf1b853c4e8e48afd1abe40146938fb8a48f4adc3cb83bd274a491c6824d15a5561e5c2048d630f221e2c3ca93e50f26407c68a8d111e2641ca68ad2ab0f2e10243c88d630f161e549f28793203e466405983bd1a2a1e5c20487911ac61e2c3ca93e50f26407c78992b725564bf45ae87970812282c99189cb1ac625f48958fcd0f22523c4848d891d4e4cdc734948d22fe1e2c9cc9103233a47d49f28e3313c2264c2d488f526324a4c9aa92bd1f5e47bc17b8d8b0f2a1e4c80f919926ee02d40599167060a2b8457a8e991a0a4e94a078f7b2022420c6268d5f1d91345668a904d274a394a826d2b725fa4aac3cb84090f22358c3c5879527ca1e4c80f9199029e25f4a47890913264ddc5059323139644ac7e68d891d4e4cdc734948d22fe4e64881919d23ea0bdc2008403016a02cc8b38b5d060a2b8457a8d151d32413468293a51bb63dec6c58f452106447ca388cff1f5e42248ec941123922bf468392ab2646358c4be879708121e44a4789091b12282c4e5948d22fe1e2c9cc9103233a4f943c9830515c23224a158037088a357c99294809a0f341ca2f8e2d1d463ff488a8d929a2b1e5c2048d630f221e2c9f28f130f25459e95b92ab1ac625f43cb84090f22523c4848d891416508c99189cb0f161e548b38d1513264ddc8e393e50f26407c201814f077a011ca3e8e3d181e2fe45fb8bf516ba0c1473583a92732364a8b3d2ab17ee2fd43cb8d630f1610243c893e50f260c141d791669a2b4adc3cb80470f2a358c3c584090f224f943c9948d077a407c0a78d15183e30146048f57182e0e4c8c74d15a8da4aac95b8d151ac61e5c20487910f161e549f287931e26407a68acd151ac61e5c20487910f161e549f28793203e053c8688047010a0c14a4683bd209e42b47d28e3d23de35dc0bc93a51b3e3bac72d93990d7e37646c58dc31db534563cb84090f22358c4be948f1212362450594232646272c4c99377238e345472e90cd1e2a375a72ed2ab256e1e5c20487911ac61e2c3ca93e50f26407c059897d291e24246c48a0b28464c8c4e5899326ee471c201814f17f22fdc5fa8b5d274a4e642008d92a19b1e546b1878b0f2e10243c893e50f26407c8668d611e8a3cfa6ebd2fd0f2e102450593231396358c4be912b1f9a1e44a4789091b123a9c99b8e6923ea1e2c57a947127ca2b843c98cff21123c4c8f3548191ea52026b1d2b71ac61e4c6eb879728ea4adc9918d630f261e549cc8e5d250a4aac95b8dd71ac61e4c9f28e5d273240dc95b87952646375c7c18d8b271e3ecc7ad52859f064a12904cd9728ea2b849044d63a5564adc99194550f2a0c1481b8d632546071c74c8d9f04ba38d49cc8ca71e4d358e95b92ab264602146b193e30f2e4aac95b932304623b842008d9d05460a9468e84030f454f8e3cb92ab006a4f8a68ed2ab1a3a4ada9ebd2b71d32344c9eb513da5564adc3c98085060a44f4a248e80a8f31e4488184a928f1364e95592fd256e1e5c3c684091416523c4848d892882364c99189cb1d4e4cdc73491f513264ddc1de8ae1010a0c1457a948d216e34240238c6d1c7a389c6099471275633fc7d7900521124764a0891c91abe2bf280fd2b725561e3499187970812523c484901f016602d4a4391ed1416272c4be8d89291a3c1c8ce5487a90e4f147d18c28a90f523ca4694870f2e) (ReplayFast.packedGroup 6 0x42cc072918f06ce0dc460893031a1230b461190231d31447e93e8d8b223d4afe3cb92bf0812282a95fd2bf213642ac3c6509ba4fa4afc3c5909b202a32ec955879321020c14a1889a7134a151c2a590af249637e4a288fb8a86350c42f79378a137426c95b92ab0f1a42bc92590c7284642048bf8793060a1e5c81593c5250e49f46e589a71bbe16dc9e190bd20be361c8c8853524614a1e3c48e7d048e4a1c6828f25180239442f79378a1371e5484d9007215e492c955927d1bbe42043c98085060a17bca18901126f239047bb52bfa0821e4c95f8e6f28aa3f1295fd209256e4aac57092bf1ff6471c3cb878d1a7e3a9c61a933718be4af4a1a92cf25fa2b8498a8d0323b234cc3c6935316ba4adca538796a6a7358c96792fd15c24c5468191d926a64bf46b1941115c22bd457e91c916122c2c3418a9122b950d63ca943527e64bec85d87889cdf3f143ca93990f2e102493e8e6f12fe426c92a8d4720be377c7d4927d256e41049558d47213649546ef908122fe1e4c90194791cc2321c0c28f3d24413ea67d492b724fa39bc4bf8ddf0f2e328470f89930ad650b462b4fa99f52264c62b4fc5a4fa25f43c58797132610249bb8fc5121623d42db93c1217a3daa737c99326ee3f1448588f527321af4737909a9ff71e5c4c98d8d08124e647fd52bfa56e4aac3c98797257e1e5481592231cfa1e349e28c2900563c92911d0410f261e54a2a897d244550c695b856d08e650c295fcf45257e44948db92ab24fa41448bf87970f1a102476c8789295e49fa8dbc97f244651b495592b70f260c143cb917f0bde46dc17e831b010a42043c6816f048e335c955879702de1e4c2f791b704620c1468b84731bc61a0c7a98f7299af50c42b6856b1bc6335c6e08c5b24fa377c840915a98b73ddc7ca8c5b1d114afe82092ab24fa25f43c590510f260c143cb899308123b6495f94af1cf2401c6374e6fa55649f46ef8793060a16dc73784972862331483390c308a237b2911d2ab24fa41043c489090b6e264ca1892231fb647ca8dbd0072119449693e92ab0f260c1473c900718dd52be2f794af211a49f42d487970812495482f9125273246da846d2b721024234a1294309db349f4828939928f145fe955920924fa1e4c04283050f2e02dc057917f14161e244848ed928fa38e48cc86bd0f1a264c99e83b91a4e17bc6c587951e8a46b43c5897d0a5a14bc17b93771dfa37b41d78e131b7642d49128ffd1c6a358479f9441243a34d469c8e4aa43b401490e926aa883482493e92ab259e4bf43c983051db21e5c71c91990f1a0ee48d6878b05ee4cf43ca8f451b1614b42978ded1c2638d4a3e8efd16ba02dc50580af121251047e68f69186a2b84753933722fe499c62f92bd1f5e4c541438a911572325a8d6d2ab0f2e38e43c683b9233246b2933d20924fa1e248ce85b724cd38e690492cf25fa4aac93e80af016e282c48494411f9a3b647b48ea7266e30d48bf8ae1152238e42c4878d267a499c62f90b1257a3b9c8f34e39a4124b3c93e92ab0f2e2a4405789091db23da405b8a0b0f260c1471c8ddf251a4674858907324124aac97e927d2082358c05b8a0b015e2424a208fcd1db23da461a8ae11d4e4cdc71c8ddf233a317c95e89e1253a4a8c3cb8793225a461c297878d1bda4cf48ab91e712fa3ce46cb5073a0e6344c12e905f1ef9499e71992ab241224248ce92672862488c78e94829c734aac93e8d8b1db21e5c3c98e39202250cc839912d230e3d1488f905ea8674aac3c9808528653b6690492cf2082358c955927d25fa02bc48494411f9a1e2405b8a0b0f260c143cb8ae11db216dc3c6899313c250f4a2d9337186a467462f92bd267a35dc6888a9104ba42c4836878b12fa3ce46cb91e69a234aac967927d2082358c97e92090f2635dc15d830504ba3dcc3cb8af523324f9c05787891db21e3405b8a0b121251047e6899328b630d457085b7287a4cdc8ce8c5f257a4cf45ae8faf0f2a2784548906d21621e2c4be8ee71e724ddc8ec8afd2822472458591bf0d0642dc802915c9aef4aac93e92b7015e1e2476c878d0b6e35dc8bf80b501661e5c8398e99274a34440a48e8711ea4dec8cc90eb0772416488b90ef0f1630246ed91731ca6354c65994650d7a150c78b84451bda37329bdd2b725563a1c47a9073016a3a6476c9209259e4bf493e92ab20824adc3cb8793010a031c73d80af0f121e3499e80b714162424a208fcd1326516c61a8ae10b6e50f499b919d18be4af49bd8f5f23ce51cc09683ad1d82466c7454e879db249f495b92ab241238cc9678d6325fa02bc3c4878d20e605243cb80b3274a02d474c80b714162424a208fcd1326516c61a8ae10b6e50f499b919d18be4af499e8b5d1f5e1e544f08d771d0e43ac1dc8e952632302494993151a064d4c8ec94112106472457a8afc9d0f4b3c719920925564adc820927d015e1e243c6933d016e282c48494411f9a264ca2d8c350b6e50f499b919d26f627843c98085060a1e5c7af9293263208c4743812d075a00d487a8ef7032951ce719927d2556482405787890b6e02dc50589091326516c8ce8ae128823f34a1e933718be4a4c4f0947320422bd4844533da5564adc05a80b3267a1e5a76cd3991db14cf68158c289db34aac05787891db24cf43ca4ed9a556410493e8ed90f26))) (q (q (ReplayFast.packedGroup 6 0x4afe3c69209255649f495b92bf0f2e10245058e33233a264ca2d890b19ba23d424b89091b1a1e4c97d93991b3e071c9eb8f0b190a43f26cfd209208251b495592b70f2e100c20092bf0812282c719919d1b3e00d44be93c7134a269c0de91c5218e00c44c9945b12124bec66e88f5019e035c123917f0f260c1477087a3062e3bac0a492ed1ec6347a6cfd209256e41049558d9f038e1e5c95f8409141638cc8ce899328b624248bf8793010a0c1420190fb24124aac95b8797080610046cf8149038e2fcc95f8409141638cc8ce899328b6242497d82470f2639f40428305046208b44be93c72846431c8e292ed04c63d8c7768f79072237d287dd0fb01ca48f473d8ee11d06043c6104d9fa4124adca3692ab257e1e5c2048a0b1c6646744c9945b12124bec3c98e7d121645fc04283051b3e3c9477592f908060974a1980f125e20f849d650fda41249f495f87970812282c719919d1326516c4858cdd11ea43f424b8d8d1c8e429a719d2091c664b3c97e92b7257e27846c087970812282c69f933722022b8462f92bd15ea1e4c54894a721621e545ae8ee71f5e4764a0884030802522c57e91c91dca356c8f093589ab74b3c9048e3325fa4adc9558d5b0f121e5c97d87931cfa529c95f89e11b0210245058d3f266e44045708c5f257a2a448588ee723ce3a341dc840308021e545ae8faf23b2504457a948b15fa47249d292ab256e1e5c1ce87931d3e314471b912f045a4c829d2d3a51df9522e9048e3325fa4aac95b9041259e1e4c6ad87891cfa1e5c97d94a7257e27846c08409141634fc99b910115c2317c95e8a9121623b9c8f3948b12fa3b3c485917d13264dda9d2d2ab28da4adc6ad87970f121e4c73e817922fe05fc7758317072e100c2008d9f274a4afc123814f27ce385c07a931f06e652ea70bd2ab256e1e5c3c4824722fe1e4c70b8cb51a124ac41f094329d9f4aac6ad87890f261e5c8bf8085060a1e2c118816f1d9e45a26adc7970812282c95f8d3f266e4adc96792ab1ac64bf471992090f2e10245058af5257e27846c08ae11ab6317c8fa92bd1522529c858879516ba3b9c7d791d923ce5044836878b12fa3d148f7822d046a3d2c967946d25564bf454890b10f2e2bd48bf8ae10f2605fc0bc8fbf08060e4c9888c6528fa52448a6930f22761e8aa3ed2cf28da410495592b70f261e5c0bf917f02f23efc54890b126223194a3e8409273246449518d9f060a0e4c89884030772053c6c585ef1aca398c72a927d25564adc3cb84032732529c3ca87931d460b1c63f94c31a9231c4a018f569cab50cc72a93a5210e396c6848dd918764de41718df29e973d2c95592b725fa08d4116879707722bd43c98085060a2b840e3833920b23a542018efd03ba31448e48afd261e2ae48e59269050e432a7a5cf4b25f624248df90411ac64afc4f08ae11e7146fe57e91c916122c2c8df8d2d0d0642dc6b7915c9e974aaca3692b7029e1e5c6c585ef22fe1e4c04283051f7e367c9889399080631949ac8f4b073a3a3c91c8c7718fe0b8c67e8f4726f13d2e955927d256e41b43c587970772053c35e8d8b257e1e4c18291311e96398c19b83711d323d1c7a08dc31ed6500a7a2d2cf241238cc95b92fd0f2e529c2048a0b257e27846c08d5b23ea2b8462f92bd152242c477391e720da25f43c5879516ba3ebc8ec94111e8a362ca1e817f02f24e641c9911f18223594a369041256e4aac97e879722fe05fc3c98179072630446cf83052262100c20093991f7e51f40a78a9115ea2b847b68f9504ba46c474c930f281e2bf4163940a9f2b4adc955879702fe1e4c0bc8d9f28fa053c04283051f2a3dcc1f090e5254637cc9559041257e1e4c04292b3032e309c6844f6da4fa4adc95590410f2e45fc3c98085060a3db4072918f092e307c9eb8c6922263b84623916ca87b4b3c9048e3325fa4aac95b8797294e102450592bf13c236046ad91f515c2317c95e8a9121623b9c8f383b922fe1e4c0428305287a00c40728c07182638f2a1ed2cf241238cc97e92b715221e5ca5387950812282c95f89e11b02356c8fa8ae118be4af45ae8faf21623b9c8ec941123ce41b43c5897d287a4b3c955904124fa358c97e920921621e5c35e840914162bd495f89e122fe1e4c0428ae125f64bd45ff89091cee3ce478c899315fa11c49bb91c922ba2c2458591bf28024012a1ec3b915ea1e4ca1e92ab25fa410495b879715ea1e4c0428ae1038e39ec19c90831dfa472457e930f15725254648828b251550f66b28401080650f495592b70f2e1e4c2008d9f1b1617bc18291b3236a44f468c8d3d08e24de4341913f07c2411a89ed041256e46d48d9879724d244f4823543da61e2bf48e48ee51d3e420c9588e3c9a7f34fca1e4d6fa00a264c9bb5359a5fa4aac3cb8af515c21e4ca48930f15fa472474f8c51229a1e8a988d2ab25fa1e5c3c984031b3e2bd41828ae1161244fc8e483e1262137ce93e9209256e4bf496789a50f2e0ee40a7840914162bd495f89e113263d5c11c8c1f239637cc9ac4c11a55645fc3c98085060a00c4608918e9acb51b46b19041259e4bf43cb8af5257e27848bf8ae10f263efc20180fb121235946b7832120023b9476b930aa0db49f495b92ab029e1e5c35e92bf22fe1e4c0428305046205bc8368ec1006a4dbc1d692cb04ba) (ReplayFast.packedGroup 4 0x2bc8e08309074651bc9cc91511a1240ec8844d099a12494481d8f8aa4a3494491a8d74a3834adc95592bf1f061e24057824723824e6c33986bf285d482690492cf257e41044be912b1f9a35fca2d93c515be282c7c18b5f0f2a2a44858934b266e440497e934922be4c3c5fa94a2a6934b3c95f90b1278a2b7c5058b5f0f2a4bf49a4915ea5fb482493e92bf25fa2b7c7778f8315ea4d2c9ea93371f5e52ac8495041a57e4adc82092ab1b163e0c3ca823102720e940b78309273243b401a94532341444695591110f29516e6b19209256e4aac95f927d28b6242c35e890914163e0c3ca85ef1b16382c8d18c311b7e36148ce866f0cd619cc23b91c124e2489c70994070f1a49f46b192bf1a4e1e546d78fbb1b1a392c63c897d278d516e9048a0b28b6423482e878d257e49f435e87891bbe420463c8794a11b4afc7c1908ca8b746744c9945aa0bb4afc95b92ab2412282c3c5897d20ba1e346c4910724921afc35e8789015e091c9cd8d4f20c9492695f920920ba441c4be8d8914161e2c7c192492792471c4c99376a78b4f143cb508d8bde42329e2d3c50f121e34955946d257e44b4057879525f64d3c7df86730d7e38ca9e2d3c51d9538ce95f8f83285d4f1695b8795278a1e32765d2ab257e1af43ca8f8307463b2c9a78673285d)) (q (ReplayFast.packedGroup 1 0x10243cb52ab8f2e1e3495f92ab256e49f488893c51f061e542f78d8b24122db419683b923824afc93e8d630f2a48245b68dff0bde4e646d751c18f12) (ReplayFast.packedGroup 0 0x12ab257e51d493e52aba556))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000809000000040000000000008000000084024000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000809000000040000000000008000000084024000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000809000000040000000000008000000084024000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 74, 77, 86, 91, 123, 174, 204, 207, 215, 231, 234] 0x48000809000000040000000000008000000084024000020000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
