import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d639c718a3)) (.fork (leaf 0xe619c31823) (leaf 0x13d673282))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xd85a9248)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x19a2b44688b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10a60d418)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf15db256)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb956b236)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12363f272)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3ac728ad)) (.fork (leaf 0xda1ac2682d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe45c124e)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1622bc568ab)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x114e2226a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfe1ec3983b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xff5f73ec)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x120890)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x132e5e27c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 18 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 32 7 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21a433829) (leaf 0x1438d6))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xdedb624c)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x20238440861)) (.fork (leaf 0x16224447889) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10fe18268)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x87)) (.fork (leaf 0x1ee1dc39867) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x109145) (leaf 0xf95eb25a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x11e88c)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13c848)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xde19c2782f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe9dcc252)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb155b2b4)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11b62f26e)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xbe15c0f817)) (.fork (leaf 0x18622c41803) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1318b2)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd159b244)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x137e684ce)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 13 3 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 38 6 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2702e03c0400720d81a018) (leaf 0xdbdb035e)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xee19c2b847)) (.fork (leaf 0x15e27c4888f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10d613266)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x10ea1b)) (.fork (leaf 0x10a175) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf55e3258)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x11d80a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x126e46274)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3945686d)) (.fork (leaf 0xfe1bc35867) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xe6dc638a)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6a8d3)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x11762744c)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x15222414809)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1025fd3f8)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xcd593242)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x134e624c2)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 12, 60, 92] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 19 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 15 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0x144858))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x12789e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x17e2bc4f88f)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x111e1c436)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x6704e)) (.fork (leaf 0x1021e434859) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfc5f13e0)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x11f88e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13d8ca)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021c434851) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xeddd4254)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb5563234)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11f637270)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x15a29416825)) (.fork (leaf 0x11e23445883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x132834)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xd4da2246)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13ae6e280)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 27 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 39 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e63ac71863)) (.fork (leaf 0xde1a433863) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x12581a)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x20230440841)) (.fork (leaf 0x10e18d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1338b6)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xf21d439855) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12c8a8)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xbc5712e0)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x125643274)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1da1b42682d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xe5dc4250)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x17a2ec5a8b3)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13683c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x14620c11803)) (.fork (leaf 0x102a03) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x130830)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xcb58f240)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x133e604be)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe05b924c)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023e440879)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x110e1a432)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x5a034)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xfb5ef25c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc3d802fe)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12ce52278)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x108a0f) (leaf 0x148860))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12a824)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb355f2bc)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xea15422815) (leaf 0x1388c0)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15224444809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xda14426845) (leaf 0x106605262)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xd2d9e33a)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1408d0)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 13 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 35 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 0 7 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce38c53867)) (.fork (leaf 0xe21a433849) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xdcdb2362)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xea1cc2a853)) (.fork (leaf 0x10d18f) (leaf 0x2b5))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10e615266)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xfe1dc39867) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf75e725a)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xc05792f0)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x128e4a276)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de3ac7386f)) (.fork (leaf 0xde1ac2782f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xe7dc838e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ea3cc728e3)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13783e)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xda1341680d)) (.fork (leaf 0x2022043f841) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1035ff3fc)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xcf597242)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x136e664ca)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 26 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 20 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xe21b43584d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe35bf24e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be36c4f89b)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x113e2026a)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2102202402803004)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xa212423809) (leaf 0xfe5f525e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xc758730c)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x130e5a27a)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e61ec39853) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x10613f) (leaf 0x12b826)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11b806)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12163b272)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15626c45883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10960b414)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd65a5348)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13be70280)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 28 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 22 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 36 6 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 18 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 25 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e63ac718c3)) (.fork (leaf 0xe61ac31843) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xd95ab248)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xf61cc1d833)) (.fork (leaf 0x19a2b44680d) (leaf 0x15687c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10ae0e41a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x9611421803) (leaf 0xf25dd256)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xba56d236)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13a8c4)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xe21b42682d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x128820)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x17e2ec578ab)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11562326a)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x11620c05803)) (.fork (leaf 0xf61cc3583b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xffdf83ee)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xca58d240)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13365f4bc)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 18 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d21a433849) (leaf 0x145683286))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xdf5b736c)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xf61cc35863)) (.fork (leaf 0x14224446889) (leaf 0x63e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x110619430)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x4f01e)) (.fork (leaf 0xee19c2b837) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12e8ac)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc357f23c)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12be50278)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1de1bc3382f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xeadce252)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb255d2b8)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xea1742a845) (leaf 0x11c63126e)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xee15c1b817)) (.fork (leaf 0x18624c41803) (leaf 0x1528f4))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x105e04262)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd1d9c336)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1386694d0)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 38 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de39c71867)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x102139) (leaf 0xdc5b1360)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e27c4780f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10de14266)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xf21dc39857) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12d82a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xbf57723a)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13b8c6)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1e23bc758af)) (.fork (leaf 0xde1ac3382f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xe75c738c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c728e3)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11862926c)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x2022043f879) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd613425843) (leaf 0x102dfe3fa)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xce595242)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13666527e)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 4 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 38 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1d61ec3582b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe2dbe24e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x17e2dc4f897)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1358ba)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x73066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x168eca592))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xfcdf23e2)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xc6d8623e)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12fe5827a)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xee1cc29833) (leaf 0x149862))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xee5d53a8)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb6565234)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x139842)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0xee19c1b827)) (.fork (leaf 0x13623c45883) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x108e0a264)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd5da4246)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13b66f280)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 21 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 36 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 17 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 1 6 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 39 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d2394718a5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x142854))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xdb5af24a)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xbe15c27847)) (.fork (leaf 0x13e2444788b) (leaf 0x15787e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10ce12266)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023e47b8b9)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xf45e1258)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbd5732e4)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x125e44274)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da394668ad)) (.fork (leaf 0xe21bc3584f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe65c5388)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3946a8c5)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x116e2626c)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x12222408809)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x101dfc260)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x121812)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1346614c0)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239464869)) (.fork (leaf 0x1d61ec3686b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xe0dba24c)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023fc4087f)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11161b434)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x5d03a)) (.fork (leaf 0x1021e43a869) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xfbdf025c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xc4d82302)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12de54278)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021c437851) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xecdd2254)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb4561234)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11e635270)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19226444809) (leaf 0x1538f6))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x107607262)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x123896)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13a66d280)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 13 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 27 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 35 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 39 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1d21c434867) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xdd5b3364)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b23542c855)) (.fork (leaf 0x12223c46889) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x134838)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x85)) (.fork (leaf 0xee1cc33857) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xf85e925a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc157b2f4)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x129e4c276)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3ac5786f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14785e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1298a2)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ee3cc738e3)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11a62d26e)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xba1540e815)) (.fork (leaf 0x12622c41803) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x103e003fe)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x122894)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1376674cc)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 12 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1b43584d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe3dc024e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x17e2dc578a7)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11462126a)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2402803004003004)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd212423809) (leaf 0xfedf63ea)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc8589310)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13e84c)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf05d9256)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb8569236)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12263d272)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2444688b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x109e0c416)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x124898)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x141852)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 18 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d639c71863)) (.fork (leaf 0x1c61cc33863) (leaf 0x13de74282))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xd8daa248)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xee1cc1b833)) (.fork (leaf 0x19a2b44888d) (leaf 0x185703604))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10ae0e264)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xf1ddc256)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xb9d6c236)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x13a844)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1da1b43584d) (leaf 0x14585a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe45c1380)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x17a2ec568ab)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x114e22442)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xf61cc3585b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xffdf825e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc9d8c240)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13365f27c)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 18 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 22 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d239c72869)) (.fork (leaf 0x1d21e434867) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xdf5b724c)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xee1cc33863)) (.fork (leaf 0x1a224447889) (leaf 0x2bf))) (.fork (.fork (leaf 0xe214427849) (leaf 0x110619268)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x4e01c)) (.fork (leaf 0xee1cc2b837) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xae12423843) (leaf 0x12e82c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc2d7e23c)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13c8c8)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1de1bc3384f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xea5cd252)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb1d5c2b6)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x11be3026e)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x13e25c0f817)) (.fork (leaf 0x14624c41803) (leaf 0x152874))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x105603262)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd1d9c244)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x13866927e)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 0 4 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 38 7 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x398370680ce18823026) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0xdc5b124a)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xa213c2684b)) (.fork (leaf 0x15e27c4788b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10d613424)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x110a1f)) (.fork (leaf 0xf21dc39867) (leaf 0x160eba296))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf5de4258)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x11d88a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13b846)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xde1ac3384f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xe75c7250)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c6b8d3)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x117e2826c)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19222424809)) (.fork (leaf 0x2022043f87d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x102dfe260)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xcdd94242)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13f8ce)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 19 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de3ac7186b)) (.fork (leaf 0xf61ac2582b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xe25bd24e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3545a895)) (leaf 0x13625449883)) (.fork (.fork (leaf 0xae15429843) (leaf 0x13583a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x6a054)) (.fork (leaf 0x1021e434839) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xfcdf225c)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xc658523e)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12f65727a)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xea1cc31833) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee5d5254)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb5d64234)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11fe38270)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xde19c17827)) (.fork (leaf 0x13623445883) (leaf 0x154878))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1328b4)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd55a3246)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13ae6e4da)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 14 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 73 [74, 77, 65] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 36 3 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 1 5 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 31 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d2394718c5)) (.fork (leaf 0xde19c31847) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x12589a)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xba15426845)) (.fork (leaf 0x10f18d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10c611266)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee39c5b877)) (.fork (leaf 0xfa1d439855) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xf3de0258)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xbcd722e2)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x125643484)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xe21bc35867) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe65c5250)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x17e2ec5b8b3)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1368bc)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x18620c21803)) (.fork (leaf 0x1021f43a86d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1308b0)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xcbd9031e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13466127c)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 19 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 7 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f23a472869)) (.fork (leaf 0x102169) (leaf 0x145e84506))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xe05b9370)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023f44087d)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11161b268)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x5b036)) (.fork (leaf 0x106a0b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xfb5ef3dc)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xc4581300)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12d653278)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021c437869) (leaf 0x1488e0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12a8a4)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11a804)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11de34270)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15226444809) (leaf 0x153876))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x106e06262)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x123816)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x139e6c280)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 13 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(filled h 26 (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 35 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 39 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0xe21a433829) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xdd5b324a)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xee1cc2b853)) (.fork (leaf 0x11018f) (leaf 0x2b7))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10e615428)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x5)) (.fork (leaf 0xfe1dc39857) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf7de825a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xc0d7a2f2)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12964b276)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1de1bc3584f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x129822)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1de3ac738e3)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xb215422815) (leaf 0x1378be)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2022043c861) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x103e00260)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x122814)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13766727e)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 26 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23b4758cd)) (.fork (leaf 0xe21b43582d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe35bf37c)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x17a2d4568a5)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x113e2043e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x610a212422843084)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xfedf625e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xc7d8830e)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13165b27a)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3545a875)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x10813f) (leaf 0x12b8a6)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb7d68236)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x121e3c272)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15587a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x109e0c264)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x124818)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13be704de)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 28 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 22 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 36 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(pinD h 18 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 25 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe61ac31823) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xd9dac248)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1568fc))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x133836)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xa611421803) (leaf 0x12c828)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xbbd702de)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x124e42274)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfa1b42682d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1288a0)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1722dc5a8b3)) (leaf 0x1aa25449815)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x115623444)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x12620c09803)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1005f93f0)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xcad8e240)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x133e6027c)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 33 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 74 [73, 106, 10] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e23a472869)) (.fork (leaf 0x1d21a433829) (leaf 0x145683504))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xdfdb824c)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023c440871)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xc214427811) (leaf 0x110e1a268)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x5602c)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfadee25c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xc357f2fc)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12c651278)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xeb5cf252)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb2d5e2ba)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x138840)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x4207c0e81b)) (.fork (leaf 0x13224444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xba14426845) (leaf 0x105e04406)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xd259d338)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x140850)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee39c71867)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xdcdb224a)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xb215c2a853)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10de14426)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023fc7b8df)) (.fork (leaf 0xf21dc39837) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12d8aa)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xbfd782ee)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x128649276)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1de3ac738af)) (.fork (leaf 0xfe1bc3584f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xe7dc8250)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3ac728e3)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x118e2a26c)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xba1340e80d)) (.fork (leaf 0x2022043f861) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1035ff260)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xced96242)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x136e6627e)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xe2dbe37a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee35c5b897)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xae15429813) (leaf 0x11361f26a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x79072)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12f82e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xc758723e)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x13065927a)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf61cc29833) (leaf 0x159eac292))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xeedd63aa)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb6d66234)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1398c2)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x620bc1682b)) (.fork (leaf 0x15623c45883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10960b264)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd5da4346)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13b66f4dc)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 28 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 36 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 17 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 39 6 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea394718c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xdbdb024a)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xde19c27847)) (.fork (leaf 0x15e2444788b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10ce12422)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x108175) (leaf 0x14b866))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf4de2258)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbdd742e6)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x126645274)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1da3946686d)) (.fork (leaf 0xe21bc3384f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xe6dc6250)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c668cb)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x11762726c)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1322240c809)) (.fork (leaf 0x1021fc3d86f) (leaf 0x150870))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1025fd260)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x121892)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x134e6227c)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 19 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 3 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239454869)) (.fork (leaf 0xf61bc3584b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12781e)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3345688d)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xc214426811) (leaf 0x111e1c268)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x6604c)) (.fork (leaf 0x1021e43a859) (leaf 0x14d86a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfbdf03de)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x11f80e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x13d84a)) (leaf 0x1be36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021c436869) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xed5d3254)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb4d62234)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x11ee36270)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x14227c1081f)) (.fork (leaf 0x1922a444809) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x10760740c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xd45a1246)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13a66d4d8)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 27 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 24 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 39 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21a433849) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x12689c)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c2c857)) (.fork (leaf 0x14224447889) (leaf 0x2bb))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1348b8)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x7)) (.fork (leaf 0xee1cc33837) (leaf 0x14c868))) (.fork (.fork (leaf 0x107145) (leaf 0xf8dea25a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11e80c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12a64d276)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1478de))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe95cb252)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0xb0d5a2b2)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11ae2e26e)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14622c41803) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x131832)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd0d9a244)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x137e6827e)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(prev h 0 2 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 38 6 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1b43582d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe3dc037e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee39c5b8a7)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xe615429813) (leaf 0x114621440)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x640a813024043084)) (.fork (leaf 0xfe1ec3985b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xff5f725e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x120810)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x13e8cc)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14a864))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xf0dda256)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xb8d6a236)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x122e3e272)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1622bc1882f)) (.fork (leaf 0x19a2444688b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10a60d264)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd7da8248)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1418d2)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 18 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38ea771c8ab03fa23d40fc4e2b91661dc471587749dc3228c1e9807901c13b7e45183d300fa038276ec33f067a38ea76dc319063e38fa76ccd151a493a1e7438b809daf3a1c5bf4ed59d0e2df2769ce8716f53b467438b789cfb39f45494ecf9cfa2a42766ce7d151d3b2e73e8a8c9d9339f45454e6b9cd62a12763ce6b15053b167358a809d8739ac53f4ec19cd629f2737ce6f14cd3afe7378a649d7b39bc5314ebb9cde298275cce6f14bd3ade7368a049d6b39b45014eb39cda2802758ce6d13fd3abe73c89e29ce739cc4e94ead9ce6274273ace75138939a673a89c29cff26d473f8e69134d3aae73f89a29d53228428b4ea7913a141a752c89f02b13a8e44d81429d43227c04b4e9f913601fa74ec89f00a93a6e45280911d330fa40854e979162114c74ac2b306153a4e31a85ab0c013a462ce859f11853a3e027804b0dde1622746ce450a8a1d6429f4e8b821e2292744cb93172a0ad44584e8796ea39245bb4e858d361a7434f86a11c821d143a488c29d0722940858d430221399603c80749cbf20144038e3c9cc3157c04a88aa9cdf296c7238a5c9cd729e453d8e678b7a16fc45581571169398e53488f114d539c654a8a970306174c4534e7d950e393c5444e77945e03bc5184e819d0229045178a311cee3a0473d8e6d148239f44fa8a05142e3a045218a1f145139de50488ed141539f65188a2f13d6238c4f64e819d0239f47368a071cf627e473b89e91ce627647388e631cce39ac7378e611cbe348c69089689cbf397c4bb4e619cc22612737ce6f131d39ae735899c9ccf399c4d64e639cc626f2738ce71139539f67368e7b1cf239cc73a8a1b143a28245058a0513ea27dc4f589ed13ca274c4e28e7d1cd239944d289a7134226546f189929cfb26d44d789b1020639f2740ca1f145939fe73f89911c86264a73fce65132939f62c088a49cdb27ec72689fc9cf739e473b89e69cf339e473d8e6d1cd239944db89b9136226944d389a1132a37844c94e7b9cea271a73cce7313a939de73b8e751ce2272273bce7313ad39d64df8e4b138139ce4e68e45139d39c67318e6d1375398e7338e631355399e7358e67133539ae7378e6b131939be7378e711a42347c4b34e719cbe25d2737ce61130539b67318e691351398e7338e631331399e7358e67131539ae7358e6d1a3e34744b24e6d9cbe25ca735ce61130139a67318e65132d398e7338e631311399e7338e691a3a346c4b14e699cbe25c2733ce6112fd399673189871cca399c68c8d1712bd399e72f896c9ccb39844bd4e639cc6399468d8d1912c1399672f896e9cc725f4730c89f12f1397e44d896a9cbb0024496800a9cb70024495800a9cb30024494800a9caf0024493800a9cab0024490800a9ca70024484800a9ca3001446980069c9f001446880069c9b001446780069c97001446680069c93000446580029c8f000446480029c8b000446380029c87000446280029c83228444e88be9c7f227c44d88bc9c7b227445088ba9c77226c44f88b89c73225c0054e37911a002a71ac7e3001538ce3f0800a9c631f7c0054e2f8e32001a716c717000d38ae38a80069c531c4c0034e278e22001a712c70f000d388e37d80029c4317240034e1f8b8e001a70ec5c5000d386e2e180069c3317040034e178b4e000a70ac569000d384e2b380069c2315940034e0f8ac6001a706c561000d382e29e80029c1314ec0014e078a72000a702c5370005380e29a80029c0314cc0014dff8a62000a6fec52f000d37ee29680069bf314ac0034df78a52001a6fac527000d37ce29280069be3148c0034def8a42001a6f6c51f000d37ae28e80069bd313e40014de789ee000a6f2c4f50005378e27980029bc313c40014ddf800e13bc0024ddd800e13b40024ddb800e13ac0024dd9800e13a40024dd7800e139c0024dd5800613940004dd38006138c0004dd1800613840004dcf8006137c0004dcd800613740004dcb8012136c0054dc9801213640054dc78012135c0054dc5801213540054dc38012134c0054dc1899e00226dfc4cb001136f625980089b7712c40044db9895e00226dbc4ad001136d623880089b6711bc0044db188da00226d7c46b001136b61f980089b570b240024da9858e00126d3c2c50009369616180049b470b040024da1857e00126cfc2bd0009367615d80049b370ae40024d99856e00126cbc28f0001365614680009b270a2c0004d91851200026c7c2870001363614280009b170a0c0004d8984fe00226c3c27d001136160b680049b0705ac0024d8182d200126bfc167000935f60b280049af7058c0024d7982c200126bbc13d000135d609d80009ae704e40004d71826e00026b7c0b3000935b605880049ad702bc0024d69815a00126b3c0ab0009359605480049ac7029c0024d61814a00126afc0a30009357605080049ab701cc0004d5980e200026abc06f0001355603680009aa701ac0004d5180d200026a7c0650009353603180049a9701840024d4980be00126a3c05d0009351602d80049a8701640024d41804e000269fc025000134f60028023000d34ee0028021000d34e6002801f000d34de002801d000d34d6002801b000d34ce0028019000d34c60008017000534be0008015000534b60008013000534ae0008011000534a6000800f0005349e000800d0005) (ReplayFast.packedGroup 6 0x134282dc419083e23027f4c8a70ba2211c2ff4e73807a00ec4578505114d3af675e8e73149e29445238a45143e228c09088a5145e28d45118fe9208b28242bb8a0a9ce739cc51790451146287c5118fe9141202fc505505984ca091a7b6cc311eda30ca82bc8ad0d72251435e5055833e229a829c2dd05c638ea828c8b5094a22d40aa8e78a09f1ecc4a787b8a09b2b2431e8acaa097044445250498f3a1e8c4614fe59fca26ca739ce7314713f667ec8ce8a08f3f6467350459ce628ea7eacfd513bd3f367e689eea08722ac04882731fa5410639b88aea0773314663903b08c622d281fc45d089e230281ec8b3078a0f2445787070ef140ee6628859198d40e65f3832117d140de58e86a3163d40d66188791186540ce58e86a5163d40c645782f51b420bda817c72b05be1ed2816c64703aa3904815ce511c7d40a65ad8ff516b1409e5958b2d163a2c7c5888907161140963cf88c2a0471a34455502185f222ba80fc8a301c2239c06f501d8dce1ada80dce490666389280cc5750d6d405e22d88b0a02b0acc20b501382aa1052808c8af05fa235c17c500f915612940448fd2a01b03442638246a017054c37088aaa01322c416783e51f59401e3c6878911853c1678288b6a00b152c801c8a301d2235c0725001915602442528fd29fff11640bb84369ffb1c947fdc5010e693fe62eb85dd1c793fde44885089feb1bac456826904e222ac37a88a49fe722b41268f5e9fe322b4126823d1fdf079c0f28e3a9fdb15742c44feb8b7618aa73fc5151cef0c444584e6d8bd617b471e4e7b882222d273cc4611f553a0672184fa9d6b179c2f08e3c9d6f1d643aa8e3c9cdf229474588e1022939ae1ce8399118139f65f3832d17d1398e3db89510f653f9e7f38e631cfa39ac75f8a771cde3adc75a8e811cf239ec7368a57148a29645048a1f1cee282452289db01a6228a73bc9e313ee39dc5058a09148e29144f589ed01da15fc4524e77940a27cc5018a19145239dc51e4eb59d6a284c50f8a269d6f287c75b8a29147e3a0452c4e639ce22a827f3cab515663f9c5518e6315493f9e75f8a731d8e3b3c73ace71153d3afe75f8e751ce628fc7f38eb7145539d652a8e73147228bc5188a53148e23bc5224e739fce287c5134fe99d66283a7f3ceb31d6a2852759ceb31fce3fa47398e751fca39fa7f4cfd513c13f9e7e689f09fcb3f9445289b10a2a26ba7f2c9af1ef626c27f1cb671ca62da27f0cba11ca22e8a7efcbaf0e562ec27eecc5d1e7e317a7edcfdb197a213c65d4fdb915e3f6c65d885119793f6e4538cbb089232f27eccce51f3e338a757cd051cb6341a7ebcd0d1cba343a75bceb514323adc7e68e7b13e93ad675a8fd71faa3aba7ebcfcd13e53f564ed88a913ba3c444514e71952a39c445685ef152d3f4e0f988aa9fa316c433e4fcf915616ec37086949f9b27ac73089ec9c4b0ab416e82909c4f389c71288129f973e7c43184849f931a0c4544fc78b621a0a7e2ce671cc21a2c0f94fc3993e10746504fc18ede22ca7dfc67b11513ef60eb88c09c3318ac70c862e9f7722ac0fd81f3011238fc103820111813ee60448e3e9f6f2c7458f86b111513ed66188c331eb21e944594fb383fa22aa7d8c481116d3ebe45285750dce16227d6c8b11db638fc0228f1e9b3b0e2c6ce83909f570acc2064fa98fe61fd471e4fa78bfa229a7d2c8b107d23e8e025830a9f43394441684289f3f21e44544f9d8d921b3445188a70072038a7cdc15303e53e6606080c51c753e5e20384051c753e5621d843f11813e4e4588f3f06293e463a1874b1c813e3e4598775129a1dda706c8a50b1a38342c44f8d9db60bda7c5c77111653e2664f882319413e1e3d087a71c813e1632088c29f0722b41358f8182e63c2a7bfc2b311613df620b88f308213dee02988b09ef30aac1d5838c9eef2c741078b1e9eeb194c32888c29ee700ac4514f718e3a38f27b7cceb095233b27b6c79b0f2e39027b5c8010ffe38f27b4c30f11613d9e5678ae49ecb044c4524f63915a17343604f618ef222ca7afc23d11593d766678e5719a13d6e480823c9eb330c41d08c329eaf04544524f559c821c043bc4f53914a237c0874e61812639844524f51981630727a7cc691caa31aa7a1ccef1e853d36452826b021d3d2e1fb847a9e9324642414f478d2e22aa7a2c8b108b20c3a797cf2f19f13d0e7978cf69e83207440d88c29e7f0fac4584f3d8e421cd279dc58f1262164279cc8ab03d222a434e86969e6f22c422983109e5b22247964f35813a3cce234815c9e6318dc31d88c29e5f33cc72c8cf49e5b16ec3464f2b8c5625043164f29914e17ec4a085f89e4f2c741028b1e9e4b08fc4564efd9dfa22ca791c23b11593c8637386ba9e3f22c478d890f061d3c7639088389e370c4c4584f199cb212d278bc24511593c5623f88b69e270b4c1668e3a9e2301f42a588b29df30b6477c4f0f914e140c31c86029e1b05542064f0b848a241411f4f09873e0e6c71f4f0787ee3c1624f847a9e071f4c3eb88c29df71e2c77d4f018f8e1f044614eff86920d2c71d4efd9c561dd477dc78f1c813be616a8e3a9def22ac24f808b03e53bd676f88b29de7127c25086929de3046408d8e3e9ddf22ac251808f03e53bb643d886f09053bae251847a9dd31d3c3a98e3c9dcf11ec772c3450686)) (q (ReplayFast.packedGroup 6 0x2bdc5864ecd95ee2c4a75cceb915c939c67388ac0a28f2aa456050299ce22aea8a6caa91575452e8a5914d1825452e744914b18093a26744902917dd3a267ef8e8917b13f7e7ef91471d9a3b445c54fdf9fbe2f128a3d1471da645245a85147a28a451c59d5145a28645145925143a27e450c587513fa27e450457c513f9d7244fc5734eb99d823ae45684ec19ce23b0455e4e659c8a34b476e8e649ce33b247388aaaa32b34a46938e4300963c4c01451939c8a030403c81db00e940b631f81cd2059396e3698e5b0f9e214c43a8894a323224c28d518f87e20a828c6c3f1013d462e234829ea31311a40a2518788d2015a7ecc4ab01353abe264842a9fb7132410a4fcd8992020275fcebf146a3f347ed8a4c9d933afc7648eaf146d3d767ae8fd8a29f453c7ec51539eba454a8c2d14f22a5460e64e8caca303326c656517f993a32aa8becc9b195545ee63e8c8ca2f331f46455177989a39a28bacc2f188145ce6168c40a2e330bc61f516f985a30fa8b6cc0b183d45ae5f18bf8a2d32f945fc516797ca2fea8b2cebb179d3a1e5a28e86a2c72d1c743516196362cba8afcb19165d457658d8b30a2b72bb4581515995de2c127f3cfe715b93ace7f38ada9d7f3afc7598a109d7f28345124ed999fa3b6275eccfb1db13b1e67e8d009d9f33ec6805157a2ae2b1273ad15715853f9e8ab8fe7158d3b2e7658aaca2af455c73a8ecf1d8e3af475f8a74a2af3b2c55851559d962aba76cccff1db13cbe6788f2e9fb333847ec515399be3f62823ccdd208d454666d90469ebb32e47ae514f996e3d727f2ccb51fc93f766598fe49d5732c47554e6998b639a2756cc591d593d3e62b8f4f1fba318a7a7cf4f18dd4536600914b97d640a65ea8e899fbe2f0275dcb911d753b0e5c78ec29d8b2e347624fe197123b327efced11fbe3f845c38e89172d3f867f08ba49fbf3f7c5d94e8796ae3a1a76bcb551dad3b565a98ed49fc72d3c7694ed1a2923b447f18b4d20522d727f1cfe316d5452659b914796424516585914395ea4506571913f959a3ae655c8ec19ce22a9a764ca4b1f9939c67ed8e711d923b045368a491d7139c67388a989fb728cc757ca0d14413ac64d08eb09faf267c7584ed99db23f5c7578d0a9faf3f5c6894ed99db23f6c7578d089fb73f5c6884f5d9eba33347ed8cc29ebb3d7466b4fe59fca332c7ed8cc09fcb3d7466a4eab9d5633247ed8cbe9d573d746694e699cd23f746334e699e9e31ca756cead1fba3192756cf4f18e13f567ea8fdd18c13f567a78c6c9d773aec7ea8e89173d3f567f08bac9d773f7c5dd4ec39d863aec7448b9c9d773f845d54ec39fbe2ee2762cec51d863a245cd4ec39fc22ea2762cfdf176d3b367668ec51d122e62762cfe1174d3b367ef8bb49d0f3a1c766902916c93b367f18b729daf3b5c766902916c53b367f18b709dab3b54766902916c13b367f18b6e9da73b4c766902916bd3b367f18b6c9d973b2c7668ebd14e23b12765ce7115393f367e68ecb1d863aec5374fcd9ce22a6a758ceb11f9a3f547568e691d563f9289ec5b5115144ee1fe87ef116944e66298c51227231441ea8c52a2731f244594f858f1a1e247c28efa9dcf22dc24e8ee6a04b30c46198fb5204944de45681811fe540f61e1903ca26b39142a1853ea26739142a3853ea26322b43739018a25f22d424e90149c4b3924712512d9c8a02dc0458074a257229c42085b30c0144a680c88ac9eff215c45a885d1efe105a893ce4500f20cdc03a51259c8e061c0a8813e9e73077479c4e939d26229a891cff504ed448645b83471dd53c1e78388b6a23f18fc0e68a47148a166c816812b114544761c889110725446e2bc86631d1944666b48d5d071d445e6af8d6d071d44561ca88e1071d444e3da89390f7944464568f5f11f60902887c8a90d0a24cc341510d916e1214482847e9ea73d4c7b2510b9c9a02d2884c483116d441e23d88b6a20b121445b5103881a22d2880c695115543fe34888aaa1fb1a0445450fb8cfe22a287cc693115543de34788aa9ca7394c37c50f58c06229a879ce5710c143c672c888ea1df394438d50ed9cb61332875c0e5114543a635e88aca1cf1ae445650e59c9a15aa871c777116543863b988b29d4b399c7524ea19cc23a8286fce49052143763ba88b2a1b739543f250d98e7a22ba86bc73b115d4356723813ea1a70dc445950d19caa0fd2867c3731165433672785caa197391403a50c981be228a863c0e91145431607088a2a187038c45150c181ce228a85fc2f5115d42f67218028a1770bcc45750b99ca20b2a85bc40f116942d620b88b4a167105445a50b1882622d2857ce4f02dd42b60d288a6a157068445350a99c96019a853c19d114d42960d188a6a14707dc45550a183f222aa84fc1f5115542767298280a13707ec4555099861a22c284bc2fd115d425617d88aea1270bdc45750918bfe229a847c601114d423639988aea11717ec45350898e6a22ba843ce5b1129421639c88aea1070c544585081861622c272ece5d113141fe35f88aca0fb19f4454507b90d622da83cc10d114941de08588a4a0eb11f445b5073848222b2838c24311593c2e78588aca0df163c452506d9c8a14fa835c593114941a62c488a4a0cf164445250658b162292831c58d1149418635d88aca0bf1adc456505d9cba) (ReplayFast.packedGroup 6 0x4c0486888c0a63f229c126818120a94c7637385e50d854c6e86088d521d54c661d283ad11814c5e457831f006a4252788cf1111514c5633888aaa62722b40bd8ff2a13f22ac2528155213d4c463738632a61f098c838530d994e32a47c48c9119294c2e64f92c719414c264568265017641ca983cc9f1942209c4158f02a60b498492f8ec1209a3d9a981d09326030c6c18e88c0a5ff3b6c1549082a5fb1c8c97dc7c50f693a0628684fd1d014be65e988b117ea2fdc97bd03917b62ef45e352f597e22fcc81c8bbd232d4bce79791511e864b92978d0f7128e408a977c4c720bd3ac6371866f1d614bb632f88a89fcf208c21388b49d1f3a3c85e52e39e7e4202975c6c911513ace92f8eb325d62adc97492e31fcd4bae73a8fe6a5d34a0455152e7a3d231d292fca69227a29aa81dd03b116149867eb88a2a487490c93088aea273228c89c925f115d4b966818ed8a5c73b2c8ab52e18ade155c8364d5d9abe357487552df817605fc95552dd83024b6e2298436a5b315cc28991eaa5af413455252d5916a0acc969c45322054b46129925520f94b3e0bf9064a59b22cc2a487a71f814b2e1a9834f21894b260208f73217939e673c88b4a58f20bc4168e40a58b119422a8838a5870f341eb88c0a22f22942b7855720d53e0e45680bb1f05446688c9117218d4b06730855d071d4afe71e8eb525754af679f87d907294aee2b985131d014ae6155839b22294ade5238121148938be457870321b238bc40952b587860f02959ce011bc638f2958c0cb01921ed2957c2b307c20e52956c56f0ae638f27f4c8a70c7217447f452ab80964192954c36906ca43aa953c36706de43aa832c02d217937be6f78df920c94a968d983c30f754a8e6f18de120d137b68378ded20d14a8622a8436a3cb22a434e91e49e53229c42685b11e514a7e15790dea53b00c485e52458106491294dc5990b2e230a94cc8ad049a060479252978c6a16dc3195239980e306c6149238a1af435c86c5295864a38fa949c8a70c6a16ac749892f21e94a4631a8e40a51f22a434f854921f94a3645486d10d36443a87ec8a921f624ec87e4eb18aae408a75fca1f1d7d4956126925511513f5e7eb8e731d614a2e5f89289978e2f6a943cac90c9e2b2a6a3d0eb218a445c6a38e3ea50b327c4178ca0a50743ac6a390c4a5032b240e38acaa4ff30c41d88c32a4fb1294159838b123e0e5a93dc8b51cf6243c85952799906325293bd23d212149d65648647159549ce5798afaa4e3046c452526f963a1a9c58f4f8798623e1c619526d9ec2384c7c5526b85c20b6c71d526983b2076c71d526784be3c92932c0852215498e564863f159549865c187091709497e62891b918a5497658e86ad163d496e128824b118148e68ba91b122ee31248bc8ead24714966730838aa4931a6c924524fa49e22d286bc92f21ad495e2d78821102549562d888a69f8f093445382531f8e22a2929cf11218949465238a45025604c471f524f85623df270ece1d1f91492e92588a4a49b09b422f905ca49709ac83b52498d42230a923cc291875491603b90caa4872e0c9028b84a3ab01348ea52419be637ac832523fa11637d48474fe99fd248f649d8fa6a477215c7f55239a2fa31ec9199237990e48d664b8ca6a46746147ee8f2f22a23b3c7a18ebc9f073e0c456523190b639727c1c24d1f0548be0ee88ab243a24dc905522d8d3e3902915c26d118148a617082db1fdd489e57d8b10a44b151483652238a921dea910c8ad1e4623e4839521f89fe3a0290ec8ab0b6e1a74880521b9c42386c8805219915e20fc90bc7071eab42246fb90d89dfb22cc77e8efb0a923d52905c1dd241622aa90ac8b30e0e21dc7c552138ab241b2908c44d086d483e2e885e91fe6229a906c8ad04960974785520b8b6e3ce2904c8a501a2099483b4e299c8238bc71488129c2341f47088fc8a40f030c0638e3aa40b1c2c14d88b2a40722bc2208039217d480671e91f31d0147fe2d7882f102547f60ee91dca3f71b248fcc5cd0d8547de4539031238642aa8fac13502662302874d05f128643a28f9c5e30bbe38f28f8c17d1c7547be1f180bd078147b62ec85d51c7947ae2808e80a3d3202445b91e78806200c45a4e159166151443b91ae9c1f383c70a906ea35f22cc38391aea3cb16bc87d51e38fd61fb471e51e18d92176c36151df9e8e24fc87c51dd819247028edc81f104239028ecc54d22693ece455909b11ca3eca8ebc29721bd475601680c702ea42f26b9c2b121bd35d66ba8d73220d474e87386c303ba1b8c45551d1916e128c88391cf83c6078471d51cd82e605e482f51cb849a096487451c9829e43528e3c40107fe38ea8e2d0a711ee41528e1c1bf038638fa8e0c263049a05cc1234f7d9efa22d28dfc7f1116d46f6017818f217946ee2b6906ca3730f643e888b2a36f1fe43fd8e3ca36b1ca43d951b3a3661f241ea88b2a3671f3445751b1987630f47ac8c25181a30528d7c8b30f8a3e2a8d6c8ad0b9a1b2483f51ab915a178c2bd905ea353228c86388dd2185469e45a84a502a6440a8d2c07b21d5468e6408c929fab31dc62a8fd4a34330d4622514ba296309a8cfcc11184d46766088c22a3372fb460151999fbe2f5a8cbcbc317ad3f865e18bdc9fc73f8c7f0514196462ce28a4cb23167d3b4e89f8b0c9da3))) (q (q (ReplayFast.packedGroup 6 0x327c6508fc327613c8e79188aca59f031496754338cb615042a7906c9d633ac445550e9a1d222b2a18d20511360a7274fcf111d3d451e8aa9146a85f3fd43718f0aa34b4694451540f8cb6503a771cee311554bc697888aaa85b1ca43938e3ca85721bc83d5429910241eaa13c3f907f638ea865c0cd2195509638388770ef5508e1fb88b4a8431c1c457541f87f24a7aa0ecc491d59506e0c59419809a42f2a0bc8a3005e4302a0ad1c7253d3b8e1328ee2a82721d48435411a18223a486453db91524f6c83e52d191521b542d893db25a1503e2a293c6a81b0f941e0540b819a033c71d5355a6aa228aa04d17722f1501e0258ee4a80b22b437087290bca4ff2a01c721115d50068cd93ffa7de3f544604f579d824cdc7b39281156d4fc663f8c17185630ec62493f0a097229482588db1ead3d3e61b9333a666311c7a753f19d5a4cc4643930d26663d3c9f88c46a7fb4fe482f53fb904e3282817c2d127a240ba7a6c8a500a23d32948c63925214fe6337866d1c794fde63f88b117a64be481c8bdb18122fc460c8c071852305461d8c25189230dc7568c4726623d3c643933326194fd669d8d3924a2228a986cc7f190632648c191851e5e4b947a19151261a3f729f9c871210d4fc661b919f066a30327eacbe71faa2fa29f7cbe917ce0ca44584fd5865622c28d0d1a11fa94fae3ad93eaa7db398c9f5c33511654fa63938e6ca7cf0cd44594f718e463dc29f2c8b720ea246c88453e38af615e47b550a5914e42b446c90a4a7c343e449e90fea7bf4f2471e87270f654f760bd817f1c754c6e98d88a2a7b7251c7df53d99b4e38fa9ebc8ab160e40dc9eacb11164d4cd64518a1f26694f4e8b28b4122d63b5c7a88ec322de2f2c8bb8bdf22f22fd48be8c09230a30647978c2925ca30ec7a18c4922a23ab491bcfdd266248da919cc9724654f463e288aea79f3ddc79388c0a4cb3bc49324d9fa206367c85953cd91521a7487e53cb90aa216c8034f2d9e5a22aa9e4c75d0ec238f29e3c7610ab641b2819cb1d163e40cc35488c2a78b0cf49e1c297059a4a7a9e0c8a3017603fc8d453bf8326349c16c802f27654ef601790bea777047408f905b1de14ede2ba93b6a04f2cb48138b0716214ee645882d11d2d3c8e83888e91e454ede3af87d9209d4ed64588e77121a3da279dcf3b11494bee3ab92faa76738ec7cc90bca763108c46053af915612947cd53ad819a4e8a790cf2111594eae58e9325163d4ea6453824d2155408645790211216424a9d3cd491a9a43229d2c1cf03a623029d1c08d21954e8605b80b91c754e7e1e788c0a73b312464b8ead27374cc46435399856644529cbc6cb1096421a9cac15324f54e4e45a845522054e46212882311694e3e2bd85791c7941e683b88e720f14df6456857b26f94e3689e8812a7170e44486838ea40b481438488aea71336841938e3ea6fb37446e6937d11594e1e3719022a70b01447a25383808a3d4a788cf1111454e069638e4b1c7d4d869b088aca6ff011471f537d8d9247b4873537b9f261ee29bcce4b075638fa9bbcedb21054dd601c90549f1b22bc1688f8ca6e70544881536b916a051c86a8d811cf549c62be927126d54dc6455909b11be428a9b7c0451d154db645783d324054dae451803507a643029b4c8ad0cca1b2482b53659fea1b849b288aaa6cf1734790535fa6be22b29b2c0911fa54d8e2e6908ea6c31b848d552718aea49c4451535f8dc246b29aec6c90d9a42aa9adc14702fa43529acce8b1abe41da9abd34f1d06367471f5355817e15dc4525353915e00e422290be9c5b43647aa8e2ca6a322bc383883f21b24864716ce2d1c81484e2b79212a5db4bb40ef88aaa69f229408c808720954d368628d6521854d2e45b81dd1dd54ad619880c907c24ad29a4cac9159607340ea8e3ea68f0fa4048838a9afb41546be90aaa68b2294831893520cd4d0e4578299212d4d0673385bb1cf54cfe08e811f118148e619982b123ad4b9e6d58e3e9d73229c2d8884121153b2637391faa66b3afc99a92b7145d3f5e45790bb122a4252765d1b31e7e0ee43de5233994e3f748a84f218aea3c82727ce4f1c8140ee81d8c9923064c34919525fa4be228c8228ab71d962afc7eb8a1f15a62b545648acb229a447c7645029a4be2adc4518fd7143e40a47b392d71d7144e681d913925ce2fdc6048bf124713f7e81d9232a29f40ec8a75177a27245da7ead2e722723f52755d03b1d553d3e89c8f4ea2ab497c8aa4fe3a4863f8a930d25f248649847ef8bdc9d8b490c7625145a4be49848a28b3e9d87490c7615165a486459273ad25f1ce94cf692f8eca9ce3498492f8e70a2af497c8ab5199a4c2497c92191989da7497c9308ed2a287497c93091429d13498492f92431d12300a99dd26124be40a299cd26124be451459c5337a4be498475c4ec1a4be49847605335a4be49847644ebfa4be498475f513fa4be498489f8b12a2b73acc8ad51599d6645628a5d25f248649848a55185a07646127aed03b1eb9454e81d91529fcb40ec7f24fdda0763f728bdd2e722f545e697391789d5b44e47564e69a272313c7345333a5ce31e2998d2e718f54cbe0a990d4a65b0ac41c5532b830e062c71d501da03a22b2994c191032638ea993d02715e22bea992c6af0d5a3902991cf3f0fb222c4159838aa643) (ReplayFast.packedGroup 6 0x1b8c32b91e09adb35b46a693d89faf0f9c82e4dbf8f8a4bec88993eb220d369e2818e40a62b542405d88a526aa129498a88ab0dc647844545509aa1208d410e8239044e08bc06080c501aa035c3f88da69cf70fec1fc8f98a933360c6c090ac9ef31c1ca694da7914e35b46d688b7238e441c8848ee706f60dd448b93eb06ee0de47cf8db92a16369c45991af0e0e1f147b0926d1ef238fc6a590ab215a213c89e8d71271a52649c08e7a9b4f22bc6d388a7025a352c8558dbf088a230482e845d1161369e71f8dab1b46369c7eb909521761cac22485e51efe20e2a85c14702824352a84c49d0fe222da98ac49d094a4c5445b4f6f9ede542445a8ceb111633b27b7cf6f1155542667584a719d945667018aeb22b1541e58b9026a70b4e144584e1d9c423872a82c6a3041a22aa701cadf25da2b82993c8ab16122c549934e0b9c16380c87051b9a37222baa81c2ad1c7554069cd8c96a9ff3c047b053bd87a64ef2a77c8a90ce653baa76caf129d947c60c291f0a9fb45047f15193811e0cdc8c954fb9af636147d954f9a33a4682a7bc39311ca0e52a7ac7d90f0e41a2a79cb1d04122c7aa78c20d29df2bc458f94ed95f64f52a75c8a300f60f4c98d54e984ca060412680bb098a091aa73d4e3114a28c495b8ec0a087128c82154e5a66a538e50493551415518e57e8b11293d4bb69769463115953863e28eb722255236048948ca9bf51145ef54dd8e3e1c9471e54db811e0e2aa6cc3550729535e33086631c7953564598fc112a24382a69c8b30f8a3d8296cc72325b1534699f91f520c54dce45a91c705664dcaa67d1c722495336092832f21a1393e1d587a11c9d532e451811b296953266a694b4a98f0acc2529346a23b0e7c043911ca98b0244a6154019daa2c9c59e52e5a4923d1a7aed46f17e6301c60a91b1184a50749cd8c97194e3f747ae8f2f25ca3d0c8238eab194632546419333186e30e4618919d075e5002a61c38b122e0e32a60cf0925720e440438e3e9d773f8475d4ed5a2ae3b527f1d1571fc53b5e8ab8ed6a2c7455c8b14e87a2ae3a1a8ccd15723313a268ab8e88a97f22cc71f8f090532433aa5ed3af03b222aa727ce4f1c7d51e64279479115d52ee2f286e70c5d52e615190dea96f22d4159912f1af6440a876c48b21d952d64518033235152ce19c875b1165356e79f92bd1ac64f629e9d1571602458458a8e8724e64f4a6abcd571ab60e2a6b1c3951ac60e2aa58cbe125f152be4528051249552b660a8c2b22ea50248be91851e5e4b947a191511fba329c64b939b283a30ec8d894aba06a3082939cb2b204e40dc93954a9914a014473754a7a7223f9c71f5325a64a22a2a4cc9552931529645586e127f238f42dc8f46a9472b2432a8acaa9434974454549f96522bc4768549d98fe320aa4dd49710254e067f39380a9331d9c3b28812a92f110c42788aea92b195c9af4e7d97ce2fa473e9294a02f18cc3188f7b202e420287ad0f5125e423aa49c6c70d9e230a713cefb1c824b1c3828e2721dd461e3328ec8a7034e449c04e9d9d3a461c04e5491915609948508d791fa54b4e45a92d308a6523e6bd90b49fd7144c7f5548d84ca3f4a969d2d311694e4e45a81552725522e042904aa8931ca4a2451358aa244d2a44c8b12106236c73b54878d8a1b6483f54858cd219ac71e548397ce3e445f454818b561a7431a90cca8ff22c42308051210151f61ed939ea8f71c8497d4f0d9e1a22d2a24c57328913c362308f0ca8f3112442088a6a8ef02441f1838aa8eb1fc445b547382fe4652968c24d114e21dc9685157969638a45a4517ba2f6455ca388abea2af455c56b547195922b2c47f8ab6a8df2ffc5fe83390eb622caa36c5b10e0e51ae4aa88129bf337e47204e178b3616847204e079c0e385c71e5469854a437a786c8b5093e3c32a33c1852555519645183d30072407aa31c667115151862b685711c79517e458805107ca4202a2ec1c503822302a2dcd2d1a5222d48e3849f02a639eaa2ccad3209a515e5529147114e2b4c56a9281156e4532a2ac8ad019209347adc8ad1eb63c9286ec8b30f924372a29c8851cb95146999944f986e30e481a8c212339513645386350b5a423a7bdc5151ef62292a25c3390eae22ca7f5c6ef1fd551263af87d90f653aee5f89039116141c64568f5f11d641c28aec6e320bd479e45a849d23ce39e28b0d16122ba2c7458f8b151612241c5834ec5898a3e5c883533183ba4c22822c8a5145e411475f50679bf637c48335177a2ee4cc2734ce69266145e673491789dab3b547624e759cea2b5a8bdd15715b14cc6998917aa4874cc46444ec39d86490c75d8bd0a88f3b0c5e654459d862f2a756cc4b1d5940967ac88b31f0e19143209024a887510442b88b4a883118c4584e299c5209644514e29914e1b544544dfd9152229c2d888511c22423c7e48dfd1c3e38a2a0acd2f282950fe6ea8fa8a4cb34ec932543d9146046c9d090c0a45f4bb491752138e9a1514909535b82824d6a96cc5cf25b14956126825324aa423a955c0b9255550ee42b88b511620acc2319102a873093412992552115483e2f2920ea3fb131c8fe51bb8cc615148dd51bd85b246f27fecffd115d404e45a849f202539966938e64a86f3e7c246541f85ba507a9e2c3ff278948e616a83f9247150d63b09212a763)) (q (ReplayFast.packedGroup 6 0x38ea988c02f2329524e1a083c501920f0283cc09120f138de7fa905e9d631f1439087bea03751848cd50339c7a4dd62ac91baa3371b9c80e894920c146668cc8e892336516681c8bbca0171f9c45a4d8fa32e466a843c6d3210d427632c865b1c79359e83c88a49fa322a443b8fd0a02f2c74a828b1e9cf71ba472e548da91a22aaa26c8a70ba22104a264eeb86823baa892c6ab11853f063838fc0a7731b84361547b915a176c87353dba7b622a26fcd33f1cdd4f6e43b85b127b5445e723942ca05f4bb40ee90e69f8b2adc7e2528b97a622c44578bbf20724a2a899c8b7093a35cc8eccfef220d3f1699d8fc4a7f3541471f500fa4fe38fc61883ab18653f167b392d71c054bd65e988b117922f6c97a52618fba39729bccc31186649fc9bc8f869eaf1bfc7c5503b8c7e191c7204dbf963a2c9a7b9cf731b7d4f4e8cc919aa4cf22b41249266a66b3d646064f5d9dca38928a8d1511e853dbe7b78f5ca9c7538c99a54ad9ede52b2a37d46f1ede4f4aa4ecf6f2486527481d4e039c06538c7ab53f19ede4fc2986cf6f261944e6a378f6f227140a6a718e0320514c1670194e326093f7e7b78fdea33751bc8cd51579c06538c8ab9260a28b538c7019144a2db51bc8b64f51a8de3d42738d4e31ce14666a718e0323313b4ea718e031da5450ea718e0322854ceea71933aa673538c7019338a66f538c70193369d83538c7604ebfa9c63afa7b3ce031ecd44fe70194e3227d456e701915a9d67380c7598aed1609452ea378e0329c6455c8a54f2f9ede3cba7a1cf6f1e855106a378c069c33380c5754fb39c062ba26bfd46f181136fe01f90bca96722dc882890320e948b634e922ca3bb00c48ca5203915e0f149014e899c0651bca718bd31d114bce7b7915325e549a693491dca08b529c72692c6a8a33dbc63f919f187a50749cd9451261954260649355046a087411c8227045e02ec0629509116247a482287f10e560acc45288b71dce4f9424e8e471f3e441c39087290e4e50b4a598335115e22cc6df90d51afe3ecc1598e191ef652cca2084610a223f148078557237622a27e2c5e50dce52cc1598fc529660acc76d8f1b1e7e0e043dc93af23664fe42ab91d92266432401c8035205e229a7e2cedb0c623c6c79f83810f724ebc9fc934123b24b849638769271938663f391029f673ecca2084610dce1794a5d8e190c563f1488b8705271a20b49a05117914a4fe488b91d91bf13f164558fc528f53ece3f39102a71b255c9c64d7fa1aa542c6bf88a9114e54347d9502f9c7e39449484dbf914a054c4558557237622a2a8acb2915e63b42822d1e911620acca8480bb114a032406280c1045e089c11c821d046a4d5482284530fe222dc77393e52a2a127445991071cc636fca598f3f115e1ed481793b923664b6c8928f931ef6110421e843906360bbc18c88a72192176c3738e7b1fae215ca1d8f7f26d64dcc7338db71c7e405c4608d67213939ee3f392d526e639ea84ec63d2139449679f8f931a8a3a5a822d1e91162542405d9045145e229406280c9045e089c11c821d046a4d5489287f11dcd44968928d711b1d449670194e31ede51bc7238caf148a45548bd8aeb22b2310c89290d5265e2adc733900b028e22ac58385e5157e51645748b0122c22c54939916326ea20e43f387f10fe6510442a885b192222dc66c93e517a612748978db7220e3f5ca59891927da31fc3da88b3181a40a479f87d50fb246cc3e287c715fa30844578bbf20662c4481c9165164e45ac5a18f511dae51145ef8bf51812306461491732812406c2f288ab1ce600e495d92bf114e4fe47588557263a3d1c71b9492a0374324788901b0cae4fe457985131da24c448a48ed5178e2f6c9fb9139250a409280dc7f30bca4c749708fa9257e144c98885f1114e41548568447088a07540e888c126420e9480d4d8f85661fc43f38957116e127488194410bca20e280dc3a31c7d4dd641f88af28f221049ba88a6a72712949c953778a1a487a74eced12a27452476a4e7b9cce18aaa84d5090176229406480c5018208bc1138239046a4d5473d87f1116e12748e391071dce0cd44598dbf238e22bca8983811abe52cc45882b31c8e12742f287e712ae4dac76d8e9d288220e4a1683351166229473091bb11513a766af88b1234e4dcc84c8ea11ef6350c74e5513914a52cc45882b3066a22cc24e93af2a264ddaa3dd1bb11514f9e6b89054a6ef229472393ed285a155c8dd88a8aa273cfc3ec838ca62b22bc71f8edb0526425273dd355046a08e4113822f0192031405d88a51cf64c54a899377115e22ac25293e7046a08e498a8e7b01924d54113822f018a02ec452951326ee22bc45584a511620acc373950928f64edc45987fd234e3e6480d8d8f071e4b4c6af8e61114a406c14a8d8f1c7e4af4098906ea7cf22dc9a58dbf27cd545645b849d066a3b129bbc8b105a210dc22088a726ee461c4545377915622c41598ee726964ebc0a9932f26ee35fc7d9551391624c5473d80bb114a032406280c1045e08e411a93550fe222dc24e8ec529660cd4459902f086e36fc4578441114e54344544dbf8e4236fa9bbc8b11abe0e049bb531588a622c2a84d1e92a124c5405d88a5018a08bc113823926aa22a4a86951306f2461c8835513a75e461c77355119b56543e6c28e3eaa1b) (ReplayFast.packedGroup 6 0x1fc49458cd91e4e510460693d8a75f07740488265298e47749d75529915e229c4518039115a0934acc81dd2b1222c4a948bd3154a4cf48bd91591c322bc457f9161166a3a1c5df9165115e22c481c916b29c6515c7d98afb2a0e2d0476b944517be2fd46bf916d2b12118455b914d2b32228c15988a70072310c3f38c91093a22b44549443195e52148d98fbb2b4a558458485e123d21fc43f992ad19b21ecc79f8f271622303460c94ad28824a2c76a8b3d164e527cabf94f116395216acc88a3116222b40ee95891152229c889872b0e52554ca428a2f0122099496f93af298d52164549599114622c488987270e52554c584872b17a62a9499e917b1c322bc457f8b35177e22bc81c94e328ae3ecc57d950716823b5ca228bdf17ea35fcac48461156e453422788ad143e12ec6e08c430fce324424e8caf223e518c59e8ed525165104a938cd9290a11e47d4856f1d1a513c3dc5529914a099405d94c71e2e51cc0bd8ee4a9e33d9c72894f126913c9e19a910d06c253da7ddc8af114600e4227824d097637040ee849d0e561ca498b90972aa63ea4182831906363914967954f238e054c0bd950b1f763b6c112934ca75f4ebc772544f9cc24c8aa93cc7f1842306c61491b1283a4e6c552933d22f6456470c8aff22c23a1c5df9165115e40e48b5916d22ea50244539527261a327c65093330846513c9cf8f272a515666a21959911525624acb88b0aa532a944538c9f194220b4212842724a254a288fcf67223e2b2aacbc83f0e421f1478e91130bce2294acb8fa8ab3322c445788ab2b12127445688a9114e0accacc817b02fe557c72288a300725684ad2923311495666ac488af115622a445388a3007256646e595a11d7656944524ebb85661274ac9923387d2556a6e5ce452b2655444525599915e229c45180392b3e22b412691e9154a4cf48bd91591c322bc457f9161166a3a1c45488ab206e2c1c58a8b2b16823b5c7618bbf288a40e48b4958908c211741598c430fce324424e8c21195e56644568905114e567c1269589115e40e422e844f0566310c3f38c91093a22a46108caf0e562f4c5ef8bf51afe45b463f88772b4239142a2865b2a76479445283e923ba02ecaaf8f0b2a16097c9bc939f22de372ca0493b122fa48cc1ca8d632b455666a7194571f662bec9eb8b3d1daa2f1ca588d7f22da56944528a3107d202ec95b959920523c2c6068ed104be30648a08c7f18523f8c43b91751d763f84a049441295a46c466c941d08f24e6c1c58bd3192e03cc8cb9183200a430c1e790dd27623dbaad2d4432aa2444c8d9954528f23ea42f38838ab470ea47d655a18e523ea2acdc49d115a077426383e129b6228c064957daafa4c4cacd559f915e00e41ed84472a89567638087a129a5566e9359580ab330cd4a3283632229565e2a287c5093a3854a128335123a4e62acac8a32b2722b405d803928e6557c0f29312a3bb033c8ee559184d6091a8aec22320bd518632b946122b946ee2ab91baab1f40dc584511f954a447c453558d9ca2385aac5c8ad1e463c2c0628feeaa5354a48cc5079a0f222927bbcf271eee4e7a9fcc20927f156060bd817f2b024f72ac4c7e7116955fe5848b27293e55fc9d55587963a2c7c9d5820d041240aa6a9cd53218940663719018ab0b490c64b549387c20b3ca49558386864f726c7cbbf115e22c45e990391b1d56067729024aaff49d47b34ebb977e3aec457557d915a03247f9557b97b6552aabcd3550192417a6fccdf9114955de9aa823920bd55d6ab985790af63ea2ab9c7c50e421ed2a9bc3e32a6d55c66188c33074e0ebc460556f85c24b7a88fcf671c06447c564556d87c6559aab5cb411dad55a664f94a71941559e24e840b2ab6471aa02c7270f625012ab2d4e322994cb624e8e3b1dca4cb29eccc1b2959353e6b18d4f27b1558e5698fb2aa8b551485f556192ae20e29a1c3192685557e789954ea95b31fc6108c2922ea502460a91b1184a507463f94ad2736327c6509285261a109caaed3791e9d556e1a29536aab3021c1d8838caaaf507461b939b26664c32aaad02d1595536e1a294daaaa73ea4aa8c5452a75553e772954da82a38eaaa5cbf12881552601c93a8aa8f2b2488f8acaaa8b0c0485d5543a74e38faaa0d14d1ecd3d0e6b08d6f271548ce610833508f2303466c8c19230a30a47978c3b1d8e507476c939b24663d0aa9fce73007242229cfc8af26024e7aa9ecf3f06061ee48d99096a73f4e7c84b553b8cb64b82a9ccc311866403c1d783a7274942e618c90b8aa6f02341c555359ece2bf2823cf671da13ee67848fb89c9f30c4619927f1c9d3aae75590471e8554ce5e48bda9c9f1e9c72755319da253f2a97cc252a5b2fc4a208c14a5eb4bd4a20552b91620a9c18c8f1aaa532b2456593491c9a40eaa8acafd160e4f5c5889514aa4f308460d9518aa4b30947a74fb9872a0e441538fb8aa472cf476a55219c7e3b6c85c551f9ece2bf458852e7872a358c973551d855a0e2aa8dc09129215466614917523625024a8bd41d22fa4e6c64b8ca71fba4bca837c8ab09463eea84bd097115d409615690de9b7712546dd8394a7ef358c76d4fdfa516510284bd09711b2425291ad2351fbd402e805845311614cd664f90451941513e60b8c25289e4cd461b51bd809202e48de4f5d9eba)))) (q (q (q (ReplayFast.packedGroup 6 0x38666bf8c189ceb39d470c517ba2f6386276bcb431dad3ece56a8fb29fc7129c45a888b095222aaa37ceb328dd356e3ec8d5aa8c35184456501ba03622b2a7ad4f511493b1676288b6a57f50b495f51d3a5da474aaced59d1165406680c88aca337466c4565043a08622aa9ded3bd115d53a60ee94e8a7274e4c45a51878aea461a998d331115950fe6e8943ea82b34aca0a52659a724992aa8c7592aa14c4605c9310a92b5254456535b87f64d6a751d13d1d453aa67bd8ea8aa2335bca884e079bd2381a8eec17f23b9412e8258fe2a41341dc9048e369dab179476a4f2d915619bc2ad86e11e594e0e452811b270555f63f388b4a43f143c90f558d948e2914ac69250a70f22ac2ae9386ab2f38a412690e6a6734ce47f1555798763094aab537797be2fd2a8bd4091876545aacccb332a453a7e3708fcd8cae1b0a7eccfd31ac2426a73dc8831cf53b56370865720bd43be5939512ab37566ca3151db9df6476c8778e40a28b451476a556f83ba099480655a38f8a1f643dc5457a9ca515c7d98aa5114e518c5938e03279e291c0938a44a24b1f647584fb7963a2c7c7db9124a46b45f491a53199ece3b327c7c7c907a63e3aab3c34b069246ee9ee8ff0a0972bc499c4f278f8a1c843de51398a2618aaa56c7d9255a1ee28a0d333228230dc7f18d8f233d45261669024a75f156479d50ef8e1a1c148775583845208c47e9555b9ce64462a39d4cb1e1145668ac9560a517206440b92f0ab03515c7d9544197e65102acac8a90b5e204c71090faa2b317b47d45589ab121fc445b5529914600e47ce9528a9c73fd483f5529a186093483f5225a69a38faabcd3552af2481c9128ff502a654a28dfd13d21f554a673081e11fa5562645495892a5246fc4588341093a510c15983e107161794730956122365682a49c4c7292546fea949575116222a45df91bf16662a9499e917b1c322bc457f95892a52538ca2b8fb315f6541c5a08ed7288a45648b08e8722ca22bc50f88a32b2a12946218c21114e510c65782b3089e117481c959f22d21794ac0956116122f4c39587290e4e2c445ef8f7729ae2fd459391311afe2cf44528a3122da3b5404892b707d24a2ca618e03288230347688c1b182a45046148fe322ea46c46c7941d1cd21fc466c9450a37f54a4aba88b12a52562415988af2b2a129445488a7237e228ca39955b115e40e4a2195292b1211842f28bd3177e2a9499e917b22b238645788aff22c222a4aca95610e5646fca7194571f662beca83916322ca45ac45388a328e62c24588844f08ba567c7bb8b2716863b5ca228bdf17ea35fc8b695832a52510cac484610bca558445491bf114e565445194730fce324458488af20722f4c5df8aa5267a45ec8ac8e1915e22bfc8b094e328ae3ecc57d950722c645948b58ab7229a567c50f845d089e310c6578237275e22945178fbb223e0f4c1e78ed128c630349e7914916863d4476a8ed7288e2f1c94594b1288235fc60d94ad0fe23362ac1c7e719222adc8a68a1f056612946218caf0aea54f4a6d9583145e447c76891491daa1fc466c88af20722fd46bf8c7f17a60acc5df84a518422f1c9458bdb288244e460d94ad193e30342048f26aab722941f4955b2b074ebcac194c6a8e722bca39904b23755656a9488ab2b2a22a4a219580ab2b229c45495892a5222acaca88b128e7228ca219575115e00e48df849d049a5424159844f08ba567c2f2904b2ac21cac39495a12aa6446c4528e6128e60e341c58ee52ace07940bd950b048e097c9cf93192b45565645488ab2a525654a2195818cae179437087f520be3bb6ab095378af250b2acad5292aea54a4453904b115222acac495291146229c8dd88aea0971794a2195612b4222c439585792a7946ee2f28239046208a411b8dc1288646fcab095a11162127425d872b1c8a46ec88d82b3089e22949a78e6125be412c1c691c72abe4cfca8595a2a77317949dc559bab1e2c9a6a7cd4f07294abe6b68ef105564452a94d52928e94fde15993f6aa5356244539529255e47a445882b32b354abe45395892a5222c41a0849d115a0acc230845d07c24abc6b1838b2b2a54dc73088ad098e0d0424e88a923d2228c064824d0e423bb491481e503ce35cc95a954f2b0255bc016958b1d4202647ec8fcd04f23a7cacc91229ddb22ac37784871dda441c90783610cba5544ace8e5f10ce15cc9bb9596aa6f229406895372afa55b4ab788a2aafb228cab7957d245235cc7f75595915a131c4579493114555f645684c72af956666c490c6ab2f48b487c5529aa52562445494432b2e22c2a94d529115e562424e88a711620accacc88a507d2556caca559997a62a9499e917b22b238645788aff22c22cd47438bbf22ca22bc458903922d656242308ab7056654a4456959903ba310c3f38c91093a22a44539443195e228c50f94e324be093401c9331229a3ecc5178afb223e541c5a08ed7288a2f7c5fa8d7f22da4f6445788b120722f4c5df8b35154a4cf48bd8e1915e22bfc453958908c2497c7d98afb2a0e2d0476b944517be2fd46bf8a1f156e538c8a688ad2b32228c1269529266228bc88f959f08ba113c62187e7192222a4657872b0e52554c5849463167a3b5494594412a4e1fc466c53d9aac256949078b0926aa031406094630f66471c59e8f3f1daa) (ReplayFast.packedGroup 6 0x4cf48bd8eb32b3e1174230844f20722adc2f2914d2ac23ecc395872917a62c048b088a915e2527cab38afb11562c2499388a514622c447bb9165256e515c8b58e031dae3b44a22951317be2f1c97c8bdb1afe552c71b917128a222ac457824d03ba02ec8ee9059290a05ecaaf5451966653f46c78c17185630eca0e8e6923d2514405b80b927e20784aaf53f1988640d44558cd927e23c12a28cc1718562294227845d2b3e3364a2893f1181a406ca595567a8861794ab087270e52535c9098fa8a04f1fc4451957b114e409c45888ad019222bc1e29566a04f22c445488ad114e228c4578039204e07740f388ab2b26554c39495a4ab272294457957d114e55ecac95027977e2cd4552933d22f63acc5788aff22c23b1c4579039143e53948a3957d08c22adc8a68fb315f62c5c813956b288a45a4227845d114e228cacf8c4319b222a4456824d2b1240d4657957b23d24c24456824d115e00e4a21954d115a0934457872b0e525684aa98e45281e22949aa907123ba4c4c9ee8ee5253d5536ab095a50bd25532984c8ab16124c2424f8f05114a28bc88487d9223e24649ec94631da2303439595231ea23ddc5e98bc729fa52c45ed8d8f1c32552c60b919f22e230ac61e9176a44b48b487d554da0e2229288bca4723ea2912ab3c2cf212e0c0c18283c1259e559aa4ec49d220d45dea0e8c3722ee4ccca4e557791522bc481b9530aaf710c4abd553d98fe468a6e0d1f32335381e7308698a80b011485455199c6e546280dc8a306ce0dbc244933f2635388e6158c3aaa8b21fc8785261910e49829cfcac903a22b2a7ddcfe128822f4c8cb557baaf63eec2f29443107e3c72a78c1e329e1534e3e294d321c724cc871557b9f76179445488a711463eecabd88b1115e0f14263803928860b3c9cf9545212e51e418288391c461fd480d88a5017a501445587b10e5250b4a6b911b24133984904557b916222a47dd95892af655f470388a7114622a47dd8dc104724d548cd80b7017222ac24f88af2886558439587290e4e54f4a6b95771fea445c0a9955ea22f445c0818fd308ee0784aa651179ace3984aaf911b222d370645388a32b3e55f42278e071156127c45488af1f76510cac48dc12ac21cac3949225115e228c4548fbb2b121f247d48545223615e49595225a12e1f9c181830506323ea48f493751ea63bc499f814d084249eaabdc8a526ea1f642ba8e630e523ea2959c7b90efa3e3a703d5891f7622a4a21949e9acb1f642ba87b8a93f55843fa95a10e4e4e3ca0754f1915609cc77b557f961222acabf94f1293d4e7e45782cf06060edc84b4fbb9f7622c2aaad55515913eee45684c72886229c7dd95730f8a1c849aa9113114a4e7c45488ad098e3eec6b295892886381a9cfc8ab04ca4e7a703c7c50e4255cc90c8877107e1c1cab087f50fe6422470392b323ca3beca124d65915a3eec453957d2886243c6e088a9098e1f143909113114a47748f4957326aa12ec48295610fea1fcc2f385e91c7a228c70a8039049a3594a859526a73f1c8445695610bd23c2c12688a29f773eec4545521a7ba3c2a986cc9f270232827ddc8af115a3eecabe9443114e4c3445188a5049a4774a908bbf166a2a9499e917b1d6655f42308ab7157e22b448284c7261a28c475f914d1f662c048b08ec7114e228c12688a5256e22bc81c8fbb23d2243c62184bb2b1240d46e0939f205205ec57e8f0b2a1631fc58b902704ca55ac58393d7288a548c8b48bc7296235fc6b28c0d1c3245c4a0488af207255ea9cfd30d2afa22bc45288ad114e47749cf88af2b423914aaf539faafa510cab085e7115e557c7228fa8aa4322ac1328f0b0bd205ecab08729290a557aabdcbd32af655f42309029206e310c6578c0d182a30ac3f88cd928a2363ca7e8af11da1359601c91a928ca532c6b293bb06c65482a93d3c51dc238ea81dcac920762b2aaabcc152aad4c367dd88ad0976131c3f3957d089e243c22e9589115e229c3ec88a3049a00e498688ab2a4e516c723817b1e1652649ec825b0e561c9c9cf94ad083e1f2498b9224aa4f55f48f488ad098e3eec45395891146093498688ab0fb2549cab68a2f04ca3c2c45791dd0fb2549c9ec8729290a4f74772929eaadb229cabe8b3523d222b42638fbb2b124c344558bbf154a4cf48bd8eb308c22adc55f8a1f29ca45347d98b0122c23b1c4579039264e55aca2291691612447ca319523178e52c46bf87f1115e22b44518039093e093481a956d181a38648b888ad115e131c451824d0072127cab68c0d188640d481c8bd317b6552c60a8c2b187650748bb88ad115e228c1268039093e55b46068cd908ba113c25d8f77195e497aa42ce451f51549e457872b1e26398c72285731f514f66a2195611cc6179c2b78fa8a4bf22b42638c43166a51446c794fd15e23b42ab6c8a307a64b2c862836f22194c3645788a7114600e4aa895a12b493eee4549589115a131c9aa957d114e3eec9aa88ad098e562445788a7281e228c01c80bb114a5684ad24fbb9156228c05d88a50fb21ee43d987c91f75490e921930ca19b16bc866516d8a2218ba761c349253d4dce6968d2926e5533e0f28d2d299d4efe6958d29277d458e8b18ec29d0f3a1c7615165a2c64592763ce8722c93cbe7978ec69d9f3cbc7674d7f9afe45b271bcd7f1835)) (q (ReplayFast.packedGroup 6 0x4bca949c8a70b9a4a4aa71c3c3281938ce73080911f5d435ea6e9522aa27450ca8955d196124ce29e8c8a514624adc99d4e1591661d6470a4e5b8792228a6adc6572a1a47344535349a692413445353f38f8e4fcaae3c44125b9564ea1f8e3caa7b54f465255d9a3d222a4aec95932b8e0b4445482df115e228c39587c51ab6444cad488ab0f6a1b2472d95d927a24d5432b95d10dfa435c2ed8e332b5222ac32b88a500a23cfca718e610b761b848ef90231c72387aac9c8b70eae564a6add5c705be0b4445788a911461b2416e82e30eb61d5c3aa875923da356cae387590eaa47b445486c90cae574474f4d5b915656a48e88575098a41846ad8dcf23d557462ba95d10aea2294028857926aa47b49c794e31c8e574aae8c3e911495766ae382df05a222bc39595d92ba24bea717c49d056648cc82955d9abb222da70fd2490e823a12aecc8a92b8e0b7416888af05be1f1439595d90f6a4d5445193d11e7e444c70f88ab0d9216c443b884d242e38bca2a55d9916a22a436495c708b21d343aa875923da414494f849d056622ac8299233114a575e2ba8fccabab22bc4269420aba7023482955d18af615e48db4e1f916a2294028845902aa3d4c9c182732026127c6cf81191ace387c71f55cf893e3c52ae6c2a92169387e04593091c3d572e1f48e969d17229474595cb1de14a561969294ab931f147b89112ab97572c9c24e1f9b0635ec0de54e3a496538a806c26b2019572e6cd9080a17b02e485e55c7ab8e1fc445b55c78bb647a442095c7114a014445495cb0cae22ac13990791145572e45488770b621b2422c8fd11c221514ae58e1f256613149be8fa89c3f48fc70f8e410e0a204c4aa95c8ab9722a43648fd10a8a22bc38387c51ff9572645488771c2248fc963912eab8f47a4ae34fcd8dc63f32ae3c8a90aea543445587e720a157162ba950cab6b0c64ada55c39ea245baae0c439063a4042adfcf3f07ca398a77fc3c51dfe5032adec1772b77470c0de521ba8ce38ea710ce2125be486aadcc74d2b5956de2a28fd0a11f1b242d8908ea457097491555b5854e420a7fdcffb1c794f4639582d127a21ef2ad9c6392121485e90b88aea8db21dca36510f855238fa70fc8a90b56423c70f910ea8db2134a365593916e19944379592a85322dc33894289ed3011c7b4507788461074460542b916e1994a15552fa66654bc61b5517978e52c45f08e1922ce30a46bf91752a2d3fee45787231ff5538ea719076a4471d349114f439e8638fa8f5cf711cc653842c191eaab6338fc76d8047062d503e2bc940eab5f18f40de55ad8fb215d482750e39dfa3bec87150339dd240ca984c18f2611435e86b88aeab5722ac139944ea96f22d424e94b6ab532294028827320f1569e36b907e9bdf052c0de50ffa1ee43fc4a588aaa7f74fec64f51e38af615e48f15241a48237bc8484ffd9ffa3ea2740ce811c793dbe45a849d25a943761c3838321014dce79f8459116a4dcc74b4ebb89363f5a6e5cf7b00a241a2a27c8ab093e05547e94d5b8d92535c8735373916a0134023849d05664dcca5b8f931dca356a92fc7c51ee21eeaab6cafb27aa548a959c4411ffd45de8a3904d2ac54f663718feca53f22d424e9372a917229408c948aa62736646d09488a0f322941f49078a0e3011caa6c31f27694c260c48e3aab4b0f841e054dd95e22beca6e88a8ab27257483d501b964e3b5a704ce091bc63ea28efd1df11554fc65fa8d7ea90b53f481b88a8a11322a4769903729f95526aa488a6a84350848445059ab425582a28c6e11c5241faa2bce7d1c9a520a7bbc49d23ba48ccaaf55679aa24312aabcc7f1c3230a48b994092aad482657d93d69cbb1f5c44386f11cb93b0e16d8ec2aaef2c1cabb88aaaaf3154c7a34ed9914a28bc88f4f2f9e5e3b62a4fc72110713a362ba91249ecb021c7b255919fde5642813d2ed0cca441a8a2cf9f10de52caac7c8ab0dc2195c90e5513aa26563c8a24e2d9dae458a936d26d1c5a3d82756cc371d59564605d9590a81b02f4a0651398dce44e2917d44717bd380661c8eaca25b078c8964f2584ae43b290ec8ab0b6e1a7490e53a39dca4e8a7aecf971eb9488e3c792229bd3387c72054538fb6514a96fc9371e8d55ee805957aaaa73fbc1268246a8ab195c916910ea9bb3b34acd557583c23c1a6dfc1e31e0d3af66be8e3ea40722bc16b92029d9f3b3c75e54db8946536aabfd57f1b7d48767a389372439385e5238e17148941d64919074aafb47749e28feeab2309340b99590ab133afc8a6559f97ea3862a4ec34129394c3e4568173261d55eeabd959f288617943909560aaf7229cabd95892afa228cacf88b1288655d445680c929ba22a4a2a88ab1fe648a4390956123d2179c7618ff12aa64b7c45254dd8bd255848f487f50e5653744588e451d864f72abac707107e55d4ab987c50e4222b49aa95612a7e444c12685e91bd222947f98f251f5222c40f28ff51c0222a49179215284a1e3c9a891dd2a4d567eacf88b0a01b3fbc806559f915e228cacf83c5204e229cac494432afa0b3c84b85e506060c14ab091e90fe61fd47618e8d204e1794a219589293e22a2746c8a91156127c3d88729285a535c9ba8e8d2af24822acfc8b10fe2310c8138aa5143e53948a388a7114622bc5df9589206a510cabe8caf2af6) (ReplayFast.packedGroup 6 0x3d2e7a588b6ad4322dc24e8f48ad3f22dc9a5891b1e91475e15691d6ad3b1c8c95d569bad361f9c45a569baa12228ab4cc047038606f2a3fc8b1055e51fa720ce41245a155434c5697916e127c7a45695915219947e452ff8fd638f27b4c8b11db611847b492fea12b0c6484a569391622f4c73e916aa6ef22c45e98e7d26ed5a463db89530f6951e6457829928f15a3e390883f2c2d5a2e76d968aad1b2bc4a89568b8532425a6a0c7f1116d40468088c329b2f365c6a08e3aa75753ccac6502ba9e640ac9d5566d908e59b2b2ec3f72cb93ca645386c91e5156de45486c92b6d4eee9dd841b08424cfa816cacb15922c7458f90170d5e40b2b44c7e7296d5a1e71f91c300664ea2967c1e503ce3d74829804d259d5a162d891ecad0722ac0a79042ad0353f4b3ad0172ce9425614c9094aa2f22cc6078f592a2d43a626288ad0aea43a2b3fd2ad1ee21edab3ecd3b2bd159ee45a845307ee44bab3cc3351e120e5ab3bc6e71fea1b8474d88aaa7fb1b849fe50f79a7634f445882d11db60aa422994889e9712747a5562b9e8e58ac87b55d58a025752b3ad037275622ac72594f31c7d369e4538da724ed59b6390966cace745eca729154ace31744ac0566f818a00bc995566d8bb6585ab35c7ff1ff23dac39496169b8f130475d4dc99b92371c81f8ebaacd30774904c8a915e24822b33d2ed0cca3c12a75c8a3023253aa93bc8a70ba24a4493b566585560e6c1c756638e9a3c9ab2ec4412cb959867f188811e91597e2bc857b1f51597616892da9d3b22ac58390371d39596e733948ca36f15ec2bc91b6a573127419a92b8acb30f0caf45657808639bab2acf9f10ca4412b29c8b71fde41d2b28ce671e8d593e2bd85791f5159368298ffeac9722bc22080392061592645883e9056651fab23c8af0f8a5082870d0e11e224312860c8a321d643047399438a5ff4bfc71f525590824952b22c8ad27ba3fcab21d5d92566229ab20ce19182a5822999d3331eb230da951c55d254558fe7fa826b2c3158f63f888b6a0eb22dc83a8fb0ac770acc1f48396a3db229c8f6908aa9c70ceca71563984e601440de55e991463bc4af48e3ea20315042a6906cac1f22d415991a6ac4b5894b074fc5a9ca3f12982d3051c06229a710c2b32c65376e6ee8ddb256e385c45251df9c7a144c9004e759cea2b248bd933d154a2a8c47e8aca9d4f228c7398ea6a9ff53fc4594d5b8dc6356aa89d51311513bfe1678efea1c7438c4595451a8a222b299bd33723bd4cae695932aa6e322d4455814d26e2361493d55f9a66e57e27fec9571ff944963a691249c37386c71055b5ab6a22c2ae5d5cb1161570616895c0a7b34f6445252b385a24aca838d07111613c961eb8f24a8a71bb4a294dbf9b7e22daabad575116d5276a4e88b69cf7217c73d4ed59daa22b27bccf7911654cbe20081e1265d3d2645b8f49220d4f869f088aaac3358644565611867e5842885c07b221549161a281e70182491296fc8ab25be4402712c3431c49475617091d4a8cf0b8ca3352618de64982761c3ff1d854dd63a99374a99f34a4a675177a2ee5602b1bcd371a664d22b1acd3d1a724d22b19c4a5071958c66c98d97220558be73990c4a9a7534c4595487a90e22b28e8d1d1077e0ef43fb87f1116e128c88381e124d622c28e8c3bd1a5e0efc69387f10fee4742b16d0831a8a42028e2d1c5114d3f2e7f18fcaac574bb47f18869220d4fde45893f70566420a7e2cfc52c01500e458872b2566500aa5cc2932971387691f8e1cac5322d485a88f52161589e0bb88a6ac4b0b7c458545f91620b7c22c945eac4722941f2805126b1588608c91a4a8d30a54a34561f852e507ab0ec44120413a363a68e8cac17582c45a54798632425485d872b05a651e4b0b960cac373bc4103933eac3341844a4905eac2f256c41c53ad80f24eb2b0ac8b108c20144aed947eac2741a40908594a85322dc3af89592851584603c912cac1f22c41f08e96ac1b22d48e3960b85523c32b04cc2b22ea50248be91851e5e45447ee8ca7192e4e6ca0e96079eb230eaadbd5b7115158166988d2b1dca128c1c55603aac64134ac05601956e229c551904d2a81523ea479102abff30cc61886d10da640463ca879911854e5645a849f2729573677893bb2b994c4e45788b126260c6480855fd852651a2afdc8a3006a046c861559bab3622a2afcd1df2a4541f661c9332a5d73c44975907cabef4a0c78455f591460f4c017901eabe739cc84255f19c7e3b6c1549488abdf22b42f29130abdb0e6c15392bc9e83230c7a0882b225d57ae45181bf23863bc4af4c07b2635486e829921aabcf0524ade4f65914a04647b255e59cfa08049ff5265a4ca080c10588c0abc722ac37192f0abc31b643749006a9ff401ca7f55dfa3123a8a70ece111c3a3902ae7d5cf116d577671486c928ca229aa82d50524c94d1e2519346abb7244c84c4f3d915e1c1c457883f1e7951564ad8f1c9d0b22dc24e91c72219387e70f873f1d0938962028e24a5f7228c1e9934c9f0322b41268f80a83338ec789932ba6565062ae9cafb264e2c5c9395521915a0934a9054d9869a5362873ce2925da086487351eb9146496c8d4510b873e021c08c910a9c730acc6b151f7914e228c4578039269a47da8efd4e522aa2afcab18afd227e566c45452f39fba))) (q (q (ReplayFast.packedGroup 6 0x310ca728cd9166a30847ac96b32ad6458ca238bdf22ce4be46bf92e50e4250b47ef9551181e555a972c8b72ce63acc5788aff22c2287ca7288b5238e22a481b96b3166a55ac8b19447115a13140f2936b221a2f4c5ef916725f235fc7ac8c21195e22943778a2f1886228c66c92e5116e59cc7598af115fe458450f94e5116a471c45490372d662cd4ab59163288e22b426281e526d644345e98bdf22ce4be46bf8f591842122465784c10976229437788a30ba2179c97a85571f514bd697a8f3f257a536445388a3116a0e641af8f0900664e9486490ad025a35c46d752f5954a2bc45178c4329ca22d466c88b71cc641a460786050c2e555c5658ab725ea4534a7e8ed9228655dc92891170832516a972d5612886216c42a943b234e4a7c73392e51eb20e6c1b09251181e3f146b09556a5cb4b0495e8f3b1cc61edc8348c0f1c6a144caab8fa91fbe196c3e592e49ac355dc97a4dafa07e440a9ebc8ad1b7a3b144588af1115222dc0f28a1f29ca455445180bb145e229445a80c1018a471c9eb88b703ca53948aa88a3017628bc45a80c1018a471c24f96af28b6054c7868233097613048818ab726d636bc55f960329ba40a4928841f222d4f5e9eb8afb2b0245dcb018aa3157e39c40bd8ab7148e29149fa950b02a21184098958d2162529ca40c5b7290136f657888a9116e22b476281e5143e53948aa88a3017628bc45288b5018203148e38b3511562c2424f96af28b6054c11284bb0982440c84d8daf1b7a445c738960315f62c444588f0d1ac24974a914d6195e222dc19a88b71d8a22aca2d88b5115a228c06080c5238e127c0a991031b5e5abc26081e5044a426c6de84bb017603249aa8fd31cc2310c452823326d6358459a967315fe287ca729155145e445c73896032ba655aca238eb322c2458c73e916916123c347e28ed123ca3cec8fa9443098a32bc86a8c9119b2573c63f94b126ee3e7c1b5874d06ce398c89287b90e561dac98b96b0a6ef303c7a893771c32482c4578fdf07a63b6c60a8c2b2c0e3d641c4837f22ea50748bc90d124864f3c8a054b198fe32bc6218b35184253dc7ac93cf29fa2f24a588d7f25ea555ca8c8c0f2ad20dac1b38e630e561c8498b520b8e42413cab087f30ec23ad2b58d4a72719479645b88ad238e5abc2628caf098212ec24f8cd9166a1f6461093771eb20cd47428d7f257a53dc1b093cf181e53f497a95569d8b22b445180c926aa287ca729155017628bc4528c43116a22dc06080c5238e59cc7598cd9166a3b747cc8ec5115a228c7cc8e49018a22dc76e80c926aa02ec45288b50182471c47491e5114602ec45286ef1f32031445b8edd116a03048e388b12786414ca0f82af115e1c8441f96b1240a22bc45a8453116e228c06080c5238e1314b57935501762294474849d2d423a148978f6f04560884905848909160d941ac83691cce4b6c75d92bd2c5636cc8348f3b1c1e47d473f90c91f2257ca8f2d1e51cc215742ab932d1e7e127474282b125825ac41af83551ae61fd47d492bf0a2639cc9a290c902623c24a4783071161479665788a5116e3b745178c43116a471c50f94e5114659cc7598cd9166a22b44588bd327860abc5de849d1eb23a147cf8489091622a4578903715fe458476391e51e7e1f6499192bd2bda358ca6c8c2106be0d641b08d73181e5accab5944517be459c7a896b52c0658c445888b51cf206e4230814b2a864262b18d63108ba113c180911717ce3f145fa94dd2a462f1c5ed954b2aad58c6b18948f03e23a9479a8ea0a3cb22d445b8edd114a1bbc45893c3177a2cd4b398eb3115a2bc457f91611d8e22a463f8f59115e1c846578a1f29ca455462188a3192233648348ded0a263ea4aa8865b181e413c3b08e05184247949a5905109822adc3db8abf0f961f0cb0195d32ad6511486b94e522aa2adc55f9603115222943778a2f1c1e1a2498592312a2e4924a918e5729ba445c7e250d7a1fa43ec552880d229a328476c90d72a2d47968f288a50dde41a46f688af0e422ef45e98caf29ca4554b398cd9166a2c1ca37861d0c2a5582a37cf471c1e4c2ca41946f2ce2580cab08abf0c522ada762c8ab1612077424f95cf2d5e3b142458225098232bc4548af115fe458445893c3055e3c344578bbd156e3b1c55f960315f6574c588956b288a4974a9196090fb24af41b094faac133acc57f91611d8e53948aa88ab1e1a2adc55f96032ba655aca228bc717c2459ca588d7f0e421fd46578c7f145e22946218c911cc61edc8278c0f0f961f0c70c94fb2792179c28992bb2ac21cb4a21885b10aa2fa45e98bdb2a963054b0494f519421b7c7a054fb981e2f1c5f09167296235fc63f8b091156324445a8c2129ee3d64a8b8c9f250a3f0caab94fb2b1a4f3c7dd8fc52a614976a729155156e2afcb0188a3164e566c92e94f32b1a40a2b5ad4e522aa22d455f8e71156e4944230948ead674554ae98b2b2c062c5455f8b0720a22ada912c8a90e06204491256b1916e1274742835925815abe45b81dd2d2d3fb645286ef1fd934fe6b08d6f0721365e20091c71b2e34fc8404f1b91623c6c84c94432d455ab645195090fce22d2b55cf7b1e3553de1ee839929ed5aa636b86c29b5736ac96056a78e565922a66c3df2999523645584a329195a96784829921715a8e39582d12ac1) (ReplayFast.packedGroup 6 0x287c76c8e03229a291c5228ab70b4a168c45892ab28b6349c695817523aa00b40268d6127720774117941927661b2c457872b28a622d41598dab066a4facab988b2a8b74aac45893d5145e2a944538ebf2b023a748f4966929ce228c9678a1f1c06291c4528a450b46169476c914d156e1b9c976945b1a5e5664812872b1e26364c4578d612772077436594531b5540969ea8a2f154a229c75f95811d3a47a44518a1f1c063b648a68ab711625664a2d90250fce362a6d1c8ab1b465284a79958d1b5d36ae45a8461093a3df473c94b71cce56349288dab1e71514e2f2885728a6585c41d92492262230aaccd3d5145e3afcac0834328b5362e6c588b5093a1184a479599249d4aae9ea8a2f1d7e5604b34857511494b3e9ea8a2f1d7e560474e8aa5259e2adc8a68a1f1db14b3e45393d5145e3afcac08e9d114a59a445191e9154a4bb44588d61143e380c3f38459259e44bca5b95999b4a49426c6caf12ba544c643e8fcea7ab4f543f388b4aa3b38ec772951cac0b0fa404882ad2c094f5645192b727aa2a9445392ed0bd2287ca7295811d3a59a4701822d226228c285ed4e522994f56a7295811d3a4f5485e8a3111464adc81450bdab023a7455293d5156e45347b388a7217a47a445888a9205a368ca7396691b1a59a4a7396372c6a49d4454902d1b4656642ba86e115922b2c32481d7273e4bb42f290192772439c451823103ba079c11786cb2556516c1578def0aba49849a08499092611d47799415245a19dc33c9249240a394472a8793118253541eb95e8a6830abc2ba93b915922b2c32492610aba228c2f285750dc258d4b1b83e92a9e3b949a092050aba1b2c5648acb0c863dec3048f1f2c56578c6d086a10d4619e43c29349221653fa9a0c62b2c264d046d29349010e0e5cb3c8d691166400c6ca4def91464aac24e83e91dca37bc6a796aa9d8712e425f88c09b1b1cac97685e52032079c82995609b2b449445755999e7e1f642c2849d056637bc3ec872b1c5e1794ab04def8dc2179431588a326824aac77292e6a9cf34a4698945aa7ab5604b3492ed27aa22ac74e8aa5114e4a047b388a3143e539c2f2901903ce0794b24872b217a22c48299560abd757ac6f795e8a7ab0774ac08e9d114e4a047b39669154a4bb44518a1f1ac2539aa3bc34128ed42f68f48aa5114e42f445581dd093e22a45788b332a465394ac08e9d1b462bec816901727aa3d9c8a68ab71b53510c42b8d9f1162470cb1c50bda17a59a4a729580a17b42f46d4872b0dc2510c8f48aa5114e4bb4acc885710b621546978d311b2a36346c988b11d863c4c45794e52b02228c50f8e9d256e550498281dd043208bc51888a90aea4c7436586c521be1274a1d83e9296e0e541c58e6728e652c286fc55d2d221f0c461924910fe4f826d4d0bd114e47a4a218da9115e56646988857154a4bb445882af2912539418c95811146287c74e92b7007255049828231043208bc5188eff225e526477890c323660b9c86f8f7727d635926d4c8b1217a510c55288a725da566442d88551a5e34c415794e52b02228c50f8e9d256e5504701823103ba08641178a31115215d498e86cb1b5222cca7188b107d236a445988a30e42179484080fb020e46a49968e73257652926d4c5750e4222c474695bf265a041c8405541954a229c4518a1f256e53947019541203228c285ed0bd009622c285ed44323d22a9445392ed1146287c01680b9256e539485e95810e563a74b348e030dc22054518954111620b8442d88550aea35848e9959703ba088c45486cb093a0acc897943b07d252dc84c8e671b523bc48d48117296322cc7308e631e8e1f5492454a58aea1574ad696910eba1d843e19249294947d643f8698aa8318643038ab7159655028f2d6b5116545a608c8087022d35862f291309b4722ac58481dd15e22cccab6557faafe548ab34c8ad166a59a4a915599a8b65394ac0545b9fde516cacc4d999b32368c1ca545ba39e4822abbcabf2ac54f564558b0903d64f526d7ca1f26094386ab58ed72cd22cca9eacb1d27a93a764548af129ba548c74e81dd1665546ea8d88aaa3df39842ab855b114a0fa4a615367a6ce22b28e8d1d123dd47e637091f8a77b22bc16c93bc9ec322cc7b087c921c14326b0b91e6a5eb1d6c1a09112ad4b34f469b96a4a61f0774987555784b6099c46054b59cd63c2412a812d2969463e8c784909ec722b43738f629dd722dc26191cf1dd54b96459874d1ec14a7e45a8461253d4a8e6e888a50dde4afc3ec92a2ac83111485d562b8dde1574b1556b385523c6a978c6ef0aba4bc27efcb1516554be6b1692e6ad6b22dc24e8335221959ce41288291185365e36f86f71185355e45882b3093a355c6cb4dbd9b7a22d415988b09d8b22dc19a8e84a7af542c9284dbd9b7a22c459a93d72a4622dc4568ec503ca228c0649355116a030406291c711d202ec24e8f4904662cd445b88a3143e22d48e38a2f15e259cc57f88a9206e5ad4ab594471d6645848b188ad098a32bc7238c9119b231fc5e98bdf22ce4be46bf8fdf066a5aca7efc8a50dde310c2ae87d91fda37b428993df27925544a19904f181e4c2c7ef9640ad6b53948aa95d31656580c58a8abf2d6a2c1cb058ab6ad6722dc45684c5116a471c5e98caf115240dcb398eb315e22bfc8b08e47114a)) (q (ReplayFast.packedGroup 6 0x37bab41c8b3299646a457880f70202574cb4187210bca5a44ad687310e5e1d743b0961723be22d47239526ad0738b4b4181dd1f72128cb1a94911ece5434ae85683a9ca455455b8abf2c0653726d7d6ab241238b2ae8caa52299364ea638d92a27f53948aa917b156e2afcb0194f3259e3c34a6e8e2cab3753948aa917b156e2afcb0194f30aea4b3c78694dd1c5955be8ee824d098e55bc0bd8efeac03287ca72915522f62adc55f960329e6229c55196010d9241342e68f0d15fa38b4a31959b1612575c4528a31256e44fa940d3c92b59353ea798d4ead0b229c36496849d2b22c41678e94ab334584acc4d4f9d0e353cab54f39849a3ce276cd14d1db14b5696a8b3529e62c04743956b15e2574aa7fd56b1d0d5666acc8e869a9f2c04993535787d24d5a875cebf22a93c365808afd2a0d55c6ab88b331d8e3c348bd94e522a955c6ab8933d22f63acc5788aff22c24594ae994e522ed5aae4558b07206e3f7aa42c11900f603aaa51d0172c6e528c8155571916255c4a428aa52d5643ac5518aa51a9e22dca7f8aa515464a0455295d11d7e28c4ae288a8aba34554b0195d111514a0694094e522a94a0681291e92502558c1318173059a3fbc16796ad0e56093401c8a1f223e15d46d782cd1fde0b3c395824d00725a0cb4891b3218603dcad58d9a9b5f28bc7388a47148a4fd40988daf1a5a47240a087e72c1a38fa6d7cf131dc222cc7318f3f0fb2536c6d78eef02924942a7fc8ab29fe3afc51895c5115153fe8aa96032ba222a2b55d6ab29fe2c04a7991652a0e49ccae98afd160e2bccae294e6ad575aac8bd94e522a9521659a8ec725aa3acc8b08af115fd55c655294e522aa45ec7599571290a4094580916122ca4c9cae9950715e62bf432b8aa50d924ee42ba92ce9e1b3acc8b08af115fd53fe8bd91551d7e28c4ae288a89a9f353ca7f88ab1e1a22a2a7fd4ff29ca4552a7fd025250253fcab18a1f223d3c36a729155204a461cad44d4f9a9e3c34a7f8a311b2a28c475f915522f649ccad48b069b2b3afc8b291551b29353e6a796ab960253cc99391649a9f45eca7291549b2b45eca79ceb316024582a7fd5c511513c3655b8e751d662c048b09165264e574ca838af315fa57149675485aae253948aa917b154a521445495711e1a53faa42c8ab160e52148b292732c0657444544f0d91622a948c395a8a9ff55c4a72915522f622dca7f88ab160e52148b2927322aa2a94b0195d1115149ce5808b1524e553feab88aa50bb62a8c0b988b129ca45548bd8eb304c622a457886c915fe45848b295d32c0657445848b151656405ca7f8575263a1984331942d23d21f9c42088b51e1a582c962815529e6470c18481bca9ff580c8aa88a514624adc50f8e70aba31b2432b93b9143e15d488fc8a514624adc7385571a9ca45548bd8eb3166a3b1c8b08af115fd475e19991d6ad0737bcb418ee4a1d753948aa917b1d6643aca72915522f63acc16995711a4e2cd4599966f23ba2adc4528a2f157e580c580916122ca574ca83932715e62bf488f86570aea1b249dc511f954a453450f911ea1d73b1c8b08af115fd521658388ab1d66457c8b0903715e62bfaab8d15522f63acc6938aa322ee2c048b08ec722ca2ccca83966f2c022bf2b13d5d92c4d54e6a9c81c9039655c26a2cd451c7d450e8a19484a1eb43d445351b99146400c8dc90eaa90b5214ae84f039e023c0c3de51d1878647429a0cd3d26814d5e45588a501220994a8d93569b431b4472951218eae44829d7c12b02324ebaaf1c8a501760994a45562b914a02ec9c14fc190ee3f028cbd2050e0e480a75ec8a70532110475e4f638aea3d8a9d5ce730072422aa50c8a327423bc403d94169f5712747d54fa78a063e9a8ecd1d9116d4ce6a7e933929424eaab54c6570d8a5aa2978d2f11155512e454854927b53d4e5648acb2c6e191c99a4d4d91620c8c8414d459a8a35347a953eba7d6512c45b4eeb9a6234a469688b71f2e3baaadbc7f311523ea4a6b95b6a88351045e99196a81b0f14a06505d87de117482e4e55916a0abc78653fd9baa37346e988ad0bca4e3c9fe5415914a1f647f652d5a2f653948aa53afa75e22927b7ce670b76508ea118f6ea84f22d4a1392d4a3db229c6e88dcd109a14048f650739c521b248394ef3a6aa5ab482f542b916e1d44a15545997a622c48b3916b28b251129a0cd37054e59e2930c5850b0e18aa7cdc8ab093e3e6a6f7c0bb115609940ee93470122128c1f482a7292234fc71f91318236011408b4f458fce22d26cdc7e711694cae71d9053005a4caa74ac8b107c23a52a3fc8b107ca51fa95dc5e70e524aeaa2fc8b128be0b7c1f280511b363d1279cc1811eb536be15388b09b1735844564d93a47622d2812cab7209a55daaccd5d32ad553ce80b94f31ed136ae7d889251e293c168e78f04a8a7112c22888c0a4db1c1c3e2925724d93f167e28ed0a8b7535c8fd4fb989463ee275dc4671d7534fe45580891a7e42827dcc3351f714aae6988d2b116e0ffc7734e03ac0a473aa73c8a32b524b3e51888a511464adc8145011a02230c2876c24f0976111c8764da3866a38ec7f793aca2cf459c5e98bde9d3b49aca7153d591524f545178ebf2b023a7445188a5154a368c96793d5145e3afcac08e9d114a59a437388a329ce47a455288a725da) (ReplayFast.packedGroup 6 0x481e1e1920705be569298cd3192a45437ea208c149e1b2afc7865541a4924b7a6cac17302f25862a73c1dd2d364702ab7cb092add410e82188a4a4e73ee481b901aa6c7229c30893629ddf1ffca6b4fb9aa6a3ee28e4d54b1c6d3ee65848b111f723b5aae8d5d11ed94bde91792f69b375004a5195229e432f1c790556faa6a55baad5d535263157463269010ac9322c445a9649253e49aa790d11f1e4152462d590f49f732bc482351df8eb23ea2b0bd3eb0f7d364e45b849d07ee4412b0ac8b105660fa4b0a4fff82e613141238fff03ce07948295683916a12748e390b4ac3b58744574d45a6b2351270cd3272ba6525457952f7ab3e4bdc70c556f9622548a7f4c5031fd13bf63a68efca373126424988c0a33722b42ba919aa18f3fd437090a0a007228c80190c7237239cca104fa39162114c7d1525d8e5646cc1dd87b49f9b1254244910ca29b5aac57995d29e9b5ab47a65177978e45daa2acf7b28a93d9e45188a5256e287c5188b33114e413455188a9209652545845029914a09aca5451e59f3e21dc43691e4a527229c3649292ac03079c9944fe197923f826f5cdeb210954563ad8757220d42c645a90b7124642c284ad095115d4fd6aec91d5114d421e42688730f96421a768ced1208e4fd4aaa4daf993e20ac6504e39893a38e2a41d483115e40e44584e7d9cfa22c289fcd4f1afd566ea7290251549531615984a507d253126b0d589208d3b66048963aa9e72adca794f219c32353e5e98bdaa70722941f29382a9db3c4c8e3960ea05759bc71d4e83914a02447414e9b914a012c74d4f0f83264b226f7c045062d5376458831b07ba420aa31c75727d63d2a87fc7c9078a444a87cd0f90c3643fa845c8b11a6234bc935947ea8e33fd41329060acaf229408d9656a2bb4bb47fa915ca9cb5394ab18fb328e242f2a77c8ad0bca466aa91caf111525004a9190371612411a6a8cd51289d434e78490d29e1b558c9748ebeacdb411c9748ed0ad1722bc1e9968aa3f722d42299628ac0722c48299648a387470c1d183a928b95156028862aabab57544575233893a0acc9194f9b83c23e6ab32c49d2cc944e62f19138ad0b229c42696849f470acc1f48fa2a11f423c4535049a0924a427d1c8b120a63e8c71d4e2d84c2080c04290a0a41322dc26296ae9aa742f482356858a025a1274cc0511d31400638387c521b156f622a95bca91b52348008ff50bca417a6accd591aa53afe75f95631f6651c4ac454f3a1d62afc7d99025154a5622ac0d1472a6a41345525599a2b65662a7fcecd2d1a4584b5594fea2cf3b34b469161264e53faae6d5cd116952d6a5a88a29ce343ac7384e1997ee386271bcbf71c6d35fe5fb8d7ea88f511c8b3511fa88e2f82a22d44522cd45dea228be09daf2ca476b55239652548a73ace7515fd372673a8b009d6739d4759517ba2f62bfab46d17b16013b368bd8eb2a60b4c147664ed1a60a3b428a3d30515f95396a729146a2ab53948aa4ebf9d7e451a912c80f24495a1e0b99686a66f4cdcb4651b7a36e22da782cf05116d370e6e18dc8aa274cdca894fc19f8222ca7b1cf6311593eae7d588b4a81b0b3ca06530fa61e22b28e8c33123a14d0e9a188aeac435884451539790e64e5ab37c2d32cdd4eb619b93aca59f1fc445b51358ea644d2a08d411114536ae6d588b6a1db0f4487656a5854e5a9270dce1b11555706ae088aea6bf4d7cb5692cf26be45dc3f888b72ae22efc88f81dd2382131445b87e7116a055445885e50e4220fc864511fa23e53948aa917b2b022c04a7996ab241238b288fd2cf26be45dc3f888b72ae22efc88f81dd108e176c45896ad23821314a2a91e920a1447e88f95c51155447e8bb935f259e287ca72915522f61fc445b9571177e229488f9603160247ecb5594e92cda173442388b51162527c8f48f0ca3f71fc445b92cf26be45dc4528a1f29ca45548bd911f2c0653cc13580bb02e60934ab88bbf22c638b48708247098a59b442385db116a527c8f488b124123c364528173093e0554af18da8a2ef287ca72915522f62a8c8bb94f31e1a22c44539571177e1b248fd865716125394551917722aa45eca798b01264e38b4a77935f0d661fc445b92cf25da198c33086b52116524ca314f0d914a28c495b93051e1a53747165463943e539455191771612518c4558263114e1b247b888b10f6e5a443da8f3f27d6128c6f78d3f145e4c145238a451e1e04c481594eca1171cc4397908aa3f7229c373857523f54d7e50f935f29ca353cac086c90b9a3c826a7d4e522aa45ec5998d4f0cae179480c535f966653948aa917b114a28c488f92b72c0653cc6a78e870cae55ac786930526be2a92967d4e522aa45ec55b8abf2c0653cc9678ed911614b3e5998d4f1d0e55ac78692cf0cae358276cd4e522aa45ec55b8abf2c0653cc76c8a1f2b3644fc6d79515145e5804a72915522f62adc55f9603160253cc81493f51bb655547b3914d154a1b242e68fcd16124c9c716925d16222bc457d4ed99e1a53747165515a9ca45548bd8ab7157e580c58094f311565aac32b8e2d1d9254545528ed89b5f53948aa917b156e2afcb018b0129e636bc3f888b72c02477489f959b049a00e4b5694e522aa45ec55b8abf2c062c04a799571177e53a4ab796830e42179437395b92ae6398c9f585851b26))))) (q (q (q (q (ReplayFast.packedGroup 6 0x507461d8c292b3e537c87081bb048d387e9f988ab2aa215d424e86e30cae22bc39087c5107e1c1cab98e6325ea43643aa87db2646387c7368e611e8e399c86451839bce22ac32b8d8a9a9f22d40a59499a93242c2b24c7f1116e22d424e88b105661184390883f2ae6398c3aa8f3f1cda43248f4814b25ce44baa30d24b0fe222dc45888ab1bce1f9c45a88a31ba64fcc2ba86e30cae127415983e106820e2c7309461292622bc39087c5107e1c1c86c964920d21f6c70f8f471cce479aa30cde711565544a308fa8a497229c4558de70dc6195c2ba91cd18fe22c43f387f1116e2a9499e8ecd206e2c1c8af88a32396492c6218d4f1166303c8c196ad1fc653945de968d2d56459489d51839156379c32b8d8aa2771fc445b88b111561b8c32b8575239a472c7f188af284220fc3908bbd066a3d6445a849d056611846489037160e33646578c210bca1fdcb54956117a644bc310861310b62154578957915f62c4480d944529be3d448b794092276567c6148c3b283a4e6c64b918325e6329c650930d10163d0488c87c32a7d44ee5f4913b1bae520c70f904521993f8e01c8fe3009a0b4c94e4d4fa496229c6f3857511561b8c32b87e7116a1fc445b88b1253e228c8e591cd093a0accaa88d4f2d5a130425d95670fe222dc6a784bb098222c4b5688ab1bce492c43b93f32aa2229c2ba86e30cae1f9c45a88a32396473424e82b308c21c843e2883f0e0e55cc73192f52a7e1d543ed87d5257a446473691c32d5242b48f4938d225e209c7a05567915e00e474a804d1dca4464ad088a700725ab42ba88b5056611847318f3f26464af48e193a92ace3da48f4948eaacf3c4c1729566a6b34f14770902a9a9f379c45594611a9d492e6f388ab0cae1fc445b84c71b15353eaa88fa8a36346c46a78c289e9b30848b9916f18523d646068f209a9f353c71b54619b9e37442f69460acb334ec69c8d33114602f4b2c4de7914e22c4452805107d2379cb568f4d04d6492c9ac808d0fce22d4b0a88b52d4e1fc445b849d11620acc230929f07d2014495782b307d24774aaf8f1305d60c5a957d2af0f8a1c1c41f90d921324a543fb948ea55f22cc19a87f711464264a5b92aeac2b585445752598566127492c928a9bcf22ac32b93fd0dc246ac7d455b1a96e56c28e9d3fb1b5e230a872c4012a154a6e94d90e4a2bb02241cf938aa15f108410390ae9ab3179474f4fe3916a4a7ca934ddf9622451c8c89534ab4f1b14ad34dd99a7a34ec73e4dd79bae3764a414ddd9bba377ca41513b9a6634d473e507ba0f644ec7f18d9ea6c7374c9675001a00222ba6e9cdd3114e210436485b126c550863e593969ba71f9c6e94d8dad1a36348705649916222d49199648a833327c65093fb261620ac94d4dd39ba64bb4a0c9421115607746c55647866a3c249c55421a83215d4a1088af0e4220fcb2388b3116a374c97688a30dc622c46ac83f722ba474c8ae9419116a3564a1088af1ef6379c2f596252501474e8e990191de607740f381e52656187c19e82af283e55e49c392df240a3f8c7e586751be23ddc7be515d916a35641fb88b108c2374c97688a3283215d437191cb284222bc390964711663dec24e83352c4a52dc94f86172032457477981e726563aec7ff9053087e10ec9b99469276a52d43db94c9271646cc6ae8e3eaaf31a7cabc4d59a84222bc390883f0c2e18a441c54199ba64bb4a0c8d591bca15e47d44d598c2e22d44588461114a508445787212c8e22cc6e992ed11463dec8ae90e70c4a18a476a91e91b2a3bccab081e703ca4caca658d591d3a414c19e969128d246ccaf554199156077430b87f50fe618949c7905eac0722c445a9233253e580a6acc8a5257239bc08c8ef123df052cade54219ba64bb4a1091ef1ba6591c45988a3116250842ba88b5278a0f4c01c92ed0dc6472c6ac861720323bcc0f29418a3df22ac0ee8d8aa84322d4b0a88a4ac8f374c97696471ba64bb4451942123de3dec74a88b4a84322ac0ee8d8b1156078c45a88a51162533ca105647915e20fc3909647242e3aa46f095511f513aa645581dd1b15485e4578721107e591c6f087c5242e3aa428c8ff72b6e3a9aa10d1c71caa473a8f7c8b52c2a2292a67c17526214fce365883d27e5374e6e987e7299e22bc8f788b52c2a22928f7c7e7116a15d48f788a3299e22bc7bd8e9511565084a774e959162118474a85750566576c731955127d215d4aa888b108c23a5415995a11cc63cfc97189131e35576e4588f3f2bb64b8a6e9c8a70d9216c44209362a32358d4ac652fd943e42f44519047267147be3f391eea38354248e052b387ee4aca8f7c8b3116a1274a5854cfa99e1f9c45a54a58f8a4b92a10d6ad238143e645586570aaa1a7c87c54cfa99e5084455849f294a47bc97e8721114622c4ad491911ba653828f7d4211156127ca5888b2a94b508445888ab02aa1f9ca115421a8425294458849d0566464470a91ef22354bf66f292fd23d254528c8c7210c524562a10d4a52842229caec88b0a84320fca6783f728061f1438388b12bb2590c6f894211bc23a9c28591911d5215d4a319572a94b22cc24e94b09eef4b1c4094e538d8a1b5c34d8e529bd715e48f04df19be237aaa58d1e90fe23d22a67c7f123d25272addcfd92b7535864538aa3250e35826bacd75299d) (ReplayFast.packedGroup 6 0x47b42ed90f50c1e3ea43318deaa1d322bc8748d4123f222c4a2d94790aea15ec2bc88a5299e3daca785479915e43a4a2d8039116247e44558de71a8251e4459874d1dee1f648c193751aca398c126969b04c60774a1691b30e56431472387ed283639546a888b49def43a48fc88af28b622c445294cf0fce22c402888ab04e6516c2f28d41116a127c77b96190c4e55843fa942d1c8a5832a78c051115609cc45a960d11560554a78560dac1a3bcaa3cd45b116217946f38d4128f21f648c186e70fce22ac0ee826302e622bc45a8155093e1184a278ef71fb239847d78dcb0c5256ecb518d3ca8f322bc1e9945b007222c42f288ab1a8222941398051299e5844a3c87e71de534f669e968a9de722ac45a8e5502aa127c230817103c256eaa2dc5e5114e210484786130c1e55843f987f50e5254dca2d4e55916a471c72a8e3aa3f322bc6f3865723f200e437085e50fea3bcc80c95a12a6e503c9e395971de9406687485e51bce5584314901921d21794ab0885b10aa188477688b10fea47e4457963f11664fcca57943f271d52be6f3874d0cae17943708ef31daa5aa473195bf1e061f64a57887f0d42381a80cc8a523731f649ec563f8bca558442b88b10cae1b847798d4107a654a4b1f857b0af23ea2b1fc11d023e4f14a67805108c200e476a95971b2a58fc87695531dc2549c26091c702a24eec93d81bd038a46e2776c8b50fda22bc8fc80390cae379c776942d2a6e503c9e3959711663c4476f94652d3640644524eed916a43a442b9560a3f3195c87488a70d92176c420908f0fea47e43098eeca1d3350445790e9237a1f9c45a845507ee4c240bb88b100a258e43f388b5261222bc45892b3098a43a402882d102ee110401c84551bce195ca4a86e126c24ff4ad095ef0bca1fd483f8ef3279251449ae8d7d23ee06bc7658e8aac7322ac0aa849f04e6582c72a91cf2b754c263f388b521d24c24455963911623b74262932e9dbb01444558657114e1b2422a85e51082423c76e81510dc241fc13595ae9dbb0fdc45785e5114e210484795d911664f144558657237a379c71d8edd00f24cbc7f790cb2cc23984370860b20454cbea4a88a6ac734c2445588a7031a5252984c8a70d921f9c45a83f7115e43a48de845502aa22c4aec8e550b9a22ccb0893091c7658e4997863d225543a66a088b1114a1f9c45a88af1bce43a4959913b098a466a874c7e7116a0fdc45888a721d2414445550e99bce22943ec93d921d2374a717c4c52b2144ee2ba87d90bd620dc2f693c90f654f66452857527b13bde45581dd116a0554131846102e601448ee8ef72c1a56ea6f3d1e91bce44ec71786c90b62228c894886d26561154a8487e72d2a410c8db8e2ead2b22ac1318155094a367cb4a918711562294b2b809127f1410e99591291c5e44ec82187e71c5e379cae296031149410e455815503ba461c821532ba2521fa445a5129a25244ec6f388b7265612743f393931c5e379c6ba88b32bb222c29c9c8ab04c64d2c0aa939303ba0e147e94d75916222dc89d932b22525a840f382232d6a122c24e83351aea3f343f388a32a1238bc6f3818d2cf6414c96d8dc31b6657146fc88a5205203c474c5403a3ae40aa995c7e7116938be3f88e2ea383392c97396471e7e39846f64e2f916e1f9c45a88a7225244ec4518e2f03ba4702717d13b0fce22d44519509116e229c6f388b1253e38bc1a28343265538be71788ab0dc61f9c45a88b71bce22c4b3d929f2c0644ec4519509114e093489494032c9e364c7a58db70446079c75d964d20a64cac21f843b26e638949b194d1255222cc8e68e969c5f22dc3f38de72c062292936c8af066a4fac93688b2a253379c89d84c528e946de36488b70cca46dc8fc5069a57a4b04834541987d201448b455a99d6645845788e74a03b47cc80e513ba30644ec45195a911613a469fd8daf1d22506289dc8ab227644a496788a51c5e580c6f351298cca1b8c2f291289c5f1fa489d50e98cae1b8c874513ba30644ec45195a91161420664f8ca1250a109cac6513b916222ac32b8de72276420445288352031420645b83e900a20acc22a90811c5e1f9c94f5259915e38547d44e9785660fdc24e8e9707163dec730906924b24dca792c43f1e4937ee6fd8594aadb2bc4ab64e1f8cae1b8c8e5513b8fce22d284fca1f21114fe69fc909ea4973a644524de79162379c3f3924b0bb61b2474f85790af63ea2925c8ab23d241426f3c8b11bce1f9c8f49050a30717948cd54618faa1f0c3db51b1984246c28e6cf3f07c2398a6f3c8b10fce1fc445b88ab1bce1b8c32b88a70aea473445191cb28c222cc8c196ad1fc62a9499e946111661f9c8c18af122f65aacb56924b1886303c45188a71156379c63f8ecd206e2c1c8af8bbd22ca539489d51839bce22ac32b8d8aa4971fc445b94611166228c92587e7116a12744589183256a48a4a5851839156379c32b8d8aa8c3229c6f3857511561b8c32b88a32396492c8e68c7f0fe222dc3f388b5093a22c41598461253e3244552933d19b232bc610955129ca5a34b55946118862f4c8c196ad1c3e1274159833526b21c843e2883f0e0e398ca9f92bd06ae0d8c8625359915e00e49ac4e1f981a387c81c935f00723a548b5804d008e3d4477291192ad259245df8d4f201e45bca0492352736)) (q (ReplayFast.packedGroup 6 0x1c8423094b7225e0acc5e9924b0fe61fd495691e5066a1274882926b188621042d88c7f181e4bb46488ca1102648143818deb1b9a155c7e392a52792381487d93cd244a1a8434f94832b1a287c725850322d645547848f5122f64af49cc96ab145e37b4833956b1ce21bcc82096690f863d349248f7521e632ba6f5d1b9115a22cc0f281e71162500c4578deb24953ff64158827101622bc84387f50fe622ac7fe8e810f864b1c8d89578a1e720cc87952a5a49646e445681dd1156155c45a88b105661184459833525da127483692a51e7e1f6497394d9008e4e9c84c4fc79c5209347e38e1121e94a9692591b9115a077445588b3066a4bb46de92a4a5d34ba4a7252a58aae22cc952906d2bee433a70ece29049a3872935c8b3237222b448281e703ca22c493592b49a5f32bc7ee4e81a85a3a0285cd42d1ff23a02ae6c4c70fb2598aa54cca71fc948de731856f1f5146c636e86f3118546d62b991b4a2ff3f948bf55b1a55a413aa5ccc7f24f1506645a8493220a36dc7be517fa2a645fab2bd569025e4ec2740d2ad1d015126a248e5e9bd74b647d4524b8fce492aa09c7c70da6504a925d24b115e22c445a84611bd646e44528f83114e22b413580bb108e595ca0c85b110ee1c1c8f48813294e44ba925c8b1237222b4b3788b508c2229413580bb07d2506492582b3253e0234772902b238e3c4ca5c95b09e9b48bc5e38f4d17b65024aa5917d236248da6f5c7f10fce46e445288ad04d602ec45a88b11bd6130425d849d295247a4ae654f1a9e242e26f5c8b51162118445991b9115a229413580bb1bd6595c19a849d056634bca548f0b1e46036406e82512776573485b84730296434a697c18b030e22d4452826b017612746d18d2f07fe0ac4762924f0916440c73793bb07da13049265103836206cc88154f187660ed44605383914a02f49c153ed86764fb2b3ecd392cf94ba697495769b874544797517fa2a23b3aa48d537278e50b26ebcc251bae54b2738cebf25d239c2ae8d185194e57447675237a30a507491b8eceaba33f748a85237a46e45429d1cc8327453db64538f6d2ba252427d9cabf1f65468e8d18ca4a7374e6c8bf53a3a73632628b0cc2b187945ce6149172a2bf30a461e4eb39d66457a8add15b22bd3b367669160a9433acc8b0518599b246128a9ccd922a5454666c91509c631ecc71887b4a0db3c4483654039e26500a695cd2b2941349e69393a2ad0f5a1c4535579aaf222aa7e6c3351f995a166e69684a54737346e792a29b8b37146e14f25896e3c928c1d18311593c3e1718f0e9c5b38b44554f9b9f3622aa982d1472609475e16691d6acdf349cb3752f7a5ee22c28a3d4e5228d558e3658843282539c673895629a832bc497e51b98fce46e2ae6c8b527761184ae6814b24f541de83b8812a1d33d448b851b9a37243a46a094f12b22195c45591fd2305564645891e92b2253c42ba8de70fb246e487488b123aa22d46a086e31c3e356c2f28d8b25de4d8c7f6908b2019564682888aaa9e346e487488b123aa22d46a088a529e2195c3f987f5271e422c2f286e11daa4bbcac8545b86d2573a8dcd1b928b557467b6864b2ba146e687491b9098635028dccde7237237a4b218e8d114937a68dc8de91162576445390e927ea590c4529429240636449349182a37346e48cb8de9080a43a420388b30676481c45851978fd222da8dccde9116a0fdc6a04de98fce50a482888b0a1eb43d491f8de8a3a31c144168812ac873504b2191d121d246e4a148273017a379c8cb88b128be0f9402893851d1a11646a296232bcd465e87482df1161590e8e890e9115e590c45851b9914e4744aec88b0a3a350a487491d1116550a6874942909863502a14c8ab285222946f39363237150a6a1490e911625764453919705be379c455942b10ee0f94a7190f91bce43a445588b129c60f94a1495d9114e465c9fa962705be50ac43b83f725425974a4b88af0f8a4e5ca3f93852b221c8486c8f910f1e52927c8c8ab0cae3e443a385af102620d4ad38e1aa1f322d444490f92c8622bc3e29385107e51ac92b85a91f22476c84684ff1dd248542a29592ac874fd4b2184071dfd50ae45b88812855386e4558e1b0dca59caa14c8ab21d2379c45988b129c622949b191b8a9c70b7ca719428a1d3379c874942123da3f6441f87211a821f9c2f291e90fe61fd445a9561271e22c496286270c42215442d96911b2a58643e287c323660934b4d88b32a82404cb058155093e098c0ee969927b258846d455419156195caa04fd98fce47b48748de71fb241ec2ba93b72b5a22dc3ae876129ce370283dd1ed11623f6445a8155114a519c028827320f60fdca73960b29e256f4a3c8ed4a0f73f644528273116201448f688b502aa11546f388b70cca21b43af907b2b7a02141f48d669fb347b48748de7115650a432b86e11fb21f642ba855d239656b4adc875d0ec222cc80e84c52d36374cb0991a90fea39cc95f4fd99fb215e42bd8fa89fb322c4452805123da519c45a8de7115650a41fb86e10cae43a48e58fd92d3609ac3908e2f23f25a4416e833d299646cca34962123de57a27ecced511554f6645287d90c524f647ec950f2135539e26294e6a8f315d49aa948aa3f3379c4598e150e9a55cc2bd8fa89bd7126413a905ca3db43a445386c90b62) (ReplayFast.packedGroup 6 0x22d2756cf591d593f8e8a38b109f031294171905302a6509a906d02d29f942b624e808d2c75479e8e396a0a6334c64826902d154a479a720c8890b761b84720538d95e2574a8e1c489092e36aa9b7c8a5276255a412f812326dd5a5e8e39696a667467c999567f9eb2388aaf8d5f11161477e78991de9d37033c74d4dcf9ef618ca8efc04b1e3d444e7269290ab9b3fd4a2a566f9d6a3faa94fd1431b1d354e55b8d52a4df179441d8855293d354e4538aa3209a354a76bd01b1dae49bcaaa9046a99b39ac1e594cc9a934e6c8c08f891921492e3778f2aab374554acd4e138d3e384c87e530f9b924c9a7d3ce752d553ff67fe87f1116d3db609790d0a023229451892b7260944969569124abff229caff90111eda19447d34ffda3d21f9c7fe930f11621ca49259051115655447d4530f8fce1fc445a849d237222b498784c709763ff46a4924b1162414494f84611f5644bca5b82b311565544b378ffd10ee46e4456930f098e12ec2608d49114e09340b9924b2b9a1f14383883f25ea444ca9f91df221a1d546e785732cfe473495e8d6306c24b348e19381271a42b2b37c8af2cde3b948868db7241a25447c080c126aa3c4c3d991cd0fb24fda7c0cd49114e00e494f91b9115a09340b98f811fc6069ca1b90ad2bbe123a906c8ad2cde3b941598461093a131c889874d241a03049aa8f13239a4fda906c8a7007222b425d84c1049a05cc9068f81034e42ac222922b28fa0f748618dad07294c3e8dc8d49114e22b4126930f11563ff492591c52aa21ca47d451c5a372352445388ad049a4c3c4558ffd02e6492c8e288af00725544a0187570ffa43fc45a849d1162524cb37929f0566118473c9449291e44447728461093a22bc0f38fef1e264fdc83891cd1fae4c52888cf23222206d49aa95db0f653f5e9aa934ca8071f9c8dc88ad238a22bc4588d49114e59bc1268173116a4a7c24e82b308c23b94a018fd7220a476473c9419291e0b348a49549114e111c1749437091e462475190a5035251741ee8316aa9306acaa451c58fe23ff48e28ff3066a496443b883f1c8649b4772929f11613fce3f3924b237222b48e288b11fe603247fe93552b4635244538707107e1f1490c8c430182031443b8c7f166a38745528f83145e3afc126930f29fe5a34b55956b177a511445a8c91253e127415984611dce3a1473c8f7d2832523c97693d51cce47fc5e39457223e44fc5e98f4d11564c2c37795789e9b3d34657964d1eba10fc1b58da52862463ca1b4ff3907e3ff438388772372352445388ad049a4c3c455817324963e047f9942f25da1f1490c953f0fce22d424e82b31cf23df473381a72af242b4963938ca38b22c47fe87c524964bd48e287e7249646e46a488ad29263ff49aa95a3018259bc45a929f093a0accaaf84611f32523c17882932d0e473471c51c5a37222b4b378d49114e00e47fe824d02e63e047f89149240a0bc443b883f2a9247140d681a7227a51ac7d54ffd8fce3ff2815d5012ba332bcae84ffd8fe23ff2a01c8ad02e6500c8eb966f01823fc27fec7f7237222d44598d49114e12744588e791b7a06dc7c04fd788ce3f5a6a4c7e70fe235228f3d3052801352645a8d4902aa479c4584d499a92492c8dc88ad1ffa0d141a188b1253e40ac45787210f8a4bd27fed1b91156352492595511ffa22d424e88ad23d2441c26391e9116a127442087f50fe650b47fc92ad258a398c4588f3f0fb20acca5b912f1ac64b9c02395db21324a548004d49a3d235227d8c4bb09163ec27ebc26d1fad35263f888b3237222b4458929f0fea352492591b9115a3ff44598335116a127488387f3116241444558461225e52dc159929f0976130478a91e50b6235b41598461108222cc19a93c328060f4c7cc8e45248a449c03c8ff91db652fc023909907ba0df486790c1240a04b483b4d6d915e35b48bd92d9213945ee8dc8b351c3a2bc48bd96ab2ad62f4c5de94df249622b426384c50fe61fd495688af28c2421c6078ecd22c651647a888ab116a0acc6218caf18fe127464887b3282222cc19a8f59181e38143b090fd279a308434f86a10d46515c8b7959f2812491ca0e95012302461479791511fba329c9fd930b261a46c488591c0a82322bc92592d91f513526390942d115e3914a014d6d88c23cfc3ec92bd29b24b9c1af8047213235b46a49410ab471d34ad14ffd8ba246e445681dd1156079448292ed116a12749258ffd22b6554443b928f23d21fcc3f887f51f523a0472192c71dca493c8ec515ba3d21fc48ad4ffd8fe23ff443b91b9115a0774455924b2aa221042d881e5120a4bb445a849d23d21fcc3fa8fa91d02390c77291d9249e4744409922d240a43ec8998769285a575416688b09ffb1fc48f4915a9c3b4cf48758aa31f0628ba8adc5d1116622d48dc88ad120a07940f388b1280622bc8438721093a39e47338461296e44bc159924b0fe61fd495691e5066a441442085b103ba22ac976915b101620b4413882b1c3a3ff46e694332792381487d869f0d4648b49c0910b1eaa47043e191b0a867492c8dc88ad03ba22ac2ab88b3116a20ac41388af11620acc19a849d28664a9496383591be23d5428192bd0f8642148d88dfaa2b746e445681dd115640dc5788b0722b62cd445981e503ce22c4a018bbd1d8e22d448288af210e))) (q (q (ReplayFast.packedGroup 6 0x93494c92dd2246066c6c491a89f43229c552824d25ba562421d8fa12076411ca7e8fe11bb238dca139409283a54048c0953f1fc953e63fb87f3221a4ab4a308af1244e5004b2888a7154a0934ac4953f1b5b3d6461095c31e425024a13941d28fa54047a79181184a461486f8f2f29fa45446d69046aca31c843f987f711561bbc96c90870ba23ea484e95610aae215442d943b24925942a9fcc0f0f8a1c1ca9f94f89fcb2adc5179589208e53f464888a51886437c6128f4f2a7a49e48d09153233a3cbc8a88fe51946420450f8e88a4a3494420c91169ed71f9c45a52d7946253cc55b93d11fc73f8c96b951e9da32adcac48fc51bb63b4275fcebf24c6547a7d3cffd156e3e9aa7bc2b329ed561655b90bca69f22bc41f8721049a21dc3e2874d26a254fc3bd91e9269d54be92392892a5e56129a7d6b506ce494aa7cc36706de431289bd4f3166a44da84fcb0711562adc551909ea66740dca79922728022ef455b8aa3143e422474490df266653e27fdc8af109a1c1c7fd5015916a114c80a55b38a0656ca77ec7c51df93fee45787c51df63fecae6c7c50a8a1dea89bd4012cd244dca51522390ee1f143839222a8835a1497f4fa7966a55ac5788fa69bb347246ec94409ecb3d94ae6934e9fd755447f58f6a9fd33fa44535221a44259140f78e64aa4b30847ac9524a94753cc55b88a715464134ac4951e9ac328bc55195891ac24642943ca2f2b12287c45292fd250e528c8c894fc9d7f28bc75f8ddf1149464651788a5208e4644b365341915607741f484a32a364d0471f554d91620114aa6566faaa259bc7d454a1a5d25282ae8cdc929414ba69748dc89e1b3c346e44d7f9eb2308494492f71afd548ead59522acdf215cb375585a83a5614ae84d2d98423d64458903927e13ab68cf967f1d5951f6a0e947c9cf71f5c73d547d9cd251f28f3d1dd2afa4f148f38d271a5a502a74dc2651d354e8e8e493a2a73b4e748a85315960e489a7ebc49d116243b419a957d274a4ae2b29d3c52ca55a0657895aaa74745f4a138e709aff509ca968d7ea7374e6c9d196809f13323c7c45071a48e379e8be8e71a83a5404b40d18522e63f568a88f2ea7df38dc9f8928927de3f549e794009aff50746128e691e9e51f29ced173284e4e7286fcfe121bd52aea8394ab1afd40ae76092889f1331fc7c4902a9bbb54440ff4dd99bb23774b404dc788ba371a760cec11ce255bc99b8b351bce2adab52c6e729ae4782700d54b233e38029cfd39f2692416cb524e019922303c63f8e009b8f099c6e34eabad5a36f2697d60f1dc934ae458844f063a420a825c7a71a915a368aa8e712d1a4c9c5848ec11fc63ee4816901aa0a322c48cf8d8f20a22adc8255449aa5a5124b3f8d2aa3474a2486a4e019eb23d3c93c8c2125ee4674a1391a11c02468ca8091811a5e3aaaae8ce692ba143568e4952d289259fca01514f9eb2541a755ceab229e3cba8dfd1bf21a944466518fe4a8933d648744d2ba81234aa815d17d205534ae8be8d2aaba34604ae854b9a23e567c923941d1cd254cca968c251e9e56148c0918529723b3a73cc361257943fe57888a92a46544c59a950d1549370e6488f5922e231fc7348dc2a8075024a0e8dc2a38b5074999947c9b5b3d4c8b9547dab0a46048c28f2f29734544a5c8d2ea16f3d44a04955ca0a7414c79750ada2a2388c9ce9172aabb3094aae91611a6a34e4a0e95691b8754049cd916f22e6370aaaecc2522c25074a809181230a3cbc8a891731a5e4a14aae9278a9f353e4a9e567d866a364a695d185283a3b3c829d50122e645426a4cc2522c25074a808d49230a3b3c8a891731a5e4c348299278a2af544c8a18bc922ad34a669c8d291a554ba68aa92e92b353c36a7990eb1e19454e65491529a5f32a46974fe599523f928b7cca722a545ce6538d2ea23f2f2488f4eab995e3aaa8c2ccaf2309453e657914e9aff35fc8b94f519ea245ca9f8d3f122dd38de6bf916ea2e34fc48b855079afe45c28a3d1472a0d54d6a9a9506a883510471b5319a882305aaa5d54b182d58beb1788a29b9f3fd40dd8dcea33346644585581ab024c62720c6571c815a5eb4b88b6a74b13049d24d6f898a35ba7c0cf811169384e70988a89f633ec445b4d339a6659f2b36d66d1f89504e42294129f9b3f3445b56859ba25a12ac0ce712b0142a62638e62a74b09bc6e252b9916247749e292b924664e641f482b327ba38ec1cf8399073a439476d8e3f274a011401b90a92132048c81f4e5d90b6397291cc3f7093a0cd491c91d89a4f0cd4b5090750802471c693835f215959768f8965c9b0b22d424f83e9056602441cb967907320e740a681ff0402361481f90b6a2ff127c1f482b30122546cb3c54cd9f8653349d84f57916621dc7ab553d9922321464a8ca92a7a45fa915c8b511620acc1f494431efe4fdca47891325ce011478d53f7916a523c9fb4d6f87ee571aaafd23323ba557a8efc0911162477c1f48d6f1c41477e45894c724660fa476d91df1dc942ae45a83f7116248ccb0284532c1e3e8a7decac915964e7c7de54f1853253c26f7cf532095556615995591db637bc71f50498c6e18ec8244e719ce2566aae3c2d12b8d4f4e4558b07206e4f4a829d27f1e9d3a6e74d88a49aef0b8c6bb9052a84f30847ac92469aef35dca1355df8fce) (ReplayFast.packedGroup 6 0x36f459a9689115e2adc4558b072cfa1fd43f9959b25d24534ab58fe9049a48742ae87d90dde4ab4827876127924afc73ec513254f39ccb0991a8a43b2cd47fe8ab7115e5a24b3e88ab0fe6287c974959b229a55ac5de903727a22c1c51888a5256e3f8ca0091771fd209346de94cb1d663b1ca2291e90e42324445a8c7f116e310c7e696b5274a122c578966d29fa3f8490e88b709160fa445a82b3093a324463f94431efe52dc9dd9679254e021c60795691cfa435290ed5610bd2179c785909d1fea097c90e93ff25864354607870724464d3a961cfc32ad24b0c6994fe9977a3ff455b90371d663b1ca2288af0fe61fd441f96891cba1c844538aa31fd2421c2e8956117a62154a6f95ff1aee2ef44578ffd17a640dc82696890fea1fcc50f959b2b0a547ca0092890e421744ab0944323d220fc64888b518fe22dc6218ab7114a28c495b8ed321123764a83940923ca44bc5789199263259fc8e28c0f0e0e1d348ff8ffa9aef1f6495692d92792413a954c7f50fb2229c96c93c9209e15bc7d4510d916a42d488693bb255159f645a8453116e0fdc26288ab1ffa36f4b4488af066a1274a11967b1ede59f47a58fcd296e122c0f281e71aee3a940ad8fdb0fea4bc445283e9274a4eec75794670302499c96e8f5d1f2a442c69c88a911561a8c109510b915222ac35182109f2b3e541ac836522164e248684eaf9ffa22dc45a84c5115622bcb4483f708a63dbc19a8f4b03ce12746bb967b03ca508ca5b8ea502b61fd497888a507d220fc7578fcd05663fa47d190832c5a51a46da904508514bc697887d90f0a413c3f992acab1b213496c85cf0a022294a1c9330ad131f9cb445263aa6a451cb1a9262ad1322c43f89688a4c7498cac65689ad1222d4a6288a505664b047a388af094a2ef47fe88b703ba0cd46e38c7f1f6220fc3fb87f30fea3f34b5a8af12d4a56a473c963cab53303c58488b5298a28bca799227114a1c843fa87f3255a51843fb84a5116e0cd48ae8ab72b523c349939165056632447ac8c2118862f4c6d68b350bca49bca1095612886216c7bf948f1f6e4944b498e7d2036570c6bf90ef143e3f126d6cb09116a531451794f3244e129445b833522ba2adcad48f0d264e45946488f591842310cab594452b8636b445a94c5114a1c843fa87f3255a51843fb84a5116e0cd48ae82b31922310c84385d125b25584a70944310aa216c607948f1f6e39f48834dad954a5624abf8d7f1b5a579458e56a5916a531445292ad114e4b645e996a5166a4fba960d2c12d113ef60a98e3aa58322d43f892089e8f22c43f88ffd156e5a2445a94c5145e53ccae88f0d114a3d1c81b88af094a3d646108bbd116e077419a8dc71f6253dc8ae883f0fea1fdc3f98fcd255a2bc4ae9916525821794ae28a1f1e3a2f4c4538aa5217a510ca1d8f7f1f7a56aca5b81f124a2406c87f8e7d2d264c8ca6f93f128e54b0645b88b5094a0cd40ee8fb129ee1fdc7e692c115e25ad441f8dc71d562cd478b824d17a64fba78bc33503ba22d415984a51e2e17a478e9443287652dc0f8938b2cca0d541af8d469bb7376caaa52c1916a096c0f6903f1f554fbe55b88b5298a28bc78694f32ba655aca6f95d122ca511425288b7066a4574452872119223d646108c43114e2a8c82685d125b25624a9195ab1e3a53849f79443181e52dc73e8d7e9e8f5a2445a87f1241322dc1fb9208ad135a24458547399222ef46218d7f181e58f645787210f8a3cf4a708de31cc55a263f39689115e58f49dc4e5f8af215ec72f53b9a4de22d415996ad1156195c37085e50e421fd4a1087f12ac21fcc3fb88b72d6a510c42d938f066a1274a5b8fab23c24ee473388a71c5251cc19a88ab28c249247a38e612582591c1aa835f250551ce4529473273158f6b1e88b52bae1fc488255d7916a22ac7fe84c5093a22bcb4485e50e422294ae295d7114e38a479294b1114a15d445a83f708a652dc262967b2846127419a82b32d5a07940f382231aee3a946e292dd25f2057c21d8f3f231a52d43db838f2366357475056898fe25a2445b83351ed60fa405d8bbd1ffa2adc4559037160e3acc59a8ec7115e3d646108c430566447424e93a5222a31fca618399220a1fdc3f3910d1922122ca6c835f06c22bc46078e752d5655aca2295c328124e7439087f30fea03dc95694612ca24c6c453539d94624dbca79917d244e4614a008f2f1e424e72b44c7e71169441ea008d7ea20b22dc24e83350566445491983e90176114c26283f7220a441c1ac81e51eba3c3cb4494c09ed71fc44558ffd166a3dac3fa88af107e2ef455b9037160e3acc7638a2f1e1a53cc8a6956b288a22943908c43116e0cd424e8c7f0fce324475594f91ffa3dac59a88b7066a1f9c7558c9118fe127445588af107e0acc5de8ab7206e2c1c7598ec7145e3c34a79914d2ad6511445286ef0e423d646108c43098a508cb3d83f71ede364c7a592d3226e3f3457892ed03ca079c6bb91772af23a940ad8eaf1f4222dc7b58b35066a1f9ca118ffd093a0acc1fb92d3098a3d2c0f28ea51e6609ec0f38d771b26122c5788fcd1d5622ac81b8b07145e44dc229967b192231fc3fa8bbd156e3acc7638f0d29e64534ab59445114a22bc3908f591842310c82692d929c2303c97c95c31e420f9ca049427283a54048c092512666)) (q (ReplayFast.packedGroup 6 0x5a8491c849d1af658040178f0f25b64254b238e3f25ce10e46af83dd07ce47aaa4bd69b11620b4445b84c5292e22ccb4d88b105a222dc26293e50302064c0c88ee5269622ac3f388b52cf60acc24e8ee72266364c976822b042e48147cf88410b624a3c40991d124ee556c9c05497914e11040c0900b086d4f96b4d88b105a222dc26287e7116a59ec22992db056610f421c93e51ffa5a6c45b84c511621f9c45a95c72cf616c416892db292e22cc43b91d118fe508c6bd8e6705661744610931f177e55c46218f2b206e2a8c99e9025116621dc6488c0d177e22dc2628b3525da07746c69669251e2c1c57894451e423d446a9940929fa437c6129161283a54048c08d8f233a41f4a9e91a124fe4de49c094809e573c8c7fa883305a218c479592911ef6393479b53e5915607749f28f231b6e5374aab4f379db63cda98fc7212d364c7c45888a7116e35bc3f388b4a7530b444538441030200e49d488b721da09341e984c5086e48448eb8fcd08ae562c6c393011cd6230417f83dd264204a46a58ebca63f4c7c459946d116e077426291e92d3d51b6b4d931f11621f9c45b88b3116a4f141fb88ab098a3ff4b5092391ede580498893bf114a3dec37788331e55368e9888da29e733fbcb009310a63f22dc26287c5263e077479c88b7263e1314a36958d116a482470a8fa89e73229c79c80c1018a3e5c89092b0a63f1c1c43b88b72d364c7c455870710ee22dcb4d946d0b62213445a881323d222c46b78835247a4414aa892d91f51441645b88a5220a488c963967aa20b22d4229969b05a21c1c43b88b7220a59eca5b849d07d24b1c21295590a92535298fc8a70072110498f913d116235bc45a883f28d53d7e92d8f5ead371fc4b4d88af2cfa22cc3e288b71e7a1c84a4f95d524b21f9c70a88770e0e456441f87f720024fac3a688a70af622d4a2188b1049a4734a8494b7225e12741598e39072a4a548ff92e7259a42649a88d431f823c448014f3d915e1c84b3e88b32d3622dc45884c51e7a4fac3a692590fce390c2bd88b5284659ec8f491cd08a612741598d7b25f20b748ec4f3dacfa527ab4dd67d11665a6c45b8757293d5a268f48f7ead371fc4b3e88b3115e1c1c43b8c7f2d365a2425181dd18422cd43e28bbd18863ff455b8f3d2d360774b3e88b3098a1f9c45a9463293d3cf63f38721293e575492c883f1e7a486445a8c9123d24fac7048aa50bce287c89090a91072566c97494a1217a130425d8f3f11622f4ca21943b1efe3b1c71c94c7056652dc6dd91ff2d262294517838b257a4b9c928926303e24b34b1b8ec12ad64c2c8af5357914a02ec9ab88a4ad3759f4459969b116e1d5ca4f4f659eca2292b4dd67d2d3622cc3ab949ead3722bcb4d8721177a2cd47fe8ab7115640dc5838eb31d8e5a24610967d11661f1462188b11f4e4fac3aa87591d6a31fcaea92590fce21dc38387f7107e3cf490c9561154a22d46488de328862f4cacd92e9217a127415991cd296e42d48a68d63072a4b9c8ff956b2d264b34b1b930b2a3e50048afcc0d1e42457c7a89402a2bf30347909289181a22cc923915f1bae3e1a7d3d67d293d5a6eb3e88b32d361d5ca4f569b8fce5a2445a849d07ee32445de8b351ffa2adc4559037160e3acc763969b098a3e9ca228c212cfa22cc60695ad154a4a049f594632caa4bb49ea8f211ea24fac57888af0e4222ac81b8b07184222cc3e28c0d177a310c63f92590e0e20fc79e92192812390c6f191d9217a398c1588f3f072a358c966930d2aaa45f482394fd21be30948b0941d2a0245bc79791512952328c93c8f4f18663e1c3b19594a50359f4a4f55adacfa5752b4dc8a72cfa5752b44d67d11661d34a4f523d914e140c31c923d2b65527e45788b30f8a55cc92c8de31e795756457872111661f14aea9258acfb1fc4b3e55b3ab66229ab3ec7e72cfa527c45a88af2d1222dc24f81dd2d361fcca5887f5116212ec114821f271e3fa4ad686e70fb24a0495d85130f0e4a9a73dcab7209a4b649e890469f9f229cb42908f0d92535c30686c2a93f5a24a4f967d115e22ac44486571f9e16ec73d8f2d0dc2563c3f594210fda47cc7b892ff271e3a7cb48921f0cf219d43e18e412a821c0c424946aa93f22ac457967d2d1239742f287210dc222dc41f87f5284247a4a4f88ab0fea449412688af2cfa5a24370969b2cbe44343ec855d250239f495d510dacfa449445288b71e4a13148f4824d116a5a6c19a96a1093a07940f388b108a6519c15993a5221a3d72a4fd26f293e1fcc4589443271e5a443e195411cce3eaa892d67d11561b8432b88a723c215e42bd8fa8ab631f64ad8521dab362adc99d8fe29aef584c8614da18db6368284fc8a7209a229451892b7213d59f63f388b11ffa36f445a8b35116e5a245de88af18862adcb3e81dd2412127ca58872123d21fcc3fa84c10976287cacd92e929423b1c6bb824d243a1f6495691252d22413c9f68c0f0f961d849e495cf257e3ad496c84891ce61cb4ab08aa515e246a45f48bd3217a574c8b5956b29be216ca2188b5116e127c6488c7f1efe52dc3c393bb24a228bc79d95811d22468a90ecdbd2cfa22d445b81dd093e52c425d88a504ca3fa26bbc8af0fea1fccb4488a71aee22d445b81dd093e52c425d88a504ca3fa6452833507d23a0c6c2567d9ffa) (ReplayFast.packedGroup 6 0x379caa895a10fea303459a8c432cde22cc6f395510bce3ea2b37cfeb20b23244a21966f116222d415988b7093a1f143fb94e125ea390c2b991d9239a4aaab37cbbf251254b4ab88c7f22d642dc790956b143e498a8ddc8b11166379cb4d8f6f114e00e412688b7017647741f491bb1ffa50fcb3751bb916a48cc8dd8d31059a557c996810701ee3c7c17390c2a5570b349fb4de798423dbc552933d114e093481b8c0d20162cd445b969b18863ff455b88a5146202eca798f0d2b1231fc6f3849d0fce32444588bd3207247749d29233238e4a5c58396ab29fe55ac8b592ab097654e445988770e4220fc70685e7107248ac7bf93eb27765a72a9ccbbf29be567c7a890b7281254b494494012a72547a955cbd3116240e48b588b7114e48cc94b8b0723ba471c1f4849d184230344598b35188646ec9558343059a4f549cc8e392bfa2bc497b8fad26923d4469a9047281255a4a7e92472a6630cca96904aa1bf30846068c431e423d4485b940921be4224a9ccac91ea654e48384e0d9c2a3ea294bc0bb04ca5814a904de78fce22d2923cc4322d64bdc7a892471bcd3bf677e88b2a17354b48394e71a48e39c27b7c8b31ede2294aa890b925463ea285cd00b1ffa1f9c64888b511663dbc4529551108216c43fa8877156e28bc78694f30dde5a6c4589039282617448268c0d166a22dc6218c21093a31fc3f992ad21724afc7d492d91bc22f4c5df8a1f252e3834ab88f8722d6570ca04917d230a3cbc8a891732a025074923959f29be55aca9a958926762a8c70b85f523a25a243174e0d914a4c2c2a98e0d20d61f6c7485073988643a47118de69edf22cc7b7874d20e63ff455b8f6f20164b5c50f94a125d2566c13288b310ee02ecb4d88b12072413459a95e327a254d4ab58c7f1f1e2bc4a914f8f9d0e51645e987e7192222cc81a8c0d18864bdc87494091d054b4605d9569261a15243c792d11f1e57ea741c8b3206a303462183e91d0650e4ab48bbf22fa4a248c2952d215a3cba96bc8b31ede1d348398b351ffa2adc7b7900b143e4ba4b55956b17a65a6c45890392b364554a7f916b160e1f9c64888b310ee40d495b9037181a310c51892d728024bdc8748fc5206e3ff495b8b07143e4b5ca008bd3108222cc43b874d1cba02eca0985d12d364a24a998bbf213e46bc7bc8f1d049a40143c4878b209221549e58121249236827e2d52d1c4651f47a7919f2872363ca7e8af11f8941ceaa887d9236a3ea2a1cc8b30e9a3de43bf9662a80b046ca0255659886511cae1940922fa4614797915122e65404a0e924717a64bda710cc43223e567c874940922fa4614797915122e65404a0e8e232a5a2f4ca994f6f817622c47fe904d206e2cd445b8ab71ede50043f388b52466388413296052a422a8c99e90252ac938865838ffd206e2cd47b794012b362bc4913556595e25594ad5552baa563eb27f5c8571fd53dbe5e988b101765a6c81c900b1ffa41346068b35116e310c55b8f6f04ca58143f388b519224e94919952115464cf48128dc91c4250e45df9571251245aca9690731e4255ac85e9534a0e731fc85b4e219ffa2adc7b78265017622dc458960520161f9c45a92332a422a8c99e90251b92531c9f5809107d2388464888410b6222cc43b81dd17a63084b4d90390ba2303459a8c43266241cc96a925515e2512ca26923f22d6574c98592911f0e570cab5959d25ee2efca974f6f97a65a6c458903920163ff46068b35116e310c55b8f6f274a4ea43f38c9118fe50e45df9571251245aca9690b71e4255ac97496aaa16f308460690b7116550e642088b310ee1f9c25d849d01761744b4d91e91c2a3c747d48f7f245614049dd93eb28725a7680291aea7532c1c5e98c212d3622c481c900b1ffa174481b8c0d11662cd46218ab70fce32449d48bbf0f8a1c1c70a8c7f1f521404b4e8a3121d653cc78694ff2d5645acab592f71ea23524a7e8af1143e39ea6a4d409181a4bdc45988772a6652e4a968c31259a35229d4d00b1ffa22c45e9969b2072303459a9571251245aca968c7f0fce324461088b3181a310c55b8af11cea5aacab592f71ea25024aae4f6f8fce22d28ddc0bb23ba46ea6f3d4091bcd402e8f4900a9e8736747a1500bad36402c7b793a911613dbe80588b7098a3dbc45581dd2d3d3dbe80587e7116222d4b4d8ffd10663dbaa02c035063e50127b7c8b7278a13147b792392d424efc79c8f7b24962292805c8b7098a5a6c45882d120165a6c4589497116e131498f88ab03ba1f9c45a849f1e0e442445a845303ba0b44262967b2c1e0d0c1a28383070e371ca6e8db71f324ca46958f5ea017229c2208181201610da98fc8b7292e1f9c6488c7f1886303445990352d364c7c5df9571116240e45e9916b166a3ff482684c5116a571c551933d204a2adc85e92e92a6a55aca6f959f21d250245789523251254b4711941d2a024604229884110ee16c42e882d11ede59ec15994b723a23d2c5788841116621dc2d894131cba40dc8269035181a22dc62192ed03ba4a349478b0724ee411ca7e8d8f233e3d3c93c91531d9e45448888daf27f6474c983930b1e02401c6fb90da9e974aac7a583450706437499490831e463b6c8898dcea1b737cc86d5497a63e22dc262969b11620b44a4b83d3066a475c7e687e7116a36f4a11967b0566)))) (q (q (q (ReplayFast.packedGroup 6 0x85cafa4d9b916e402c7fe87e7116a12747b783351b7a40dcb4d83d3166a310c55b824d007243b46cd88b1278a420448284c1257228bca798f0d2ba2494c89887e7116a127442085d10fea1c843fb87f325b23c74a1d92ad1f52518472293152ca144c65df91312ad62bc4ae95081ad3622dc7b7900b1ffa1f9c45a8dbd049a00e46cd88b1278a40e463f8f591842324481b83d3166a310c55b91e7145e2bc4a798f0d2b32574cab59253181e2f4ca2c95c32442491ca5c9285210253f450f8ee126764644b2281dd160d44c66078bd3116e22d49e2903921da3d6419a8c2119222cd474394592b86537c6bf959f2802509ca0e8dc3193e32847e1842315e2489c583919329ee44c298ac1ed2a41488659a96692802488498a52538fea1fcc92993db2aa217dc95f4d9bad363dbc3f388b5116e3f5c4524f6f966a3ff47b78d9b2b363c9c55b88a71546413485e956e9e4f3ff47b78d9b2b362c2459a8ab71e4e3ff445988b71ede366c7f19297143e566c59a904d2ade2adc80b8a2f2676291452385a111562c24098958728022bc49134f27954a42f4abf8af1244d405e4558ffd0fce22d424f969b00720934458959b03ba2c2459a80bb04ca405c78581950fb21d348da8f2723d21fcc3fa9371246e52b476d872b2366424a94bcf6f1b362cd47fe8ab7252e229c551904d267a55dc85e956ea52f2cd47b78ffd156e22dc94b8a2f29e6366c58491df154a5624abf8af1244d477eb4d8ffd166a402c4598f6f1b3622dc7f19297116240e451790eb29e6459c55b8f0d264e55aca2c8bd318423034621904d0fce477cab788b519222efca6f959f1ea231fca048e71143e4cea738cc211886291c5229081026216848be8e4f1ce13f8e5848b351ffa2adc4528a31256e53cca518fe3146253cc55b904d2ade287c9e84fe3954a42f4abf8a1f1fc5467e4599035181a310ca3e8f4f233e50e46c74d9b9166366c81a8f6f161230348058b352d36310c7fe8ab71d061f64b3191552b364ba45df932722ce55aca238f2121d222c45e99039251254b47118c7f0fce3244839947d193e32847a98f4f105a4e448cf96751b1e53f4a5e8ffd1166328464f882d27f636bc942874d0fb246d43f992371166504c2e8874d10ee1fd44058fa9106252b490987c11c16365c3c78efb252245b2a5ecaa5217a2bc48234e83ad3622cc6cd903510ee3dbc4558c0d20162cd46218ffd156e229451880bb04ca43aca798f0d264e459cab5944711622f4c81c95e325ee43a463f94090fce32447414d9b966a366c551933d1ede3ff455b88a7209a55dc8b38dc9264e55aca23900b297a5a6c6218c7f2a8d366e63f8b351ffa22dc8058f6f252e28bc87594f322ce2adc78693272ad6511ca5e8c0d2d36310caa38aa511622f4c81c92f70fce324485b952d143e54cc578920caa8f30343f391df192222c45e98bbf20724bdc9449546a3bf4b6470654bd916e3dbc45584a303ba5a6c45282650122546c85087e7116a52f48ef529781764a5c4585017a02e55b2898d5572a414a5e45584a303ba0994048951b07d24a5c8509131068a3d0a906cb091da222ac55b920d2671528e58488ab156e229c55194a32b12366a7b7c8b31ede229c6f38fb32aa250fc9518fa8a1734a2485c543f91660934b4d80390e9a554405d943f1bc140164599005218646cc7ab4de18aba1f6437787f5295a4ab495f8fa9236637846bb4fb39ede2a9481b8b35143e3ecca008af120213ece3f38c91114a02ec95b8a311ffa2adc7b78aa5267a402c4598de7217a3ecc6e4903510ee5a6c81b8c0d166a310ca1c8bbf143e55c48a3956b288e3c8487488b117a640e4944952d1c465074734947d1e9e467c6c794fd2cda2c1caf1826518fe3a0ab36d2b715e259b26f3cffd20161fd47b78aa5114e40dc4598b35116e2adc6f395512b4246ec3f3966f145e53ccac495c9280250fc9568fa91d6a22c47219561239a47649828b06ab933ff455b88b720163dbc4538de723761f9cb378a2f1e1a53cc45a849d192212ec26088b32aa2568461087f5154a4cf4b4d8039049a303459a8c432b923ff47b788b72016229c6f391bb0fce59bcb4d8c431ba238346068bbf166a2adc5178f0d154a53ccac48a1f24c655ac7909571288e32445df8c0d11622f4c81c92892a5a31fc85b55c9a55a4afc7d48eb511622f4c8548e432ac240e415991cd28864c1458394ff2d5657248b5956b0182355c97b9683296e31fc85b8df32a5a54cc50f88b3116e437c5df87c521124bd4b1b92e6ab9322ccaa887f517a622c495f8a2f181a2adc78696ab2ad64bdc99e94f329fe45ac58388b32aa222d415988b7093a324461087f510ee310c50f95c927d61ea488c92bd18fe42dc6f9952d21be54cc5df90890e0e4b34aaa55c9992230344598c432b922efc944952d18fe42da982d443116a0acc24e94db238e50ecb0781f12659551ea9690b6acdf22d424e88b32aa256843fa969b017650fc9568fa91d6a22c48548e432ac20acc9199443238e576c9158109068654828ddcffd1bce3dbc5529037166a2adc8dd8a2f29e65624b379401143e2a944538b3515e2548caa393049bb7548c6ed9304a3b3287c75f4df3981a22cc5238a45210237cc0988e4f248d59be7fe8ab71ede2a948dd8a2f2b123c34a79969b116240e45e9900b1166) (ReplayFast.packedGroup 6 0x4d345788ddb23523b8486294a125d2498cab58e8721da308419a8f59116240e47a284c117a650049e2952118fe3624b2b87e71922491c607836f241e390c742520faaa23ea2a00c7e71169376e6ed94009e8b5a6c45890391ede3d646108d9b114e2bc412683d300724d347708b351ffa2adc50f94a125d22a94acd8e75217a22dc80593c1145e498cab58e870dde40dc6218bd328b23d1459a8ffd156e287ca5092e91b362a94acd8e75217a5a6c45b900b1ede229c9e08a2f24c655ac743824d07a600e4770934d116251645e990391eb230845789037188617a42f3920f1eb607949ea8b071e2648bc63f8ed127e253f4a0495332392509ca0e8f892a4e4b24ab4939b2a4a54b460795511f513d167a293c52c8a4f749108ff118fe07740f2922f05a64b2458393f1276655a476894091ef653f491d953319224e8a7a2c7e711693e267c488b4a78300e412680bb27823b84a9088b1278a3d1273ad69b1ede22dc6cd88a721da00e412683d3114a02ecb1095fb1dc246a408e8e75120a1304ae893bb11624f148ee93dd2a42549c07e80f921ca3b6caf482a929e2113c84c55d18fce22d273acd9b2d3622947b788a7017622dc73a95d1116139d63f388b4aba34f14abe96449b37366c72e8f6f0fce36f445a88410b6217443fa969b07a622dc19a849d2ba21bbc2ae87d91cea241445893c5056646d46ea8ffd201616c44208d9b1ede1f9c45a95d11cea46d4607969b116e22c49e29039156e4ba4acd8bd3097613044828c7f1b7a32442e8904d206e0f4c59a8c43275a2bc4acc95d322d655aca91824d00724f04a905523954642f4a91922f1c4238a4125923f25522efc94490d5299a4cd2710c7e715e222c481c88b70976241463f8f59066a324482696212bf655a471094fd208e2c1c1328d849bab4a8c9e48fa91c8a375432d856f2a7652b4a0a8f3b0f6641b471a8f7b0e5643049d78131297e424410d80db276610049b5509187a63b7cb1780392756424436986770c1247d479851b58fb255443a691b51f5139d645b87e7116a12747b794b1166a22dc7b78ffd156e402c3f388b515e239d48f38a2f29e64e34ab595992d36574445890390dde4f145e9916b1b36287c2d888411b7a594c60782b30fb2157463f8c910ba240dc62192ed03ba07940f396691fde2c1c78992f7005e40949208d6129fa54cca248c9f26164cd434f831f00824b2473b821708123b7c8f290fcac8b093401c8ee12c894096b4d802f2546093476f94351f51479e3f388b5116e3dbc24e94b11ffa2adc80587e7116a3dbc45b8af11cea2cd4b4d95d11162479c551933d204a56649c6956b1b7a51645e99653181e32448269037188659a497b90bd1b4557467b7900b1ffa1f9c45a8c7f1b7a324442085d1209a40dcb4d83d3166a22dc6218ab7114a28c495b94f31e1a574496a8905098212ec50f88b117a64f4481c95352ad63a1ca2c8fe9160e547c5789401208e41d4b4d8ffd20164b54458903917a62cd48268a3129e62adc7868d9b143e4f44a9a956b114a4adc7b787e7116a22dc48293ad21120934a3291dd06de3b12844caa32bf248bc6de84bb1fd22c1c844953323925744743945929561d3443b8f59192221042d8903718864f4caa5967f283a51f46e18f4f193e4a14968914b23a239346d38bbea0eb48bca7e8c0f2a66435497b952d229e327cb3f94092776471486093d300f62a8cab4824d2bf53fa645282651fd14b567fe8ab714623c34a7988a5116e402c3f388b5093a3dbc6de8c91209a40dc59a969b18864e3496a8af12ad622c48f38aa32b12548ca239075181e2f4c97b94b11b472f4c1f488b7278a40e45788c7f07a607740f281e71fde2c1c7898da3005e012c8238f1f042e5214a7e831f2a6655a4a245075914a3ff451894f325aa2cd445b8f6f066a2adc786938d2ad6402c3f388b515e24134b4d88b123ce2a8cac49523288e40e495b8c7f093a3d646cd8dbd192240dc621874d20ea58ec50f8091010e450c58392d1223e455c8e494ab281245f48c28f2f22a245cca80941d1c46552c5e993d29b373ff47b7900b0fce22d482690372d362cd455b8c7f1b362a8c99e90251b925744b4088b12072473460793fb0fce22d445882b3116e12747ac8335184232442e8934707d2447458396ab29fe530cab581071e360c7cab4956d2ac94fee51795892a6a55ac7438f590fce22d445891cd181e3084a2c95c317a631fc64888410b6217448268c4315e2548cab28d7f193e32849428daf27f62efc41687f7210e1fcc96c95b31e3a369c91691e5213a3ea442d85530a82384c94d51cd856622dc24e83350fea1fccaa892ad2b4247348f4839506c25ad2b29c2b3116e4f14377849d066a1fd43f99551255a38f472185132ca63fbc1b08d2720d15a067fe8ab71b362a8c99e90252ba237247b7900b0fce22d463f88b7093a3d6419a8c211b7a32448269037166a229451895892a6a55ac7439681098212ec45894c727320fa4583839f0732547c9b794012aca303c1b091e92d695a0659a8ffd156e366c551933d204a57448268dc914625624a9a956b1d0e229445b900b0fce22d424e8f6f1eb20cd46108dbd192240dcb4d8c432d022bc4a009447116240e4a639399160e411ca7e911f1a5a41d46078bd3297141d645b836106c641d4b29802f232a)) (q (ReplayFast.packedGroup 6 0x3ec44528d9b116e53a445386c903ba38ac24f83f70fce1794b4d8841211e1fcc31e938f1162356416884532bc650149b895f09ddf15d47778ec89c571f9c45a503ba076555471591b3269952ee2f994baaa37128c0ee826507d20244a8d954d214256d471f8f43280e45a26cdcfb11156195c3708d9b114e47842bd85791f5145be8b791111fa9366e7d888ab0cae40dc5838c0d11665a6c9af8ffd156e366c2f28a1f2b364ba47ef95df114a28bc2ba95512b8a4c74b5488b117a62a943659039217a3afc80d95a120b23fac731885510b632443ec87d5118630848e98fb518fe491c8778af11da1577e7d88d9b0bca5a6c01c824d115622cc05d887727e61fd4aef93a52b1e503c3a68e5d2b42416442a9005271e5aa471890071e0649247b0887f101643c2802c8551cba22cc3a693f310ee401437f81211ec24f2c7c28e52a74b5a6c7d888b123ba02ec2f28039049a1b8432b88b72466127415993a5238e5474a218857245650ec7bf93eb06863b946b893dd1ede47846ac9055088e4eec7ce91b305da49749bd551dad363ec445891dd116e48cc8e383e9093a21dc05d85e50dc2195c82c911b2aa237fc730951d03ca05eca8594551cce1a1c8df545587d25a8ca2a8f652a553dbe2bd85791f51366e45b969b116235bc3f388b49f631f9c7d88d9b161222ac7b7900b166a5a6c6218ffd156e54844538aa3209a17442d88841267a55dc4588bd31b924c9c8b3903922d655ac99895b1177e537c6de8e2904a2092c91f8af1239254844538d9b1b7a174492a863d2d3622c43f388b5116e22ac0ee8f6f280a45fa8e4ca2f29464a248e48dc32a964a1c6c74dc3a07222d41e988b72cfe50746e38dc31f864cd49d88e6b063e0f747b64dbd966a366c7fe8ab72a422a8c453904d20165a6c7d89331108216c47b787e71b7a4bf4b4d88b11b361f9c7b78dbd116e0f4cafd962126814bf651794a3267a55dc6e493272ad622c481c916717a645ac45b88b5278a22ac24f81dd16120f4c97e934d1aba46940178e651ad638ec0a990a2a5fb2f4cad88bbf2512537c45b88b511624f1481c8c4325fa39cc01a802f257655a464888b5116e310c19a91931d0a38ec8e38c7f1f3e391c9ca90d52792529c60788130fe61daca5652fd916240e48e4914f192222d41e990c51dc22bc497e8d8f2a9659fca0e8e69238a303c965836d06de370c742956905a64c5a998cd9b116222dc7b787e71b7a22ac0ee933104a23fa2998cd9b115622c445288b70fce3dbc6de81dd266212ec7f455219ffa2adcb4d88b720163dbc6cd88ab0fce22d46de9521145e07747d888b1255a425c5529589049a3c2c12d88a52b622cd478694f3264e55ac5e98bbf29be4f14b2284c1207243ac8b3945921da00e45848c43143e4bec8d48ebf15e2595cabf920d2512363c8e4954b1ce94ab601c824d02f605fca935097ad363dbc3f38dbd007209341e9934d1b3622ac7b787e71b7a093445b8f0b04b6425c6cd88ab1ede1f9c6de824d116e5a6c45a81dd00720f4c8f4945b2189425eb4d8f6f1b3622ac3f388b5116e43b445881dd1f6236f4a9093c52c8a130445295b1212e1cac80587f31ffa5a6c45b8f6f1b3622ac3f388b51b7a548445287f5255a47a44588fb12b6231fc5df81dd278a59142609039166a28bc87594f322ce2adc78693272ad651645e987d921da00e41268c9107a6310c85493ed181e573c99d8489222e4c04b20509780720f4c84a9317212e42fc71f93010332065c0a690aea6772adc78694f3264e55aca6f8b09143e46a499d921d2cae55fc8d1545b86a2516aad8c7210fe61fd4ad892ad0ec25a4439892be9ceb59fc73a552184ca5844a9093c511614d06455809126813ec645b8d9b11560774584969b1ede402c59a8c431ffa2adc61083351eb2128c7d887e7116a324463f88b1207253146e394f7145e43aca798f0d264e459cab5956f114e2a8ca51904d2b12511c5e9922f27e25024a138f6f0fce22d463f8c43166a366c45588b1298a28bc8758ffd29e6459c55b8f0d264e55acab794a3288e30847ac969b2072229c8058bd3245e4fc4a0488410ba2413455188b71b8e0acc9ab81dd066a128c7d88b090e424b6484387f31e3a47a450f8af10fea4ab4a21885510b63f347bf948f1aa64ce4a70946124a254cc6078fb723323802a13cbbf251235fc8e48c0f284e5574a0e954b1b86363c7e193cf29fa2bc4823556f966a366c7fe8ab71ede1f9c45a88ab116253145178f0d29e64c9cab590eb22ce22dc19a94f71b8e5a6c9e284a322ba40e463f8dbd1922402c9ab81dd1f62464c7ac8c211612310ca90939f04b64ec4ab78d9b11563dbc3f38dbd232622dcb4d88b511624f14a90825b27ba00e419a94f71b8e128c8ae81dd1f62402c6a091e92765350642085d104b622dc0ee833509463ec4b518f1d23d23f34aab9301088a4082ab7caa52b1255bca238bd3245e4fc4a04917d230a3cbc8a891732a025074a1391c91a8254ca73ad41d1b854ecea2188b505663dfca4791a720b638fc7898e3b00824eca9abc8b71156128c19a81dd26ae22c26cdcf6f1b361f9c6de4d9bad3622dc7b787f51b36229c73a93c10072093476f8ddb25464f24a9d8fa89bb73ff459a90371b36229c5528a1f2b362adc85e969b116e402c7b78e75278228bc12683d30072) (ReplayFast.packedGroup 6 0x4c496480eb06be3b127fed69b1f623ff490494e9257622c445b95c5114e43b424e8ee1066a45746e394f7273e531451794f3156e3c3455295892a6a30843f38c91278a464c9ee81dd17a64d7c81c916b2a123d6401c824d0bca3a6c2ba83d318865584b5187210e521c9c84a8bbf29ae431457895ab24e6537c9f8969729e62adc78695892a6a2bc4ad5927300723b7c50f96a32ac240e445b9059241e155c9708c0f0f5e35fc7479513238e4f5ca935697ad2e09341e98039218a22c484a8dc703ba0acc24e833521da3cfc95e8d2b073a0d6ca5a9557262e05348375697ad2e0f4c45380390bca5a8c84a950920ca01047bd8e3f1c660534ac194b0ad2f5a5c8e395270452516c0a9931726a641ba861c8b121864bec76d8e3f1a864ed2a1ac5e52ac21ca439394d71dbe50d43948fa8a9330534a4c4ee1a9d24aec7d895092d3657144538039049a179474d86e70aea0f4c45586570fea54a476f8ee10fb215749e393df0a26584a770d4e92d360f4c74d8fb1257648247fe88b111565714453824d2a1200e48628ee12b360dbc9078e431d89566e6078b0715e2287cacd922725f62a9455b90bd25d2574c76b87e7192240dc5e9935f207245ac7ac88b7188630849dc8fd72b862efc5178d7f1da243baae2cfb11d36571445592bb29d2482445b8ffd0aea3b243308663285a47a4b578239043e3bbc36485e52d362104ab08fa90b6222c49d594431c860acc8d39526a4134aec7d88e9b0aea5a6ca7488b7241222aca8688a71ade22c295dc7e711693bbe42b85751d923bbc33192bb0a2652ecb354e9bad3653a41e98fb1116e229405d8e9b11624f142f293bf1156077413296112bc6477445294e911623a6c9df88ab116e58447d8969b0bca4f1405d83d30d921f9c2d888412756542c26084bb046e087c98891c71c764e549dd90c2aa1722dc24f81dd29614776453824d007247749ee91c71c76542c7cd8edb2bf646a4af480f101ea5aca9dfcfb12d3653a44528e9b11624efc2f288b7278a02ec1e986570dc21fd48f088a7049a00e48768fd723ba532ca9494eb2afa3b8476f9527238e04743f393dd2922542cab08edb2bd20aa47a4944309824eeca7890b1088a4f9a7a4c11d023e02ec45b8f490926554c81f80f901fa42628f0c6e10cae3dbc8f053bfad3653a44528e9b116222dc26293bf24713a6e3f388b4a77f012c9df54e98fea53a4a2188b31f623a6c5e9969b26be22c481c916b2d5a1f9c6488e2b1b3622dc7fe8ab72826229c5528d6f1cc61cac39087290e4e50b45df9033223655447308b09143e566c85e930f18fe3afc45882651f36546a75fca2f1d7e3ee2731d69b11663ec474d88b11c5622dca0988a71ade2a94a74944317a64d7c81c916b0aea1f9c6cd8ffd156e398c79f87d90566576ca6d8c7f274a28bca798f0d2b1222dc45894430566536ca768a2f154a287c9318a1f145e22c415988a7154a510c81c8bd3192222dc24f88b325ea55449828e431f514bd65848ebf1f722efc3fb87c525ea4fdaa76c2d329d94e96b4d88b3116238ac45b8d6f1b360994b02809100964e94a1dcf9b1c75504e7fe94e910b6510c7d888b31d3622c4b5686e70aea1f9c6cd88b71c56127c2f2969b28263b24331942d23d2398c79f87d90faa371c159943b296e583caed94db1cce3dec789863327ee3e4ca6e8d2b1e623b9497a8edb1cb200bc8d9925b269953a63fa94e89f7330344598c4318423ee4b1b92751ea640b4727901b2b86537ca04959f20e153a67fe94e9145e53cc4598fb11d362f4cb4d935f116240e48b596ad0aea1f9c6488e2b0bca22dc55b9139114e2a9412680391ade562463f88772ac21c843948727285a2efc75b903329ae446c6ff955122024c3c50f903b1f73308460688b318863ee4a6f959f1ea242dca04952d1ce240aa89ccfb11d3622c42ba87e71ffa179445b8ec90cc650b4ab08fa92846399c89c54e98fea22cc7d88e9b116215d46cd88b71c56127c7fe85e503ba5a6ca7485750bca57147648663285a398cb2d9260a9d3229c8ee94e90e521c9ca16903329ae3914aa896051f7a5232a74c8a71ade558274dc7f523d222cc7d88e9b0e9a3ff46cd87e7192228c445292b729d235644538aa52d3622dc715940f288631fc5e9935f116240e48b595e32a6e4fcc43b885b10aa00e412680bb093e17940ee91352ae638c43da95bf236658ac86190c52c5205349b890b32d5249247f393cb2a8a230ab14c11d023e22c48ee8039116e127c76d8ef12be20aa46cf82cd2c52054c6d28e3b217635542238f050982416a89ac57b0af23ea2a07d69b1ab2229c5528e9b29d2366c45292b714621f9c6488ffd1f6217949af8c7f2ac222c45e990392bc645ac3fa95378e4e1ca4a6b8721177e2f4c4599035181a2adca9b942d143e503c89a968d2aaa4c3499b8f21217135663fa91e91f621b244598e9b0e9a53a445287e71b3622dc715849f0bca0774b4d8877108216c445887f32bc64e3c6ac93711db658ccab087b52b7e510cb1595f11c7e0b341698e510552367c78d962902a63deca538e3b1026391404587691f52480477184fd264a3efab19c8770b621fcc3648729285a535c88d8dff0cf93a6e6cd87e7116e38ac45888a50122099424f81dd24660acc74d83e9238e58cc996962b272a054c6ee54e98fea))) (q (q (ReplayFast.packedGroup 6 0x4874abf92892a5a41cc6d78f030db23ea42bd9618a0132294778969b115a0f1405e9009291651c49b487ad1eae4e3a8b8c8af20723034b4d88ad237217945e98bbf1666460c45292b71462287c55b8f0d26fa2a948a3956b29be567c9af916b206a45c49e8963310ee31fca7995291f5a417c9aa8ed516124874abf92892a5a388c8398def233d417eb4d88ad0bca460ca458ff520be46ac2bc8fa89f5b22bc8c188a507d23eb2a94c8a51de25a6c45683c5017a4024a948ff5291558ce45688a726fa198433196332bb9511645888b52d365114b4d88ad115e22c48c188a50fe222dc45a849f07ee3864a3380390bca114c16890f701220fa415990151db2583ca5b95cb2a9a3eb4a4495111ad23bc48968f5d05ce4c6c9b4901f020a3b5487390a0a88b531c8c188a49c3341846068bbf2d3622b4457935f166646e48c18a3129e62adc78688a71c3255aca228dbf206a22c4a4a94a31e4243a481c88a51cbe22dc9e28f672a5a388c621941d1cd2287c45a83f716121b248268aa3256e17946488c7f1d72210484795011bea414431e91811e9e501493c933522dd397eb4d8e5f114d3d9e7b38fe0a78b130ca0650618fce5a6c4569061230622943f888b72c22179445888af116a4f143308663285a5584a2194ed115e5a6c4569061278a198c330942d0fe222d497685e52ac2510c32b88b7093e460c4529611116202441f482b32a9a3e94b3c91c726e1577645685e52ac2229c4208fa9211e15ec3069618a78b36fc458969b115a460c45288b50fe222dc24f88af278a57741b18ed8a78b5a6c4569183114a179445788b7278a584483f943bad3622b43708ff5012259dca1d50618fce22bc45882d11b7e5a6c45688b50fe222dc1fb906126da17941b595cf23364bb4aba88a4a0c35a6c45688a70b9a1b248308dbf116222d4b4d88ad114e1b242e694950fe222dc1fb849f115e587c16883d3233640bc45a87f1116e22c46df88a72c2222bc1fb84532c3e0f4c9aa9145097a12dc8d692ed2386573c1b7836b2b824cfca0b960f1c7546b6b4d88ad26aa22bc2d886c9292a22d41fb849f05a20f4c8d68ff528f221dc7e892eb0eda49c48fd94a72776526ca0b9343239e3c928a2c8b1116a531c3f888b7115e229c2d8969b115a1b242e683f7093e587c6df91452966599c7828e1125d63f241b0836b277a210493895051bfa3a4c91f8e2723f540beb0c902f1fea573c9b8836b21ee4c5c71f80851f36522a830c8a50dce15d48304f9b9f364e82792d3711c7d55d66df88b5116e5844aba83f7093e22bc1e9969b115a3c9416a82d91df210bc21991cf02a64394ae78d9f1de20dbcaee936920ad3c9645b8dbf116a5844aba84bd07ee127c79288af00720f4c9b6964b2c3a0a5c1b5835d06da47c46d581e1239e4e847b990c5263657a412a811f277605348598db128a6586c78c5369a6aa4c6aabac8b707ee22bca59957506d63be49b64e5f915a397c9b44dbf8fce5a6c4588dbf22ee1fc48c18c912b121fc445b88b5115e22c445993c52d3622b46df9183114a58442f2937d0cc2198ca16956123d23ea4a218e432c1e38eaac4caa52d3622b48dc8ab714625624457935f20722f4c8b588b318fe00e478688a5256e0f4c6078bbf1666287c8a38af12ad65604a6f8f2125124354a96914f188659fc16793832cb245e484a93492ad2450c8be8d8f230a3ab482950d5ab12567c5e98bbf2b024a24a96914f21aa59fca048f53253e47129bec8ad0d924df4a3d85791f5145de3f387f1115e22c4459969b115a46e46df9183114a32445df935f166628c4a798ab71e1a229c70c956b288a5254a519177181e3c8436485e5108216c45e9908f247e4a2431e914f280a4cd463f88b3181e22bc81c952d2cfe460c8bc917d230a3cbc8a891732a023ab47b38d8e9b7f1f9c6df5677ad3622b402580b92ced36fe45888b5116622bcb0f82d107a65a6c45687f1116e127c1fb8dbf097a12dc90d88b311621fc46df969b115a173436494950b624d9c98888a4a437229c01c844126da1794b0e919b06360c74452961128ce486c8e7935b1b56516c7c6835924c94c4645b84b7097a22d41fb849f115e587c168842d086a210498893ab239e40848e19371260238b476d4dbf916a22dc1fb849f116622c4457961f05a20f4cb4d88ad0bca36fca599575204e3c14b2e8f9f091600bc45385b11082425436492eb211e41fc7b1863d1fea2294a028d2920ba4e848fd93bb282d5a6eb4d9475098e1fc445b5475ad3651d41a088b1292622bc39083e10192527497681dd03ca079c91492b52b4a496445983c71cb6390c43b870724323fbc156954f11563bf4972869d0f021e0c9f0554faa9e1f9c45a549dad361f9ca4e88b4aa9f1274aa783951b3250c43f8918b1d0a123c6dc9436a93b47a43f8949c9eaf3c447ab51c3a38622da756c8b3181e54b4756569b8fe25a6a8fdc8b524f647ec0a6910eac5f3c44b1755b38b6222cc42687c50e0e56cc871569bad3657144538039049a482495d8fb11d3653a41e988b72a1222c49e282b31dc2464c9ee87e722ba56c4a1a944329da526484a90c2a2bb1f9cb4d88b729d24aec7d888b1278a57144538ee123264f741599509093a0cd401c824d1d361b9c2ba83d3298a45747fe944329da526476d8f931cfe38cc83196472716) (ReplayFast.packedGroup 5 0x44b4a818396a527128cb0888b3259e1d3438394d30f224a4c45a83f71162519c76c84531a5d58463f388b1116a0244251961107d2508c7c0845305660534b169678a237254c38388772235497e3a6925ea5ff1fb497f5293a59e5a6c45688a725261734ad9809109465a6c45688a70b9a52dc364907f0cc6198433292ed259e0cd46d58f292d0a22c4a208e731c7a0fa445a94231c920acc76c814d02a659e41aa835f287956ce459874d2b6552de3f394b6ad231f143a6870710ee5a448278f712237446c3be95cca96f42ac45a88b108a60fdc7fac8b5093e5a6c45686e71fea4b3ca5b83e9012259dc83c82b32c1e3b94022927d2cf222cc3a688771ef14b3e3f392cf1b7e22acb4d88ad0cae4ff49b08fa89b7f22d4b4d88ad2306229445885e51b7e0d141a1943b2c3215e42bd8fa89b7f5a6c6df88ad115617943708f6f2c3136fe3f38dbea18f5864b3b8e039c065a6c45686e1114a0fa4048969b115a3fd4863936520f234fc6bc937e9b7f22d43f88dbf11625a6c45691b9288a460c45294c70e9a40d455b8a311e1a4adc2f288af207232448308c0d26be2efc5998c7f27e62f4c8b5963323d21cac16796a329e6215442d8a1f290e4df49e88f03154a36bc8a3956b29be567c839952d25122bc4ac051e9a3d25a6c4568dbf288a22d43f888b7093e58cc457935f116240e42f28bd322d631fc8c188a5298e1d346489061177e40c497686570cc2198c4a49371285a5584a2194f32706402469d95f0a0635a6c45691b91b7e511445a87f1116e58cc457935f116240e42f28bd322d621dc63f9183114a531c3a692b714623244830937d154a40c42239171115e22c481c9061181a5a6c456944523722f4c5df8b332306229495b8a31143e2adc786937d154a451cab594df2b3e4d7c8b58c7f116a1fc445b849f1b7e531c81a8c911a6a34e4b1a814d2ad257e493d92892a5a41cc1e2940d017a12fc9dd8f9d20ae15e42bd8fa8a2e345c469b8d3b2be2510cabd95610fea1fcc90287291c7a54dc2a287ab1f1540c6b4d88ad237251149be8aa50bca287c4578dbf116a1fc4b19803926be22c481c8bd322d631fc8c188a5298e4adc5188c9120c2303481888af20722efcb4d8b33256e22b48dc8ab71e1a2a948a3956b29be567c01c935f22d622d445b849f1b7e531c81a8c911a6a34e4b1a814d2ad257e493d92891b0210846c1952d214e41cc12b8255078a503425f9302a06345c469d903126260f14a2195610fea54daa79cc0d2d3622b48dc85e517a62ccc8c18a3129e62adc32b930f2ad6537cacf90350cc2198ca16956110b6215458493f30e9a229495b8a1f27a2)) (q (ReplayFast.packedGroup 3 0x1d34b4d88ad259e4a4c3e295632306229439085e524de5a3c3fb9561107e1c1c43b87f30fea22d4458944310b64e3cb48849f2b7e3ac476a96191f9e02f43e9911b0db2578431188c32402534ca12903d1cb23c44b17931b04aa439c08f94b126e20efc7618ef1055235327fad69b115a4a4c8c188a5259e22cc7fa85e52d1e22d4a6288b09feb5a6c456929323064b3c45287210bca5a3c3fb95610fe61fd44589443271e3fd4b0c5293ad364a4c8c188a4a5274a4c3f390aaa5274a4c967961111661d3438394d30efe024425187910f8a48547888e152d3622b43f687e925fe22c48f18f711c860fa492f96171dd6) (q (ReplayFast.packedGroup 2 0x22b496788ab0cae4ff49b08fa8a59f4b3cb4d88ad0bca460c4528ff52526128c04888b107d25814458929309465a6c4569183114a1794a3b834105660a9c45a93e3218d5816b0293e32ae658649f596771b3a380ab02d69b115a460c45292931162581496785e5116a5314919943b2c3215ec70652939fea) (ReplayFast.packedGroup 0 0x259e5a6c45452cf8fe222dab4dc8a32d36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082808004000000080001000000000000010008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082808004000000080001000000000000010008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082808004000000080001000000000000010008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 100, 156, 175, 206, 219, 227, 229, 235, 250] 0x400082808004000000080001000000000000010008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
