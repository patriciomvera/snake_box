import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x125643484)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x15e6b5294)) (leaf 0x1da3945686d)) (.fork (leaf 0xfa1b43284d) (leaf 0xf15db256)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1428d4)) (leaf 0x1b634c6585b)) (.fork (leaf 0xba1542681d) (leaf 0xd95ab248))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x15687c)) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x13466127c)) (leaf 0x1ba3446684d)) (.fork (leaf 0xee17c2c857) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x14f8ee)) (leaf 0x5a034)) (.fork (leaf 0x105175) (leaf 0xff5f725e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x14ce92522)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x14227c4e89b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1368bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 33 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 49 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 37 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 44 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12d653278)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xb615c2a853) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1656c3298)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x145e84506)) (leaf 0x1ce394718c3)) (.fork (leaf 0xe619431843) (leaf 0xdf5b736c))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x63e)) (leaf 0xda19426845)) (.fork (leaf 0x13e2744d81b) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13a66d280)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1b21642b855) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1528f4)) (leaf 0x18620c21803)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x131832)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1488e0)) (leaf 0x1e23a473869)) (.fork (leaf 0x1d21a433849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb255d2b8)) (.fork (leaf 0x1762b45582b) (leaf 0x11de34270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 35 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(inc h 51 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 42 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(finish h)⟩,(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 39 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x12964b276)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21442784d) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x161ebc296)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf55e3258)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x142e7e284)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xbe15c2781f) (leaf 0xdcdb224a))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x18ff1862e)) (leaf 0x7e0dc17827)) (.fork (leaf 0x15a2744680d) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x13766727e)) (leaf 0x1a233448851)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x173ee02a0)) (leaf 0x610a212422843084)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1025fd260)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x150e9a28c)) (leaf 0x1ee3a473867)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1378be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 34 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 50 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 41 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 38 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 55 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 45 7 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x13165b27a)) (leaf 0x1d232462889)) (.fork (leaf 0xe616c2b853) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1696cb29a)) (leaf 0x5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x14968b288)) (leaf 0x1e639c718c3)) (.fork (leaf 0xd219431845) (leaf 0x12789e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xee1cc2b853)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x141852)) (leaf 0x1ba3544a855)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd5da4246))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1548f8)) (leaf 0xbe13c0f80f)) (.fork (leaf 0x10617b) (leaf 0x132834)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x15a6ad292)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1d61ac3184b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb6565234)) (.fork (leaf 0x1822c456891) (leaf 0x121e3c272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 36 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 43 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 48 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13b846)) (leaf 0x1f22e45a839)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x14b866)) (leaf 0x1de3ac7386f)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c8a8)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x141e7c284)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xc217c2b84f) (leaf 0xdbdb024a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x15787e)) (leaf 0x1422741081d)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x13f8ce)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ae17c2b817) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x150870)) (leaf 0x72064)) (.fork (leaf 0xee1cc33837) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1468dc)) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1c22844f891) (leaf 0x117e2826c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 34 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 41 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 49 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x12f65727a)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1a615c2a853) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x14d86a)) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1448d8)) (leaf 0x1e63ac738e3)) (.fork (leaf 0xe619c31843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xa213c2684b)) (.fork (leaf 0x1762744d81b) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13b66f280)) (leaf 0x1e636c698c3)) (.fork (leaf 0xf617c2d84b) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1538f6)) (leaf 0x19222424809)) (.fork (leaf 0xf61cc3583b) (leaf 0x105e04406)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x157ea8290)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1d61b435863) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb4561234)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x11fe38270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 36 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 39 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 47 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 2 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13c8c8)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1a214427849) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x14c868)) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf75e725a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x144e82502)) (leaf 0x1be36c6b89f)) (.fork (leaf 0xce19431843) (leaf 0x12681c))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2b9)) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2744a893) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1386694d0)) (leaf 0x1b635469893)) (.fork (leaf 0xc21642b855) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x176ee65ca)) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1021e42c839) (leaf 0x1035ff260)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x15369f28e)) (leaf 0x1f23a4738e5)) (.fork (leaf 0xd219c32829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x16a2b452825) (leaf 0x11be3026e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 42 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(start h 4 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 38 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 56 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 46 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x13365f27c)) (leaf 0x1d63346588b)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x16bed029c)) (leaf 0x4e01c)) (.fork (leaf 0xf21d432855) (leaf 0x12f8ae)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x14585a)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ca1d432863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4d81b) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13de744e6)) (leaf 0x1f23646b8d5)) (.fork (leaf 0xba16c2a81d) (leaf 0x124898))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1558fa)) (leaf 0xbe15c0f817)) (.fork (leaf 0x20220438841) (leaf 0x109e0c264)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x14a8e4)) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfa1b435865) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb8569236)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x13a844))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 37 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 53 5 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 40 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x126645274)) (leaf 0x1722d454839)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x15eeb6294)) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1da1b43284d) (leaf 0xf25dd256)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x14167b284)) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1742a81d) (leaf 0x12581a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1887092ac)) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15226444809) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x134e6227c)) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ae17c2c857) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x16fed829e)) (leaf 0x6604c)) (.fork (leaf 0xfe1dc39857) (leaf 0xffdf825e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x14d693524)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x128820))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1be36c4f89b)) (.fork (leaf 0x14227c4c821) (leaf 0x11762726c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 33 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 49 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 41 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 37 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 44 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x13d84a)) (leaf 0x1ca334628c3)) (.fork (leaf 0xe615c2a853) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x165ec4298)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e61ec39853) (leaf 0x12e8ac)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x146685508)) (leaf 0x1e6394718c3)) (.fork (leaf 0xd619c31843) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xbe15c27847)) (.fork (leaf 0x1b62744d88b) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x13ae6e280)) (leaf 0x1e635c698c3)) (.fork (leaf 0x1b21642b819) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17aeee2a4)) (leaf 0x1322240c809)) (.fork (leaf 0xfe1ec3583b) (leaf 0x105603262)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x156ea6290)) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d21a432849) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb355f2bc)) (.fork (leaf 0x1d62ec5582b) (leaf 0x11ee36270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 51 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 42 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 39 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 47 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x12a64d276)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xa213c26811) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1626bd296)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12d82a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1438d6)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdd5b324a))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2b5)) (leaf 0x7e0ec1782b)) (.fork (leaf 0x19a2b44680d) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x137e684ce)) (leaf 0x1b6354698c3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1518f2)) (leaf 0x640a813024043084)) (.fork (leaf 0x106a0b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1478de)) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11ae2e26e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 34 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 50 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(start h 2 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 38 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 56 1 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x13e8cc)) (leaf 0x1d6334658c3)) (.fork (leaf 0xe615c29813) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x14e86c)) (leaf 0x7)) (.fork (leaf 0xfa1d439855) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x149e8c288)) (leaf 0x1e63ac718a3)) (.fork (leaf 0xea1b432863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd219c32863)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x13d673282)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd65a5348))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x181efc2a8)) (leaf 0xba1540e815)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10960b264)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x15b6af292)) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11b806)) (.fork (leaf 0x1622b448831) (leaf 0x122e3e272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 53 0 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 43 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 40 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 48 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x128649276)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x160eba296)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xde1ac2782f) (leaf 0xf45e1258)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x14267d284)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xbe16c2781f) (leaf 0xdc5b124a))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x18bf102ae)) (leaf 0xda19416825)) (.fork (leaf 0x13623445883) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x136e6627e)) (leaf 0x1c234466851)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x172ede2a0)) (leaf 0x79072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1308b0)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x14fe9828c)) (leaf 0x1de3a473867)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x118e2a26c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 34 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 50 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 41 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 38 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 55 5 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 45 5 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x13065927a)) (leaf 0x1ca33462845)) (.fork (leaf 0xe615429813) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x168eca29a)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x148e8a288)) (leaf 0x1d639c718a3)) (.fork (leaf 0x1c61cc33863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb215c2a853)) (.fork (leaf 0x17627c4d893) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x13be70280)) (leaf 0x1ba35462855)) (.fork (leaf 0x1b616c2984b) (leaf 0xd4da2246))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x17e6f52a6)) (leaf 0x13a2340e80d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x106e06262)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1498e2)) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1d61bc35863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb5563234)) (.fork (leaf 0x1822c4568a9) (leaf 0x1398c2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 36 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 52 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 43 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 39 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x12c651278)) (leaf 0x1a631461883)) (.fork (leaf 0x1a21c42884f) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x164ec2298)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf85e925a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x145683504)) (leaf 0x1d639c728e3)) (.fork (leaf 0xd619431843) (leaf 0xdedb624c))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2bd)) (leaf 0x20230440841)) (.fork (leaf 0x17627c4e89b) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1408d0)) (leaf 0x1e635469893)) (.fork (leaf 0xf21642b855) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1776e75cc)) (leaf 0x12620c09803)) (.fork (leaf 0xfa1ec3983b) (leaf 0x103e00260)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1546a128e)) (leaf 0x1d239c728a9)) (.fork (leaf 0xe21a433849) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb155b2b4)) (.fork (leaf 0x1d62b4558a3) (leaf 0x138840))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 35 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 51 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(prev h 42 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(start h 6 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 46 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x133e6027c)) (leaf 0x1d636c6588b)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x16ced229c)) (leaf 0x5602c)) (.fork (leaf 0x1ea1d432855) (leaf 0xfedf625e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x14c69128a)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xea1a432825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023f44087d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x13ee76282)) (leaf 0x1b235464859)) (.fork (leaf 0x1ba1742d81d) (leaf 0xd85a9248))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1857032aa)) (leaf 0xee15c1b817)) (.fork (leaf 0x18622c41803) (leaf 0x10a60d264)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x15deb4294)) (leaf 0x1da394668ad)) (.fork (leaf 0xe21b43284d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb956b236)) (.fork (leaf 0x1e62d4598a3) (leaf 0x124e42274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 37 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 44 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 40 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 49 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 2 5 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x125e44274)) (leaf 0x1822e45a839)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x15e6b5568)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xda1942682d) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x140e7a284)) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd9dac248))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1568fc)) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15224444809) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1346614c0)) (leaf 0x1ba3346288d)) (.fork (leaf 0xbe1642b817) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x16f6d729e)) (leaf 0x5d03a)) (.fork (leaf 0xf21dc2b837) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x14d69328a)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x14227c4e821) (leaf 0x116e2626c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 33 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 49 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 41 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 37 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 44 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x12de54278)) (leaf 0x1aa334628c3)) (.fork (leaf 0xae15429843) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1656c3584)) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e61ec39863) (leaf 0x12e82c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x146685286)) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe619431823) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xea1942a845)) (.fork (leaf 0x1b62744d893) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x13a66d4d8)) (leaf 0x1b635c69893)) (.fork (leaf 0x1b21642b849) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x17a6ed2a4)) (leaf 0x12222408809)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1318b2)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1566a5290)) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1d21a433829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1d62b45588b) (leaf 0x11e635270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 35 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 51 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 42 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 39 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 47 4 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x129e4c276)) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21442784d) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x161ebc576)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf5de4258)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x142e7e4fa)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdcdb2362))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2b3)) (leaf 0x620bc1682b)) (.fork (leaf 0x19a2744680d) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x137e6827e)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x151872)) (leaf 0x2402803004003004)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x14785e)) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11a62d26e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 34 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 50 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 41 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(start h 1 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 38 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x13e84c)) (leaf 0x1b6334658c3)) (.fork (leaf 0xe615c29843) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1696cb594)) (leaf 0x85)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x14968b514)) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ca1a432863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20238440861)) (.fork (leaf 0x1b627c4d88b) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1418d2)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1b616c2581b) (leaf 0xd5da4346))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1816fb2a8)) (leaf 0xde13c1780f)) (.fork (leaf 0x1021f43d875) (leaf 0x108e0a264)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x15aeae292)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d61ec3584b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb6d66234)) (.fork (leaf 0x1822c456831) (leaf 0x12263d272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 52 7 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 43 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 48 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13b8c6)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x14b8e6)) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xde1ac3382f) (leaf 0xf3de0258)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x141e7c4f6)) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdbdb035e))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1578fe)) (leaf 0x14227c1081f)) (.fork (leaf 0x11e23445883) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x13666527e)) (leaf 0x1a233464851)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1508f0)) (leaf 0x73066)) (.fork (leaf 0xee1cc2b837) (leaf 0x130830)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x14f69728c)) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ce19c31827) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3ac568ab)) (.fork (leaf 0x14227c48821) (leaf 0x11862926c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 34 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 41 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 38 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 50 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 45 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x12fe5827a)) (leaf 0x1ca354648c5)) (.fork (leaf 0xe615429843) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1686c929a)) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x148689288)) (leaf 0x1d639c718c3)) (.fork (leaf 0xe619c31823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1b62744d81b) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x13b66f4dc)) (leaf 0x1e636c69893)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd45a1246))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17def42a6)) (leaf 0xba1340e80d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x106605262)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x149862)) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb4d62234)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x139842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 36 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 52 5 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 43 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 39 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x12be50278)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1a21842884f) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x14c8e8)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xf61d439863) (leaf 0xf7de825a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x145683286)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xce19431823) (leaf 0x12689c))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2bb)) (leaf 0xf61cc1d833)) (.fork (leaf 0x16a2744a815) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x140850)) (leaf 0x1e6354698c3)) (.fork (leaf 0xb215c2a849) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1776e72a2)) (leaf 0x11620c05803)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x153ea028e)) (leaf 0x1d239c728c9)) (.fork (leaf 0x1d21a433865) (leaf 0x129822))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1ca2d452825) (leaf 0x11c63126e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 35 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 42 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(start h 5 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 46 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x13365f4bc)) (leaf 0x1d636c658c3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x16c6d129c)) (leaf 0x4f01e)) (.fork (leaf 0xfa1d432855) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x14be9028a)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xda1a432825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e440879)) (.fork (leaf 0x1422744d895) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13e675282)) (leaf 0x1b235c6a899)) (.fork (leaf 0xba16c2681d) (leaf 0xd7da8248))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x184f022aa)) (leaf 0x13e25c0f817)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c416)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x15d6b3294)) (leaf 0x1da3ac6686d)) (.fork (leaf 0xda1ac2682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb8d6a236)) (.fork (leaf 0x1762d459833) (leaf 0x13a8c4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 37 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 14 (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 44 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 40 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 49 4 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 2 4 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x126e46274)) (leaf 0x1722d44c839)) (.fork (leaf 0x3383705009e1282300e) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x15eeb656a)) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1da1b42682d) (leaf 0x12c828)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x14167b4f4)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdb5af24a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x188f0a2ac)) (leaf 0xf616c1d81b)) (.fork (leaf 0x19226444809) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x134e624c2)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ae1642b817) (leaf 0xcbd9031e))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1706d929e)) (leaf 0x6704e)) (.fork (leaf 0xee1cc33857) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x14685c)) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ce1a433863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da394568a5)) (.fork (leaf 0x1822844f891) (leaf 0x11762744c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 33 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 49 7 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 41 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 37 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 38 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x13d8ca)) (leaf 0x1ca354628c3)) (.fork (leaf 0xae15429813) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x165ec4586)) (leaf 0x1ea3945a875)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfadee25c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x144858)) (leaf 0x1e6394718a3)) (.fork (leaf 0xd619c31823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xee19c2b847)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x13ae6e4da)) (leaf 0x1e635c69893)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x153876)) (leaf 0x15222414809)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x105e04262)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1576a7290)) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1d21a432829) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11a804)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x11f637270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 51 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 39 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 47 6 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13c848)) (leaf 0x17a2d45683d)) (.fork (leaf 0x1a21442784d) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1626bd578)) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12d8aa)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x144e82286)) (leaf 0x1ba3344e85d)) (.fork (leaf 0xd619c32863) (leaf 0xdd5b3364))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2b7)) (leaf 0x1622b41882d)) (.fork (leaf 0x16224446889) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x13866927e)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x176ee62a2)) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1021e434839) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x152e9e28e)) (leaf 0x1e23a4738e5)) (.fork (leaf 0xd219c32849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac738e3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11b62f26e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 50 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 42 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(start h 3 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 38 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 56 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 46 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x132e5e27c)) (leaf 0x1d636c668cb)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x14e8ec)) (leaf 0x87)) (.fork (leaf 0xea1cc32855) (leaf 0x12f82e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x149e8c516)) (leaf 0x1e63ac71863)) (.fork (leaf 0xda19431845) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xea1cc32863)) (.fork (leaf 0x17627c4d81b) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x13de74282)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xba16c2a84d) (leaf 0x124818))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x15587a)) (leaf 0x13a2540e815)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10960b414)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14a864)) (leaf 0x1da3ac728ad)) (.fork (leaf 0xe21b43584d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb7d68236)) (.fork (leaf 0x1e22c456831) (leaf 0x12363f272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 37 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 43 7 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 40 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x128e4a276)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xa213c26849) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1616bb296)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xde19c2782f) (leaf 0xf4de2258)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x14267d4f8)) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdc5b1360))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x18c7112ae)) (leaf 0x15a29416825)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x136e664ca)) (leaf 0x1e234466851)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1736df2a0)) (leaf 0x2102202402803004)) (.fork (leaf 0xee19c2b837) (leaf 0x101dfc260)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x15069928c)) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da394668c5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13783e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 34 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 50 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 41 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(prev h 38 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 55 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 45 6 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x130e5a27a)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xb615c29843) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x168eca592)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x148e8a512)) (leaf 0x1d639c71863)) (.fork (leaf 0xea1a432863) (leaf 0x12781e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b627c4d893) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x13be704de)) (leaf 0x1ea3746a855)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd55a3246))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x154878)) (leaf 0xda1341680d)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x107607262)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x159eac292)) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d61ec35863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb5d64234)) (.fork (leaf 0x1622b454831) (leaf 0x12163b272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 36 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 52 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 43 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 39 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 48 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12ce52278)) (leaf 0x1a632c61883)) (.fork (leaf 0x1a214427811) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x164ec2582)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e61d439863) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x145e84286)) (leaf 0x1e639c728e3)) (.fork (leaf 0xd619431823) (leaf 0xdf5b724c))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2bf)) (leaf 0xba15426845)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x139e6c280)) (leaf 0x1b635c698c3)) (.fork (leaf 0xb215c2a819) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x152874)) (leaf 0x14620c11803)) (.fork (leaf 0xfa1ec3583b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x148860)) (leaf 0x1d239c72869)) (.fork (leaf 0xf21a433849) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1388c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 35 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 51 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(inc h 42 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(start h 7 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 39 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x133e604be)) (leaf 0x1d636c6584b)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x14f86e)) (leaf 0x5702e)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x14ce9228a)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ca1a432825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4d897) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13f677282)) (leaf 0x1b23544c859)) (.fork (leaf 0xc21742a81d) (leaf 0xd8daa248))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x185703604)) (leaf 0x4207c0e81b)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d418)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x15deb4566)) (leaf 0x1da3946686d)) (.fork (leaf 0xe21b42682d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xb9d6c236)) (.fork (leaf 0x1e62d459893) (leaf 0x125643274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 37 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 22 (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 44 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 40 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 49 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 2 6 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x2bee2a1819715f52c76453826111512c6e29d819f01652c66059853a962f089419549bf90fe22424e3c8df14862382588c96b16212c165828031006600bc29c89c5138e26fc4dd89bd0a7e2c5c58c853d0a8a13e429f83df0a8e081418a8ae89633150c1cf853b033a02ba58bc53f160a271c4df89bb16252c562d7832c9627151c1868204948f291c4ba4b11948e25ca587c2930a8d2c3629585290ab12c160178539073e2c12585c1c5085a1522584c33706512c1e1e98a2e960b15e429d4b038476168c11e4b018a7e0c345674aff92320b6c48d4afd92be0cf44b04a4792de291c4b84af988ce2be257acaf50a712bee2a1815115dd2be62328a2a95ef04c429f4af58b820ef2579c54307be1032578c1850a852bbe0c0854295db0b442d382d295d711a45154ae9886e13a2573c2090a8d2b96523835a95c7150c0ce818a95c3062c2a14adf8652153256ec1e103b628a256dca3507fa0f3c1e64ad981ce0b3256bc51f0a1d2b161f683f115892b5651a83cf07ba0f32569c18b0b360612568c25f04b628b2567c12b0a7d2b3628c85030a5d2b2e20884150ab12b26289854c958f15341fe85cd145612c428a4ac588ee11ec5174ac3869601bc0b14ac186960c9a55fc235046628a255ec22d045628a255dc20f042a28b255cc991134129f653e87f6956f29f43fa4ab594fa1fca559ca7d0fe12ac653e87ee94a329443894aaf94a21c42556ca510e1d2aae528870c955329443854a4d949a1c12553ca4d0e052a9652687009547293437f4aa1949a1bf2529ca530dcd2a7e52986e4953b294c3714a9b94a61b8254cca530dbd2a5e53886d6952b296c3404a9394b619fa548ca5b0cf92a3e52d867a951b299c32f4a6194c2193a545ca610c99298e531864094af298c31f4a6b8c6229ac52b8622951329ac30f4a878a7601c4542c29101552a0e1e383c90ab1277e4ef8a28950302bc29d4a7f9012202c0e9854694fb1fac51b87ec94f71ba41ec86ea94f304a429f4a778a7e01342a34a75896612d45154a738cae196450fc39b0a81294e36d8a350db9293637c86fb149f03a429f4a5d8dd2163c3754a598e2a1c5c52ac10f0a7d29463838a3d0e11297e1d4808f0a8529be36386c50d32162434d4a1d8d5e029c3584a7194e21b0435786b114ca29c45348a5b0d82287433886810d2229c452d8a670d82287436186a70d521a6434d868d0cfe29bc3374a658b0a1a1250ec6b10d5e199c2bd866894e329c450e8a5b0d0629a433a8a650cca298432a8a5f14a2295452c8a5d149e29344cf899d0bc9293652685f2949f293c3004a5d94ba182a52cca590c31295652a862894a3294431c4a5f94be191a50eca5b14d2299c5308a630d2a1a5c34286810ce219cc33386690cc2193c3208a1d14ae294c31086230c3a184450f860e943b18c4315862d01522872538ca5b14d2299c35586ad0d321a6c53686910d0219cc537c65f0cae15dc32c4a6d8d361a642c1868494d729ac3068a310c1d29ae5298610943b0f0429d4a5b8cee28ec33c4a6994ce29943314a6794ce29a452d8a5714a618cc31a862d0c42188c30e8611143a183a534ca630c85299e530865094cb29945318a5f0c892996530865294c718ec51c863c94c31924519864a94bf294452d863694a32954528862694ab296452a861694b3297452c860894bb297452f899d1336178a52fca4d0be1297652785fe94b7294452b862494a32954528861494ab296452a860694b3296452d899b1332178252dca4d0bdd296652785fc94af2944529861294a32954528860494ab295452b8999132e177a52bca4d0bd9295652785fa94a729443018a5314aa26544c985da94ab29342f44a53949e17da528ca5114a6265c4ca85dc94a729342f54a518bf2293e29a85f4949b14c42f34a4b801216fc0054a49801216f40054a47801216ec0054a45801216e40054a43801216cc0054a41801216740054a3f800a15a40034a3d800a159c0034a3b800a15940034a39800a158c0034a37800215840014a358002157c0014a33800215740014a318002156c0014a2f8a6e14cc2aa4a2d8a6a14c42a94a2b8a6614dc2a84a298a6214d42a74a278862001a512c41f0005288e20e800294430e5c0034a1f871a000a50ec38b0005286e00383890009286600383870009285e00383850009285600383830009284e001838100012846001837f0001283e001837d00012836001837b0001282e0048379001528261b98008940f0d640044a0586ae0022501c1d7000928060ea800493ff06c400049fd835e00024fdc1ad000127e60d5800093ef06a400049f5834a00224f9c0fb000927c607c800493df03dc00249ed81ea00124f5c0f3000927a6078800493cf03bc00249e581da00124f1c0eb00092786068800093bf033c00049dd819a00024edc0cb00012766064800093af01fc00249d580fa00124e9c07b0009274603c8004939f01dc00249cd80ea00124e5c0590009272602b8004938f015400249c580a600124e1c051000927060158000937f00a400049bd804e00024ddc025000126e60028023000d26de0028021000d26d6002801f000d26ce002801d000d26c6002801b000d26be0028019000d26b60008017000526ae0008015000526a600080130005269e000801100052696000800f0005268e000800d0005) (q (ReplayFast.packedGroup 6 0x2fe63c38bf78ee62fd63b28bf38e9e2a6639d8aa194b21c9a554c6cb169d29665aa8a5915522a8437686c91531296652c871896ab1acc546c6870d392a3e30e8a8e96a3186c5474ab995722d44546898696a32d444c74ab995722d54546898496ab2d444c64b219642251c5aa893c96432c844a84b5d96ba25145aa893a96bb2c844a74a899512250c5aa893895132c844a64a5794ae2d4c46e4a57938e23a2545ca8b16a6236a545c9c711cd29ce5398b5311ad29ce4e388e295372a6c5398a7f102929ce5ac882295372d5c4184aa395462a6c53f881295372d644104aa396ae20ba552caa5154629fc4084aa396b2207a552cb5710592ab65568aa514fe203a552cb5910392ab65ab882a94fb29f45568b630fb52ab65ad87e8956f2adc5568b630fb12ab65ad87e6956b2ad45568b630fad2ab65ad87e495672acc5568b630fa92ab65ad87e295572aac5568a9d0de22a92555ca590e392d3e5a78aab15462a6c3774b4f94b21c6a547ca8f169e29cc5458a5715122d725f8c3db0a812fbe1c88b6f0a712ece25383d107fa2eca5f6ca350212038c0694b4b946e2d2a5f5ca350536035c0694b098a9a089419b8b090b360cba5f4ca3300de01725f3c5c509052c8e2a18b230b2a061a5f2c54d065e166c1944be3947602025f0c3270a992f7e166854a97bb28dc2104a45948a142a5edc4bd0a912f66524837497af28dc0d94a439486126a5eac2c30a912f4e51a80d297a3290c14a4bcf946601725e6c0a10a712f2e0f78544979328c40164bc783da15125e2ca3f03b12f0e162854897830b042a44bbf859e152a5deca45062d2eee08c853c9773045c29e4bb79472016a5dac1130a792ece51a83cc976329040d34baf8406151a5d6c1f70a892eae0fa8544975307c42a24ba7897e15225d2c4c10a912e8e1f3853c97430fac29e4b9f87d214f25cec4c30a912e6e2238544973329242974b97889215125cac20b0a8d2e4e10085469723144c2a64b8f8a1a15325c6c40d0a852e2e25c8548971314542a64b878a2215325c2c50f0a992e0e056853a96ff02ac29d4b818312150a569cad30a85292e525837696c30b7416f855694cb152427e8b3916652dbe020803f0a8a0e5429e4a9d953a2dbc36786d10d8e1b145378a6516de1b3c53786c50d8e1b441e1853b0d621ad434f8b6114be1a12532c539017e14ec35786b50d3e2d84530c3b90d092dbe5b78a610d621abc5328a610d5e2e045b78b7f16c21a843438a8f169e29cc5458a5716ba2a2430d856d0c392e0653086af16de14e434d869f16fe2d82532c6990d3e29945b04b7f810a1a125bec1150a792dee0f281eb14512de62a5834f0a96039c59d4b778a7e04240718a7896eb0a7c5144b73816214ea5aecb5d0c5d298653086b895fb2bf44b24b7195fa258a5b7ca610d7529ce539865a969f2d3c3354b6d8a0a13aa5b5c071033e058a5b4c93f0a1225025b3c85b042e21725b2ca3f14592d8e3e88a710f9d29ae3d387850f192a5e0f98544943b28dc1118b4a93b315140fb856b03e5276e4ed89d914f129b6097853e94b711e423a855894d30d3c0b14a6787ba0f8c5154a7194e2299c0d1853e94cf106c29d4a718336150a549c15902ae28a254ac2070a8d2cee1878b3a94a727844fe8a28949b116422a8a2a94a3097412c855694bb216c10f885c96bf2d7c52e8a51149a2a7c37b8a53152a2a4c5388a6714d2296c36b86c50db21a145368a1d0d0a1b1c36286570cb202441dd8538943b197c3398a1d0d0a1b1c36286670cd202941df853a943b1a04337867f0d261a9c50e86bc95272a4c3468a9714de1a8a54aca9714de2a5435386bf14e21b6252eca590e412d7e39a873316be1c8c52e872496bf2a7c3798aa7155e298e52c871e953f2a7c5318a610d7e2d7c54a86a894c71b5453086b90d5e1ac436986c70b161b12530cb5f0d4a1a8c5368b6195221a225afca9115261a3a548ca9116be2d845308a6316ba29aa5b0ca730cb92d7e5a7866c96bb151c29f862d009e18aa5adc7dd14821f7a5acc817147e20625abc825087e209a5a9c8d3161e23525aacb5516a6152449b84ff12692d562a28b5516a6152449a8501126d2d5629e8935060e24da5a9c935163624da57ecafd12c22ce44af4afd95fa1522546c9811492260a5a8c9891496262a54aca930d262a545a78a690ce12a4e5498b5114e62a325a8cb4f0cdd29ce32b865914e6019429c4a598e2a29642a183e50e2d2d3e33380730cd12d3611181b5047d279629f812913ca04aa5a5c1cd03ca06ca5a4c549097e17442604b47880215025a2c16b02c601b4516817502e2155a5a1c06d14592d063cb87990812150259fc32b0a992cf62a6852d09521432542c53b14ee2a142a34b3b83a20b3252aca5507c2150a59cc5270a812cde16b82d914592cd60438089145128162258451145d281e51f8a07140a0762599c4bb0a912cc648c84df12352cbe23e847f145d2c6e18284fb0a892c162a1819d137b03f45694b09844a2c22500c3f307ee1562589c53f0a8e2c4c1868b01040204a450089bb93ca28b2575c46b15d5271601789c5073e14e24e2c9c5137626f429f8b0516352cb64b3835312d12cae2c8812c965312b42558a2a964f08142a34b258ea21d9a512c545144628942234b238306150a590c949148a252a58fc5990305) (ReplayFast.packedGroup 6 0x2a866388c8915412aa66388c8915512a7e6388c89153d30466078c1097ff31c463d8c8917fd30165b48c0496432da45904c0996d230225aecb6916b92d4e5b48b5298572a3c6154c29951e30a2545cc851515295e64288c514ad33de54788f099eb2a3c4794cf381ca2f4a678c107021628a2677c54b19db039c0b54ceb8a862e042c38ae099d329ac3b8877899cf101c2028a2e99cb116c22e8a2a99c708845688b0299c3151410a803b1755337e120824302c5337636383c30d8929be4408b1d14dd336e2a1810d19b3065c5c04cd79242248c598890b121d33562098b9e99a7322463887391531334610882130aad333e29f819701ce29b2666c3f902a6065c5704ccb96ce2144419883c999321944338b6710662d62663cb6912262bfc6198c0916a6326e5238c07162233125a8c4f918e92d7e26f82e30a95330e1868315086e2fbe27a84ec981f31c46078bef0e6e29ec6618b5e97df298c5af4a7b99261c8a547c8eb18be23b2638c6e918e21ba43758a8f14f61502547c0d90a7931c62a48bf10dd52da65b4854b18e214fa644cc89151e2fbc5a84c898a7a32245478c9b0a720e4c5a84c898a8a2d440218a8e98f731ec6448544990b23244638c85194f329c29c4cc592fe2ae2661caab18192f3629c8089031e00d45e64bdf86122f7a4e2c045138a2f2259dcb3b0a95330613f82850aad32fe086810f09cd32f6546827917cd2c162a18083160932ee64a8c63145932e636380bf0d8932de13c8274996b10945994cb3875e0ecc5154cb18946145a57ac53908260e3c57a4caf89fe32b658d8548995714fc025853f061e039c0858a789953073c5eb4ca7892e0a0c2a24bcf80ce2f3a652c219145931e62a1819718f12bfe490892315fe24244874ca38e9605243a64aed8a96038416c8aec969f1ce46004ae586722b92537c889113622b254fca9f14de2d3a650c51d0a81327e0318c3c993b28b4031823c99372d445b78a8e9933219441e8850992f1d2c1f7874c992b018c12f8b0299271d2c09e874c9923229c13288a8991f14f45168c3d00723192597c8a7165e22a2646c1e903c628a2645c14d029e28a2644c7f916161fea643c52d06a2152a642c8c7050e2322641c797080a1e62640c191031a155a63fc6c70d8a03140638a2c977b051c5de4c7d913e22c25e7c05f179d31ee3fc81c30ff531e60868aee98ef012c6234a21973e28845d04c7594ce139a639c90112222482638c93f06222502582c543031e2c12637c7790f1931b627c853c98d715141c784fd17352b4e2a1818d032a2b4a62dc54918a6316a634c1670b2205a2633c4f109d9312e19b8c4a98cb14f45dc858d1775318e0df825b047d318614d82991451317e25b854d055a12bc2a54c5d975216845d54c5b8a922e745d2842907aa28ba513cba5144e2cca62cc42517b9315e1a58353171d315609f814515a1314e26d84dd145d314628e8b84989f0c7c6254a1f943e14e2626c16b0afa05b2595c53f16562b3a625cb3917092dd614e8b749887310c61e8063160531260da8bd6988f00d404580ff179131160dc8bd6988704d409c8ad09883038c5e94c3f85560aa45144bb5976a164c5be4c3d826a04e45164c3b8a8a07041818bca98730a8c61bc33706612ce659c833d0a9130d62a6851b09462e1257ec4a5094e28aa546c283092a1512566cb1d116129262488a49082a2b325fac8fb121929ce47788cb14e52fde45588ba97ff2ffc44e4bf9910a22725fec885112d2ace430887696af2d5c4264b59907221325adcb5b16b12ac63ce87b0955b1dd43c44bfb8eea1e3a54cca990ecd2d8e394874294b3296439e4c018e521cf2601cbff180622625ffcbff1802221a5ffca7f17fe21e253fca7f16c6218a53fcb5714fe213a5abcb5717f62ab4558880096af2d5c41d4bfb97f62acc5fe87c697f72fcc5fd87b297e72fcc5fc879e97e72fcc5fb878a97e72fcc5fa877697e72a645f9876895332a8454c875295432964550873e94b32aa452c872a96ab28cc0438061029e0172548c35506812a7e54f8a90969f2a7c35a8b4f16aa1b32554ca9f15522a3435b4b2196422bf2604cb21181130166028c089867245c4934c31922a249a617c917124930b648a8924985723d44834c2991ea2412613c8c314ad309645288b69847228c45b4c21914a22d260fc8a31169307643f88929837215c4364c1990b221ba60bca9b108929f63dd8a7c982b1ef453e4c138f2a1ea2608c76f0f012d7e5af875e981f2d7c3ae4a918d6a2aa254fca9f15221a2a54fc6870d412ae64bc8ab8953b25dc55c4aa792f225f2557c97712f93036606874694c730343a24b5f981a2d7c3a44aab95561cb2606cc0d14c62abc5538a9d153e1bd2606caab0e61302e555872e957325ec55c4a4792da291a57ec95d15f930264ad8afc96e325645b84c0792ae2dc2590c933164130164988b2096bb24bc5ae4b53925a2d72544c92b1511295e4688a569517233c54549c7919a271c5a988d8938f271c4724c039106300643a8bff90be2d8e4258a7f96ae20da54dc80715352a8e4028aa2954b200c5524b598ffe2ab25abcab116ae2d643fe8a7f10192d665ac881a96af2d5c4144a7d8f9a29f255bc7cb156d2ad63e48ab496b71f145594ab197fa2ac45ad87c316c61f4a5adcb5b0fc12ff63d78bfb8f36))) (q (ReplayFast.packedGroup 6 0x36266bd876a97e3353443e4bd381ba2f4a53fcd7b1a9a29844248a7e99372cb46048c9a97b733f45ed85d517e12ee66578bb89b0f14742a04d859a162efa61ac54d08ae30d252ccd7b14c229645928a7b1531360e65784e69b0316a45e34d7f89ee13aa528c22908ae08f24f6c4f50946139a4f5c9eb1899292e1478a4a93e327c44f68bba9a7315141818bc694d71e4c5354c5598aa34e45284c4b866e153459c8c4b0bb22e1a6bec1030a7d35ee3b08d450ec533a63c2879119d135e62a68231069633762a68cdd17c135de689891093e7152426d8b9c95632ac45ad4b5580de089c5aa49e793ce27cc6264d758a92136c6814d7384a615f412a4d718f2e05dc3cc4cfb87f2150c04680fd031e3332555c54306da336a5d4ca2b17522f725b5c34b16d52aa65308aa9155529863428a6119f614ea6acc77b0f1a35626a2c1531a8a150a58bc34b162d29362448a4d17cd2b6e0388ada9adf34c44294d6d886a10e45154d6b8a9213d45ce4cdd8b6e2cfa554caa9153e33743584d6380e2358a6b4cab50f421ed26b3c223145135964f78a2c9ac7092c2d6824c96372c6c5c74d61846e274c11f4beb81ca2faa55acca915692d6e6548b5a956f32a455b4c159952305253ecca914f932266548c8894ff32a453f4b1b8b9a2e22657ccaf16361512577c543032e2bba64fc23f047606ec64f4a75874629d26afc54306d2336a6aec0e705a931e613b822104e92d7e5758a3518892b5e2a6845715ad342e6858b5f1459336e2a18cdb0b0231e26adc74b07ea1d32641cc830a8135663d187711559355e48e891f166223e45fa4a5d90b6217452e8ca499fb33f42a04aa5954a3002521c47514852f0e4f68bc295b706640b14bdf97be152a527ca4f15b52bee2a1810f15f52dce0348b729aab10dc2448be69aa7293c56a4d5187fa0ffc5154a0590b6281442e4a75874a29d256cc54b061e2b626a7cb39066e2e4258dcb1b060e152427b853c99531f0465487be981b303439c87409a9b21cc11488709a5f34bc2a34d4b878a0f2c5174d4996720c645c84ad98a960d2456c4d478a922f6c2e78ba49a8b0fec2a04d43827604dc2ab4d4189da172c2724b3b8a962cec18781d10b6a2efa549ca9318722f4a69fc88d1242227c48888b11632344a578c543011a063c58fc543163e2bc269ec423149a2f72635c545084a31aa69dc91d16b934e60a0814715a131d627b8c749827304c3c287909a6f30e419b8be49a6b152428e8b32953710f42734b0f961e092c0e6854698570eb41d88a74954b14ec3578a61153d33d642d885d16ce113c2a24a5794ae33d255acab51549298e5318758981b30343ad4cf599ea30aa63dccf512052a8e5518c7b1536211a699caa3108534c65518840951723045454d2f862a14fa696ccfb074214ea677ccfb077214ea654cca90a8210640c98538995314f420b8540962733ec1db853a96032c045894c29942a30a24d5c9ab195131165bd8a2916ea311268bc0891a2d341e59c8d06990f14b46438cee9a572ce419f4c5988d231625a5c29d044606e45a54b819702150a62ecc5d0a892d8e6058b629a3b10dc2a28d251a3934a621e843b1455349e2968b889a4b0c0417e85569a470a941538a28963322fc5454c2998521522547c10b1793012c5e44ca9987e32a2614cc5307aa2f6a52fc523173130e615082a3145130de61b8c39054228a268acd150a9133ee67d8a5f0a7132166428c289a3334645478556952f0bec6688a9696e714ec5b985711631271e4568cf799ee22f44e34d218e9628043a64d1f8e96052c3a64d1d8a8a10fc5d68cd10a8d346e236846f1665335e4db89b50d8e1b1463f80c10a72337429d4cc58a9223dc47e8913186630145238cc51622301c66b8b52951f216c547885c9a33217442d821b0a8d2a3e10e854697ef2fdc5474d0f8a7e04346874d17875614e268ac3d709ee2cca66ac53d071e3352555c5390d362aaa639cb5319ea31ca5d4c45f08c628aa5c0cb810b022bba593c15102a62e3a54ac547152a16945934c45839a088c6224ce78f2e339c3cc4a978a8a2a5c2cf8ba899fb33f41ec853c9a0f147c6834d1399ea2402688c0711a11343e1868a789a1b167c11d4d0b85c2137c2a54b8b837e32825c1cb7f0afe2e0a5f8c54917e22e2a684c2510b4a093a585c1c316161512650c23f0aea08e2683cd07038232842a44d07850208fa682c2910a8d340e681854899ff14fc67f8b018a8e14fc024830d164e272c5804a1f80ca287a5bec53d05f62df2681cbdb0b8e2e7251cca3904c628b25bec03d16f934062178bdc98b3129462c4cff809a2c4a62cc43318b132d62a48a2b15fa32d2540ca81139e2dfa67ec0d917e2152267dc085077214ea67cc34906a62e42560c54d02a22b0265bc221011a0a2c65b4a89852201c41254a738a8a06ec5d64c27817602f42ab4b9f8a7a0f5c27b8b9e95572a7c5548cb90d5d29962a4842514c931c663887390a7e14f43928c9315561d043aa4c85990a309a547ca8f190a29ca5b4cb691511271e64289c6981731c46054b5b98f62d6a552cc7b15492a8e63d8aa2982f31ec60b4a6398e2298a5abcc71155530366388c0c991332246388c7b16ad300e6448c7b18e2300a53fcc8918e231ec53f887694b332246388a5897e732246388bf30f612a666388c891531) (q (ReplayFast.packedGroup 6 0x67c5bf804d0a8d2a16542853f04e209cc21f89df1af2277c542853f04e209cc21f84a9076a150c5778cbf01fa31b26bccd790a92127427a83b50a8632fc5774c678a0a319a4efca8513be14fc138826d04e610fc2a5834f01ce37cc57d8df50a860f9429f89df0a960d3c0738df3087e09cc1368271150a2bec4f685491676151a6fac43f021e27b42a48b3b0a8d2bee1a7854d17c235e462f854909ea139c1f28afa9be709cc29f8a8504e20ed45774a85950a07a42a34a85950a078c2a34a858a7e09cc5428c8b076a150a542c53b033e01c454249df83ce151a4e0cad11ae527f64fe89c113bd2ed65da853c98b7152424f851d18b537c655d8ae69acb29b44e18d6495cf151c57385731729314e27b8c52970f2e1c2a64b07923a334e4a98cd2983b150c1b68c1c950314ec146804d15012cae5958a6d00922c1a4e1ca6d138629e24e6c9cd09d137be12f823a9bdb13dc27a853d007a15126f5c3d70a3a2e926f4c53b00e22a12612c8a1184a32146168c05148e301c5a989211222344c58c8de7963a22c26f2c223036a08f2656c501195934062128d009bc735140a88ac89bc3038c5594dd99bb22ad26efc8af19ed377606f8a6d13de31326edc1bb03f126ee22b81bf1ba5272e4e589ba975f0f5c69a4b938a7e04041868dcc96e3242447f890f1aae248c5b84b778a7e0c340268b7694ef151c6978a77172616a45d74ae995d227362eb84e697cb15341a38c3f17c9274e4e989cd04a126f62a1818f13792f266788bc89a1b343411c4b4f981614fc39c8741169d35fe52a8d7e9bb32aa460587411b5235626ebc4f709cd37563c28bf2994f09f46534dc78a9a2bac5c24ca38e961d3429f8ca31b8d374e114825b194137465688ca09b9f35145774dcd827201245954a6981ce29a2652c21f19492f560718b4497872f0c5ea4c878a9a2e145c48d45190d35d62a4842b1ae933ce1178cf293e7152427b849d13e5372e17b821313b12c1e06f8a2c93e715241e984dd16912dde0cf8b7698a715246298ba513e62c1a525c34d149537261a78dc8984f309c05a4dc983a235726e3c143145937162a48b3389ee128c5994dc38a0e15624d6c0d501b626b26e0c17119a136fe5168abb009208326dec155024a049c5614b4f969e29ec6d44b838a7601340cf8b829a7b36b469e4a8389ae13645414dbb868a292a6dcc34901ce058a676c34919d92d3e5b18b4f1b112dce29d80b716e52e0e29d8291170536de024821515292e6e2a2838f09f235b45cd4db5851609d25c6c3f9081e2e325c3cb870bb22e125c6c5c317192d6e3d08ab69a7b34c469e49b1936226bc4d98c8e948321a45f84cf599ea290468c4cf383c62f5a55cca5d14762812523ca47157132466488bf6951722b45454c1d8a8604145784a9d9a66214a557caaf1539352e3638d4b0d892a8e54f8c009a7b214c549c8691b1533662a180fd19b126a645088b0964324745904d3f90d234fc5a94c9f8502327a4d6c9ad13522a4a509c433142634f260acc15154529f653e8aa2982f305460b4aa794fa305a523ca47154d2abe5238aae97e32fc460e4c9b97e2223a6c5cbf11119298e5318d8a981b30346c54ab78f722ada6c4c7571b1134de69b854c962f2c5c2a64c29942e30a2587c499161d313e62f8c4e97b72f6c2a44beb97d6326c6794b1196222d6a51fc6c70d8a28fc63f4bf397e62d6a6c8cd9112312ace0b189d102d535663c28d589a7f2fc469f4b418f2e1e645a08ab2964b2c945fd4b118ee22fca5b8cb5316412da60ed8bd698e331c46c44d4d86d635325f7c43709462fba51ec6c70d8a28f463f4b2196422da45238b71154e2c4455c4c9b99fa2e925ddc36b170a147c2a64a87950e14ea51fca3f1a9531966328bbb19fa2cca5c1cb830a752cbe3cb879902ee2cba619c12302c5331e4888cc7186623f447c8b31193536ce63d89109a9b0a2c0ee8d4c9b6320d42a2854710922d9c5ac4da78e4a14f429f87391926369a6d7cd4318c936b63db8ab69b572464685891a9b531d546c44a73841e29ca4d5cadd157e26ac5144d8d90ca3632543c19f150d28f651e8d4a95072a0c6294da798022c926d2c9d113ae34226d1c20f178936466c8891a9b432c943bd4d9f964a2ab26cec22116872b445a14cf590b6217467a844d0ab133266648d8c9b33344c4aa8d989687095412881c716852ad63da8ab49b3728b455d8bc49b33244464dc92116a6326a6cbc54d1aa22b5a6c9cd930a892f5e0e68bd69b2b12745f74c99993236326c9cbad0ade2eaa6c8c2e505ce28b26a6c23104f6023413a4b8380e22e0a644cc8914fe35346c7cb6710652d665ac8d4c973310545cc4c038f2e05ec3cc4ab38806156264cc8490a8e151441a8b671931334e5ae8c9a965f05ec5164cc99092151c41f8851199128e645388a9192228e459749f38a9210ac4f94a6186a60d245c44d3b921e34ea662ca3b145d355e2a58909121e355a603cc0716212cb65968cc4998f2cb46634d7b9af629846694d4d9a9a2aca60ecd4d183926fe6a689be991329846bd8c88995335346bd8a611952300a5f9ca611af62fca54cca611af62a62550ca6115412a7e5308a9e964b35ec5924c119af63042607cd7b181e1dbc3c14bff9a9a35ec5308ca917fd291e5968a4696232cb45884d8d9a9a21ea6c5cd7b0ed9) (ReplayFast.packedGroup 6 0x274c5758b3d18c62cac62a823f16162f746594e19982e0f7c2a1836b07ba0f8c2548aeb163529f629f8d2f098e37ac5818df984be096c6fc4af584f2329c57a4c178952388a6c9c5450502364a5a7cd2f061a13aa5efc2a5039e2f7a70bca7519d12cee59d854a953f2a7c6c48739154530466088e169c4b2fec53a8c1319d238926c5c86b1b15326e4358c9a97e321ac5f84c1990d2326a699cd331831320e69988549a6334c460c4ab78f462ada55ac7a31569298e531877c981f298c6074c0d981a1df253acc0d0efd2fee6068c0e9af735ec5fd4aad9af62ab25b1cd7b0ef52aa65548b6298172aa46054a9f953e2d8a676cced0a7d31b6636853e998b2b746624e2183ce388270dc4611c35340e2308d0294e729cc2a24bd783b62f5a5d7cbaf0a9137666a28dd895ef078457b4df39be615325e4c46117912e365c6854296372c6c2a64da3838e368a6e5cdcb0a89269608389a49a0310cc22f8d009b4f369c53a87ad0e72298c64186af153e2d3c60b877f14fa33a46d64c838a8614fc0cb810d0f5a1ce45318c83010629f43b88dad0efa33a45a7854703be38626d3c73914c6369c5a78c17185214fc0cb83b50a76020c6f44c298f5629f46148dac9b4f2a7c55486b1073a1a6a53ac73914c629d434d8aa9169e305c6d3873914c629d434d8aa9169e305c6738e271c1220d439c8a750d3614fc5b28cb914b21ac461583df1c452d9653a869b0e7214fc29d86af14b21b1c3628cd70796031c53a873914c61a6c5548b4f182e1e146148b65182a2adc3d0878d0ee21de2673cce7182a356455b4da79b4e339c60a8d59156d33966728bba9c4f1ce45318a750d362aa45a7877f182e1eb453e8ce91b5929d653a83a71c4d38ae3a08d5b1b51389e39c8a6318e21dfc60b87ad14fa33a46d64a7594ea0f7c1cf8e269c5310dc2498aeb17cd389e3d6873914c61ac46418a9f14fa2d3c6d6877f19d129d67048835086e382441a84f914ea139a70bcc131c2d34d65858d349c4b36b453e4e179c2e29f2711c4f9086e139a614c77f19d128be54f8c0a99cf1dfc3bd8a6a9677039c59d4d5b9806277c6ad8b64960306f44ec4c17981e1dfc6094e099c12302c6068c0f0ee21df46098c17169e33a2624c223189138662a38a9f0d5e14fc02682911c322c02641cc0f18261dc43be4cf79a5213ba5b6c4f316d934d62a484f51a6929be5378cf69717096c5c54a878a7601345434b738a76020c0cc8b72971b0f7c5c64dd1844a3742537c89514dd2fce5588bf31906339a62dc5490a3a127c62d8a2f0b9e30a26ddc1a11b752b662a581cf15b138861b68cb69b1f21242a38c191836363c6984e1f837a28b270ec0b9008e02d24d3cb3516f728a45bd8035134d386e114825b1ae538665548699153e383c3574e1799d236b2657c53f01fa32ba5c7c35306422e3a6ddc3131b75385603689d102d1384e657853e9bbb377429f4e1186a62b6a5d4c42f1751306660c884910a530065548c009c1f02dc03580b49bff152421484db1bfd38363a08da89bff37fc2a44e0b92322cc415885489c132a7c55486b1073e1a6a5dac547136e26e45da4da3937226cc6d14e078f221e925f2c54d044a2f926f6c4f51bd927464e889d704a1381614482591ae5325e6ad8c96938308844e04bb5851637c25cec43d1b8d2f861648be09a0701b45e44a7793962a52682cd0514ed2c5621b8d949b472b440dd8da293b7276c6204ac18a9a2b042d88b14989307346244d8186a60d2c5c84caf81be04d45364ded9bda32bc6c085449b73012409c813299db039c4e18ced1b7227446364d279a4e15325edcbdb1a062e746578bb4979714fc1878a789b0336045e54d8398be0ba46c14e039a5e270a5e5ccaf1bda2f2a700c5471092297460d4dff973a17245d34d93957606ec6c94d9d851636726f8c54703ba37c26a4c3531a9135966b28c4c99cf35c451f4b659ae22d946734dfd95a234326fdc4fd07ae33524f5c0df13d530ee2a28281007a30ea6fccc551655278e19b822506960cc24f4c9e913c629b2679c1b919e5318e1108c6297a703545e94df79a5e2a526fac337197537be0318dee93db10dc4f64a8d84ce2a345f34cc5987228a455f8bd7836e2f5a594c549093a345267fccff0a8d2bde0448037134d29b629f8a6d0ae62bda4eac9d514ce2ca421e89cc93ab12ac21d84ec9653299c59484ea939f273c4ea8164992f325c6628ca295f711a42358aeb14ce2a6a6f9c4611a4d365e21d843d1b2d2f660c88bd898db35940708a2c99c709e46714afd95fa15325c2c22517092bf657e851d14252ebe27e8bae9af32424266890a9afb35f46978dcc944f15241eb84f7144d2f861658a78975f2ebc2a44d278a5a349c2e68b8e935b35145c04dd999de102c5704b3d96720cdc6e34af98a9a2be459e4bc9936a26bc1148ad11a11298e531874b181a2d5c39287230b2e1d32595cb2b0a7d269e4d38bc89ba7115c6e94a99953237626f5cdeb0a9137366e6853e9a0312846804dc9861e37225c6cb8d0a85372e0ef8dca934b26944d64db79b6e151a58ac54d162a2f82509c54d1722174c5c24bcf846a05640438bce98ef07a463b4a0f941e284a693cd270a99277e4d989af19452dfe4dc89b519452a16542854503ba151a667c53f01fa333a542c53f04d609cc542853b00e2)))) (q (q (ReplayFast.packedGroup 6 0x34e4584854909ee1274589854302a22b046af854707ae08941a58adf16722e9426f8b2916160d8c59f8b55032e30946978c9d0a9212741eb8ae914ca0f746594c9d8a8a0a046248da3140a33c40718c411bf2380c4f48c9c962b350458a8c3f087e15141408da3140a33840718c4114da27a462a8c9c96132c4c2a18b5502a2357c1a58d39161212a42a38acd06962c4c2a18b0902a2278c1b5854706ba0d8c5aa8197044a34bc4d28d390e7214142838d2f1626150c0a88d5f1092151c45c8225066e2e2c2548929032e2c744408b05184a1eb427c84371492388c5d083e307ba37e45758e29194232f45f3869b038206e464a848714f620cc6518b2b16821dc453a8c1119d21de46218dad0e4634c460089bf164a320c41e8c2110a21e146768d651bba367c48480e31bea31fc52e8ab1166a363470a8b5913522fe458c89c714ae36cc6188b7117ee32a470e86ae934b15144d28bd7140a012467889da959b350421f84370a8a269414081c119c1387614880711c3937ee53d8e0d0d36324c6fd4c3f821a35fa507ca0f16a134e62a58d3905562c4c2a18547032e2d546558c3e967f0d7419a8b3e9a732de42a349df844a0a046f789df16fe34e2582cb57145e1c8c58286ae94f729ec5544c8d991a32da521c485148535866b085449b3320d46418d989c571e1470b8e2b1c0d340624e84371a020ebc5a84ba1821a043c4e64ac587ba32ca50cccc91b1a28645584dc3820e33c466281cd0a92341424e8d7e96db150c08381571701297e245841514bd2ba627c843715d1288629e83d7093a28842758b6d082210546e14a5b8a7a296c2088ac5174135ee4458d7a99372a7441e8c9b10a232146c68c2d159a31ca612cb830a8d362e6948c74985f32146174a17956238526cccc991b312af64d18abd142d29ee53d8e0c9b3322246bdcc23113632146bd8d989ac300ec10a8bc69b3330b458c8d98956b22246094ad9990a222461689a918e7339458c8aaf18e628aa617cc7d185d304e611889b190a304c617cc2d163230146bb8a47124230ba57bcc2d1aee30144908aaf185f2d4c6034bf597ea247a63dcc7b185d344e6898c2e9af722844594c23913e308a609c89f11652fee5fd8c12980b254c6024c0992a63022603c953180d33964aa8c04945725546034a0595ba28125d4cba9145536161a98d8498df31bc2a049b9937233925ecc35f17b12ed65da8546938b07ac4e24bdf97be152a5b1cb631af531260ed8c489347268c57b4af995f2151a5b1caa916c52ec60618bb09bb700f417d820f1bb5364e4dc8d92987f152c61f8ad91451350e6a18a6c940b312467f4b7b8446089c5bd4a6381c6359a5ecc2f906760a145ec4bc38a922f0c65d4e0f852201347074d5d852e0d3c0e582d71ab9303e6078c130ee2298a596ca6d050a09fc6a14d5394662b0c6a98d289b83370455d4b138a8e2c4c1da8b8296272c4c1ce85389627151c5898a86959b22545664b37966e37224e8c06d13a231a263cc28b03ba31e2566cacd165a227a64dc895163a307a596cb2d193528f664b8b249433286450d8a3c9ae7076c0fe81ff191635cc6ee8ad098cb01b412f8d08934b2bdc1408225198a26946fa4bb5838e2ed25c2c22917092ee65dc8c64943726e44db8a5c9433286450d8a049a7337440dd8ca2947b28f45564c33824230ca61dc545007a0a040e08c3b0b5234e25d8c17317612c965928ab49b531d046d44e0b9232382c6c882af1ac126ce3c289b2971b15140ee8215171929de5178e1714ee324c29e872316c62d6a629c549093a314a55bc7710ef129de6d087850f1a29dc55b4a1799fe0a040308a1695f32a746654d5b9ad2356c55a4c6f8f0a31ba641c83d190526ce6d089b29677152c1a78b3a9907320c57c4c6f8ee231bc6c54de792a6220444488a11bce309458c88f914ae331c57e8a6e96b71e143c68b5b156e356c53bc7711b3d362e55a8d5b1ad1316e5aa8cfe9b6b2a146da4bd185122f4250bc1c1066e08da50aca15142e286c62d4ccb9526332c6c549b38f1a2ad2668cabb1502334270ac88911162d6444084891069359e1138d66973313f4290849117313146628854c9abb0c2c6ae4a05940a15145b3854694bb29742a34bf1965a2fc26f9c545145a2aec5c6c27b1719358e0e8834f0522358a57ccd8b165b21244284cff95ee28a2580c545041e2c02540c06d068605e40b449c5822227125cac54704220a245ca4a719a8a054456b85409b13123c13d8be69b0b13446c24aa99552362439c8c00956b1dc455a87851b3d2bce59c851d167d2e3601d8c5c982f305c1b685430a8e0bd42d5828b0a820fe45c6840f16262bcc538853b0a8e14fc5408cfe9bf337e429f4c17982e15026d4cda914f62a7a663cc7b198e2cb260bcc1714aa2be41ef85430a7e065c25483e31aa210d46a08d4507ba0dac2e682211a5e37742a3828b0a7e12a41388aeb1be62e241a98e151b3a26cc0248e0314ee2caa672c28b1366071c4e04af9982e0f7c2a184f90a7e065c2c3836106ce0dac1ee83e314aa151c2548af919ca0a2c54382211c320d4c57a822109f214fc0cb84a9143e29f450f82210a7e13e413c8ca704ee14e41c783991ada28ac5cd8d4118d628945858d2f0a92312c6fc823894fb29f421b84ec95eb2bd421b8d411a5e131c2698a7d1bd6) (q (ReplayFast.packedGroup 6 0x2aec6bf8d9a93eb29b44fa89ef19a22b9c66f8d9b1c060ebc4ea4d7f84862b9a52fcd3919ba152427b8b09093a0f5c5a484d71626150c0a88d5f0e72297c2928b3111ee2e842a38d4d11722d9c4248437106a382460d843d087624a41a58197160a30943d68b81021e03f46bf85071af2131c2648b5b1a722c4c66e85490a8605446af849d032e2e046bf85071742151c4d18b6d157e03f408784f716120f5c5a484d914be149421f834b184a037c0928df7042e2aec51d8bcf00da314c5418cff18d228845878a431b492d6e5ad845719612d6e391816316d601cc3578771153e2a8c70b877916b631bc6b78a41193612642298a5b08e532c66a88cb099bb2c4c2a18ba1086e10ec21f8d39184a33741b18cc5146a32ca662c5430a8e268c1a58151032e2afc6628087179e2fa40378ac31466037c6568abb160228b4024803b1b6e31746198bb699bb2c4c2a18ba10a8e268c21e843b02a2065c69c8b6d19ba33142548d511aa536f62a381c7037a2c0457382bb19be2f125dbc097176d28ce2a3854302a2357c1a581971466021c5e7806f1586275463480df1a5e2aec6db8a95145a36f40e381bd140e2c045698b951a492e86589854302a2357c0cb8b091a7230945d08b130a8605446af8b091a7230946c4836b1a36309469c8b091626150c0a88d5f1b120dac2a38a4d13460d2c0cb8d370952115c19183251a822f9c6978bd7146a041c0718c411566380c53c8d65075e368c23683b305762ea46b98b0097af2c4c2a18d890a8e34dc192832317ae316a68dc549093a0f5c27b8b3f08b2346c5f34ba18a8a13e45d08b8106d6293263dca8b1aee24845a98c21138e321447e8c7b121e2c8269bcb130a86151c4d18d36949b29341ee8ae89a6f0d2c1128b551a6d3626589854302a2065c5848d39184a2e045b6810b157e2e8427b84f9195a152466e84571b12151c6628087179e36f45f48ac31646025404d80df02362aec5e38bb71c3d33761a5854302a2065c5b68abf19b92a3e04481eb151d293657483e314992cfe24e83d70a4a13dc63a8427098a350422a84c917b92c2669c8b130a8608945848c5f032e05441a58d5f16aa2cfc1918b81021e042c6788c37146e15246c383d709ee30fc5d28a9b0996131c6a88bb315bd2cfe58982251612150c5aa81511abe24a41a581971a722c146128b3f0a8e30e42a488f7166213dc39c8af306d60d8c18d88b913be2c4c2a18af306d622e4584831b06c634e41128b5502a2357c6128c390a921ce427b83d7166223dc62f8197069621242a38b3f163a22045748dff1a02330c52a889518ca37e45f08ca11a22242458586af174e34c469c84df13f2151c5898543032e054462d8da301c63592698c83319de34c24efc5450502277c4d18e0d14ea332c4408545106a38241128c5f0a86065c1a581511abe2d54424854716ce306c4df89a317ca242458289df1c1a29d41408def167e24a43d6810f01fa27f46788dc3169e1c8c6db89f9039a2d343578aa30ee2374455b825d164a33a406f8dad1b322254122824715ce37040b74ccb999622042a288351c1221242a38b67183626fc2a18b5513462f944848b1d0f5a315464f8d0d0e461dc467487791b5a35bc5498c21190a30b46728a4714562d4c4908d77163226a44448c99164a2a8c60086af0d36020c04e8ae2999729b407180df14522b744fc8ce11ba134c65828da914ea2fec3d68aa70a8605446af8929032e26f43b8872319d21de45518dad1a6235bc4df8c1f190a30b46728a4714562d4c4908d77163231f45498ccb143628f2579cd3916260894584854316aa05446af8c251872152439c84f707ae2cc447b8c5f032e0d2c424854711022c143d68b8116da2bcc3b8810b187e32345138ba5181a35e445c84dd09be352c56c8c25162634e45848c3918be0d2c2a482250a8605445798a2709ee0f5c5d284dd1a96136426f81971abe2d542a38b6d191a22e45c08c3f1af2141c07e8723160a1dc4606810f162e0ccc6dd8739166223dc4248b3f12522c7444087ad173237ec66a8cf5182233a43bc869b183636b460089bf1baa20cc6b78a93184232146168ce5155e28ac5a989211aee2c644d488891b1a214441e8d5b164a2d8c3a58d1f0d5e0474041829100e2309a56cc545106a2d9c6e18e0918361abc4df8da919d236b46ea839f0d3537562a180fd0e46042c424854712522c743d68dc31b461abc64b8a991baa2be46648c2115b130e61128c5f0a86065c1a581511abe2d542a38b3f066e0a8c1508cdd171630e455e8cf1166a0d8c025854515a62b84574843707ba35046978df9159e29e44f28ca116160ac415b8ac118ca34244e58a2d02ba2ef44e48ae5190233045e84bef9b5238343578ca3033a383a560cae907c610dc1d78ba897c32f940258be0961334e45898543032e05446af8b551612152424e83d7158214746e28b0b0a8e2fbc5608d391612152427b8b130a8605446af854707ae14746e28b0b093a37ac5aa8197098e27a428e84f71c4610941f183dd1aa22b7a4f4c5451892281467880e318822db470189e9063a37425f7cbef187e35042a28b81087e0a04502831d19c231044f48dd095bf2bec6584ac19612152427b83d71a721274589854316aa05446af834b032e08945608adf167e0d8c59c8b29174a2c2c26f8547162a) (ReplayFast.packedGroup 6 0x34e42a483d70a3a128c27b8ba51b8a2bbc0cb854717062b246a283fd170227545118cb293ab2e842a685490a3a128c27b83d7174a371456483ff07fa34a46a28b831626150c0cb84df16162c6c5468353098e275467b835f06ca0bcc17583e314ce32d451b85451b9633844ec8c5b1b4608445ea4ac98a9a2e1c5648a2308d6131c2678a6715aa33da577cb790a8d34e64e6853d1a722bbc5028b130a862e842a681970952115c58d85290a560d4c56b8d451b2e147c2a38b831aaa2f9c65e8545090a122c2388c491666316c0718bd3188231345598dbd19fa077c6a08505161a2b2c2018b46940b2e842a68aef0952273429e8b130a86151c502846b08d2299c5ff8545086e2d440cb8b8316aa2d7c518804b15d6293c6874a058a8e2c744408ba11a722bbc69388950a9a12a445c89cd0e462d5c29e8b130f5a150c58d83530a5614a43c2819717062d5450285451066292421b8be70e72124c2438c0f0d3634845538aa91802385c4d98dad1a66320c41e89bf184231f458c8a571092214462c8b9f19ae300c6f08d171956383c48487710d5e286453f888917f22ff44e38bf71b6623fc6ab8c3115fd37865a58197188a322c6f04b5f88d22d7c5068cb297ff2e842a68b130a86268c5ff8b8316aa0ecc5af4bff974215341148281192a2ccc6248b130a86268c235846914ce12a47118bff146a2bec6948d8b195a35046b08d2f178627946458a2d18820af46d14aff95fe334a5cfcb130a862e842a684a9163614f42a284371172349c44a8b1d0f5a1c8c5ab8b8317ce124c34d8aa91c2e36b441985290a5629242438d210e7230044d98c8318fa2c646078aa71a6626fc6108a5718b20c345a589e5107a212442884f9032e29746c688891136271c5cf84ef16ee345c0258cab138a07ac54789091b222a545b78db3185a32945cb8921158a109460488f91a76291a5bbcb1d15522c4c3d68739180226cc41e88510a860c345a589e514ba3634444889b138e2d5c70b8dad190631f46078aa71a6626fc6108b1914ae2d545c181970f0a2e846228c8b0ee2038c5bb8d651b3e270c3578d5d17e636444848b59185a26f269dc8fd1a76301a4decdb317fa24845fb8c0911fe26f25cfc53d09f21534294852b0952141426a84e3098e2b2c484891b1b6630b44908c09148e301c5ae891d121e23f447c83d70a3a13142218b9e93cb065c6ee89e50096322a62ccb1b0a9a24a46a084d509a6131c484891b185a30145238c0716a624846bb88f918a2316456dc3ff18e926f66ab8b5d13792816589854315de2e842a68d3909522c6c5aa85471706065c294852b06a6220469388951172273429e87ad1b4e268c62482811666281464580e318822f4c559816315b633f455d86af1c0226fc53884a90a7a13e4524843717ce29b42438441088a28045d18acb0a0a319c522830d03be13846bf8d6494e336f421f81df1a8224a45b388490ee21c8c5ab8c0d153e33a46d688351ade2a4c1a98ab30a7a34bc26a84c71aca1ce4484891b1b462a8c15f8c6f191936f655d8ce11b7a28b2646c8f919322ad2577cb790a8d29a66a28a689a7334e42a28b130a8602344e6853d174215342a38b7916aa305c5778c8c9a732e842a68d3909522de42a34d399626150c04689cd0a7a2e842a685470516077469c819716f2115c56b8d9714e2349c58d8dcf15560d4c1378c171a822ed44e88d2f1bba37ca69cc1dd1626150c4d1828b04f602345d0854d1a7233cc63c8aed182e2ffc5c68bb5145a03546458c4095db152c0e8830f15da36fc16b8da29a73088464a4aef8a8605345774b0999fe151a4e6c9cd0a8a2c4c2a1810717ff2c4c2a185471892316a599cb0b038215241eb851d1665349e2a684610952349a4e6cb130a86043c086853d09f210dc4e68b790a8d30be60f8c2e937b301c5234aa5954a26ca5d0ccef1626150c5d0853d032e26f25d0cba117fe2e8421f8b130a8605441a58197161234e421b854719ba152424e83d70a4a13dc5a48b2909be2c2c52f810701c629b45598c4d02c627bc55d8d7f145a0a046704a5f94be337469c8b090a9214945948b0b093a2c4c2a18ba10a8e268c21e843b02a2065c55f8c25064635445b48d531451309658985431742151c4d18abf14be0d741b18cdd1a722c242a4852516522c2c27b849d07ae2d2426f8c2513e635d46a581511abe1ce459888f71a9a22e45b38849086e20d47048c1b087e1e14494834b032e2c143d68ac301ce037c4848a3918f626dc6018bcf150201b464b8cff18d21dc470681cd02e6275c3bc8e17073e334412b878d1b5a1a6c4ec8291051235a46b786af0aae32645208c1905fe1c8c644888b135131ee58985431a7205446af8ba1087e33742a48a5f06c60d746128b09086e23dc598849d09ee0f5c5a484df0a4a2ca45858ac301be31ec5d08547161234e466e854909ee12741eb8b4909be10fc6978db71b4628b263dc3af13a92ffe21b85449aff151c0e38d7f178926a64d48bff18f52b0e39c85430a8e353445c8b67109220d47048c1b134605446af89290696065c58287ad15862acc626816316d633fc4d586af039a24246d48e171b5a35bc52089f50a8e150c3d6810f01fa2d3c3918db71546366c2a38b670f0a2dfc6b8817513661dc46e08c991b3e2b9c60c8ab1049236c444a8d7a9b37))) (q (q (ReplayFast.packedGroup 6 0x2c746174dc78a9a128c6e34d3980c6097c11e4a49949234e44e68c5f0e462d5c29e8ba10a9a2c4c3d68543150a1e145ee8d4507fe336c494854710922e0c69384571b2e2cfc65e88951636350447c83530a5614a46978505098e134c26a87391236283c48485451b4e2d9c5998db7183634842a48197044232dc6ce8c6506c20d9c06f8ddd13ce27ac626810f1b82360a690c8b917ce1234242848b0d362d046908aa91802385c4d98dad19322a7460c8a410ee2304c6cf8a1697bb2e844e68c5f15ae292266dc2ef19b52a165248d39139a317c29e8ba10a9a10fc178854717062b5c22b8a8517ce35041fe8b1b08da134c5ee8cb2949334e44e68c5f0a7a2e842a68b130a8629242a38437087a10ec2a28d5113462e0c5d2843b1ace28d46594ba5974a1c8c5ab8a491626150c5d0854d0a7a34e42a384370a8a1dc460689a3139a10f45aa8c6112122dd44948d27112a2c744408da710922d9c60d89bf183e10fc1408b3319c21e1421d8d51106a317c3d68c951c16353c2a3853d174234e458985430a9a292421e8197087e10dc2a282811666338421d8d511a4e273462f8481051632dc5da8b8718ae2d0c1b083671a0e037c12e825918aa34745058b4502fa29b26a7c8b91a9e0d4c627846b15d628d4584873913f638ac5448dad0d5e35bc54f8aa3152631bc6f34c4f963a220462f854d18a2313c47c8b8b190a2cbc6168e07180a36b45238d6f1a7e301a6a7cc0d110215342a28da71092306c4df88351636353c2358dd319462cbc39c8e071c1a36b43bc8d6f0f1a2a4c6b48de79932379a6e0c545056a0ce46e08bac949334e44e68c5f0a7a2e842a68b130a86151c5aa8a490a8a268c65f82ef19b62dd46a28ba4997f2e842a6853d1a72151c4e68c5f197e27544408ba10a9a29242a28da70a8e2d9c69c8b130a8614f44248c1b137e273462f8d410e7234bc4948c791172268c41a8d27112a2d540cb872316ae1eb463087711212303467889c3045227fc6b38b1b191627741a984c71c2238ac5598d6512361abc6d68da3153e2a8c6b782b318de2a4c64649c399e21c8c5ab8a490a8a1dc46068b130a86151c4d189cd16aa31844848ba11a72153429e8d27112a2c744408da716ce212460d89bf183e1ce44948c7911720a045998835032e1eb44e18ce11c162d4c5d0854d0a7a29242a28b330a8e0a045898543139a34e40cb8b55134633c44e18ce118be35046978adb057228dc4f28cba96a723e46428c2d180a291c6038b53124235dc58c8c7d152635bc7158dac93ab15244ea8ada9387317c6a08d2f1a4e2b744ee89c31ae629e26c1cd83178133c63918b57149215143b88c0d1626150c2a389a3139a2d546308909197e22045d0854d1b4e2d9c69c853d1092306c4df8c5f1a821ce44948c7911720a045998d27112a1eb4087810702fe33c44fe8d831bae359c4fd8ce114e623e464a8e0b1a0a328c5f786af19d21de45518dad164a326457c8ab4997f2c4c2a18ba10a7a065c4e68c5f197e2e842a6853d14921514599854705022c4c4e68543032e2d544d18a5319c234e46938895163a22046d38b671092306c4df8c1f18be1ce44948c79117220d43918b570f5a31843b88909181a38ac6d68d6f152631f458c8a57170224a462f810f020e375c57b4b81970235144f08dc715ed32fe2a484f71b8e32fc4d64af79ace23e47058af694a727f45298b8098f329242a28b130a862e842a6853d1a72151c4e68c5f011a31e4577872316ae2c4c2a18ba11a72153429e85471a4e26e404689cd18be38846a0873917de29d444a8b1d110229242a28da716ce212460d89bf183e34bc63c836706c22ccc1408a8519c22cbc4948221134620d45aa81970f5a31847058771121233a43bc8dad1ade2a4c63e87850f1a35a464c888911362a2c52b8c2d180a291c6038b53124235dc47c84f7057232fc6fc8ca095df152457789d588d22752524cb130a862e842a6853d1a72151c5aa8b83032e2c7444089cd18be1c8c3d684f9197e305c52482ef05da336c5258d4513c22ebc14e8bd916ea2cd462d8df900962a3c58f8a79013e026c04c815b02be2c0c5f18229173d2ebe27c854d0a922ebc6f5851d1591292645c854d14921ce4693889516ae350471188490a0e0f8c1ee8aeb1c522c6c5f3869b0a52121c5548c011a42389470b89b31b5a34cc57c89bf184631f458c8a5718b1305e04682790442305c6da4ba58a920f5c28e84f7174a2b246e24d399a722e842a685490a3a14f41eb8dc51616273462f84f7174a152c2a3830f01ce288c2a28281170a10fc6708cf9174215345c283ff07fa34a267cca1318a22e4467c822918ca07446c24b859626150c2a3854b01ce065c69c89cd18be14f42a484f71742153428e83d7174a0c3c65f8b850a7a34e42a484f7139a317c5898543197e152c07381971742153428e83d7174a151c1878a131a8a31d42328b1b190e29844e18ab31b0a07246364b8583a20d3c5df89c31a1601b46328a691709288e21b8d39174215342a4851d0a7a0f5c6e284250a96039c5898543032e273462f84f7174a151c1878cbf18ea284c6288b9119f208a40e88c651386361263acc5f1a8a0ffc5c082ef18e92bbe7108ada9a732cec2a34adb8a9a2b6c6e3cdd707c6153428e8dd707ba371a4e6c53d174215345898543139a) (ReplayFast.packedGroup 6 0x364c4f68b130a86065c2a38a4901fa384c5c98a2d1092284c0e38739183a22e45d0854d19de1524251851d16f21e145988b1d1706225444088f7031e324c3d68a15147e32ac4848baf0e4a31c45ab8e171c4a36b470089bf183e32146168e1b05220e7c357869b15322c4457c8cc91a9130b65898543149233bc5d0854d0a921474251854714262de44f6819701fa384c5c98a2d1956242459888f7183a22e458e889511021eb40c78b83175e1c945ab8c711c4a38044df8c1f190a30b470b8dad142a28fc21b884914ba1ce43c28c9318a232f45f38ccd1ade077c6ed4d6f8926020c419869b0d5e35bc54c8b111526332470a8b5918fa226c5fe8b191bbd364e2a281df1b25352663e88891632226c6bb89c71a91377e6bb8dde975f15242a684a3032e03f46ec8bae99572d542a481971956348c6e484df1406351c50e8cfd134e322c5f649ed9626150c5aa8547174215346778549094614740cb8a4901fa27b42a2803d13460a045b3843f087a10ec6a88b9d146a28a40da8bab1c262aea5b3c8810a8e27b42a28b6710922e842a68da7183626fc5898543134620d44948cef0a922de459884a30a3a284c47b8a49031e34f40cb80fd01ce30f42a2828116aa364c6d181bb15ba0b1c26f8ded029a2faa61ecc3d14d934f64848d3d0a9a15242518adb1a82371c27b8dd71bd60f8c5088469098e2b1a69ec72516ae2d9c4248543032e03f43d68e1318e234f42a1819719d60a2c64581cd1be134f670b88b91a7927b6424892919de15245bc8b3117421534251854714262e0c44088f71626150c0cb8a4901fa324c3d6843709ea28546ca89ed1bfe35f439c8e131a9628b45688a5d038e26e445c8a771426151c0e38ba10a9a33bc2a484a3198614745898543032e29240c780fd01ce13545e584cd199e2e246f18d6b026e08a470d8cd91616381414781fb1ba62f145048b6094ef242460584691c362b6c148839f0e4a31c4357869b16ae2a8c54c8a771c4a2a7457c8d33148230ba605c8b919de2e842a68a150a8e284c5c18549094613d46ff8d4b0e7210dc424851d0f0a2cc444a888111ee2c4c2a18a49031e03f464987ad18a22e245f38ccd098e124c0418deb0d361abc3b8872518e2302c5508aad17e62a6453b8c0d182220fc6648e15153a2be46998bf118252de6589854316aa151c524854b16f2039c1a78caf17be2f32657ccaf11722c4c2a18a4901fa151c2a580e7032e0c3c6dc8cef0a92284c1a781d1177e342c6b186af145e36ac485888117421534251851d11ee063c64987ad12522f6c4948caf11722c4c2a18a4901fa151c2a580e7032e0c3c6dc8cef0a92284c1a781d1177e342c6b186af145e36ac48588811742153425188f719261eb427a8deb0e72384c6388725154629d46d08bfb14d636b460a88491c0226fc6178af90ee22c925edc545007a369c1408bdb161637b46f5872513e22a7c53a8739154621247008da1137e29ac61789b31b5a2be2657cb130a86292407e85470a96039c0cb830f1b72284c1a78caf1b39284e5d0854d19de1524251851d1626150c0cb8a49031e03f46ec8a1295e3018c5d0854d19de1524251851d1626150c0cb8a49031e03f40468af119f633ac13c8a1318a22e44114835300da097c69c824f04a22c2c4fb82691a2a322c01a8c4701462ee408f89ce99df2e842a6854719de12a459d4cef974233bc5898543032e29240c780fd1bb22b5a677c5471742153467784a9167533be2a38b130a8633bc5b98a491876065c0c780fd174215345aa806d165a2b840448ce304522f245af8c95069a0d0c13f8285012636ba671cb2d0a8e292461d8cef1626150c5b98437032e2e846718b1b01c60d4c5594b2d99de151c5248c3b1626150c5b9806d086e065c07e8ba10a9a05346718229179232541a6834302c22cb2677c5471742153467784a9167533be6778b1e96bf11a4235843716be2d4258fc547149230ec21b8b130a86065c0c780fd174215346668b1f15c205340a78b3b1a4e2d2c63b822908d611a45a88e131362323c56881c71376386c5c78e05049e0ce419d828f02be350a63bcc770a8e292461d84371626150c5d0854d031e03f4666819715c205340a78b3b1a4e2d2c633892917061dc4424888111721eb45938b8718a22f9c3c2852b0a3223e424984870d36302c6068bfb1682381c6d68c151b1e26fc55488811626150c52480fd032e1dc42a38c3b18ee10dc5d08b8317ce124c34d8c0b181a063c57087850a9a2c9c2958ccd170e1464243814d029e2d2c6338b411c0e2fec3d68dad182a363c4df8c5111f22c7c5468c4b1926350439c8d2f09aa32ac6228d409a5f383448487790f1a2c4c2a181970a8e292407e8e13174215342958c771a4e063c570814d1092220445c87ad1a5e14142638dcd1682246c65d8d6916f62be46b34aa98e4a26c45548d910ef21e346b48af9185e242459b8cab18c12d2e5a589a69a93248447e890f1a252e3e5c78d49137531de5898543032e29240c780fd19d6151c63b8c8b039a0a2c5d0854d160e30ec60b8d27136232bc4e04b079676151a5d8c13717612f3615389a699c726bc4da806319c632f45f38c9509262f3269ecd3d185d359e4948c2e979b2f346b34d139a262c1a6efcddf11fa243c4918c09148e301c5ae891d17ea32446d54c2f912a)) (q (ReplayFast.packedGroup 4 0x63c07e8dd9186927b65d0854d19de1524251851d1626150c0cb8a49031e151c4f6806d176228546288bc906a60d341a18de319b20d7c1798a970e722c4c3d68ba10a9a33bc2a484a30a3a150c0cb8547142627b4534854b1492063c07e806d18a22f246c08ccd01061abc5178c931c1a385c6d68e25069a2ec41a18a1506a6378c66c835f1a322cc44848af11172018c12f8b1d112a220447b8baf0e4a2a8c4d98d33137e307c6428c830a92128c1408b7d14a233f469a4c839066320c41e8c7d163235dc4908d13121e23f44e3889b111236344248850952f151401e8a9698a32e842a68cef0a92128c28e8b130a86065c2a38a1313da01b4524818f01fa31445c48d45199a0d4c0b1808914c6319250aca15174215346778549094614745898543032e151c4f68af100c626d44d7825f16aa29240c789a30502379467f8c8b01c633645598a8106a60d345c482291bfa2824695836f15220dc250ac5450e7224a4677854917422c4c2a181970a9a128c2a38a1313da29a42a58b310a3a242457888b9136a01b444088f71492063c07e8c930f5a10dc50a8d95175e2ae4605872518e221245e48b571c2e389460d8d811b5a26fc6668c2f01062a9457c4a6980da15341a78a691a0631424f6c9ed0a8e2c4c2a18197149203f47098b93145a) (ReplayFast.packedGroup 1 0x150469689ed0a7d34b62a3853f0a7234b41cf8a8693db27b45d08cef0a922c4c2a181971492)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800400000404000080000000000000000a000000090000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800400000404000080000000000000000a000000090000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800400000404000080000000000000000a000000090000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 85, 87, 155, 174, 182, 206, 219, 235, 250] 0x40008000800400000404000080000000000000000a000000090000000000000 hsat ?_ (by rfl)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j7.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
