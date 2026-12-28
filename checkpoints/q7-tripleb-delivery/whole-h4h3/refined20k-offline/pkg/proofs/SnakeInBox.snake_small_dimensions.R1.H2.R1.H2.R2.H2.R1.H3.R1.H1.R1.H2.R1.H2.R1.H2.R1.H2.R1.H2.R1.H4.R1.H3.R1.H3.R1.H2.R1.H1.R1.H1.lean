import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722d44c839)) (.fork (leaf 0xfa1742a81d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a472869)) (.fork (leaf 0x15623c45883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c63897)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a452889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c457891) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ca354628c3)) (.fork (leaf 0xe61ac33863) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13625c49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021c436851) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae35469853)) (.fork (leaf 0xf21a433849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1c22844f821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1f61ec3983b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb4561234)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x10aa13) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762bc5582b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da39462865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1762d459833) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xda1a432845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba35462895)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5602c)) (.fork (leaf 0x10e1a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12622c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2d45683d)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b43284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1a23346288d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea394718c5)) (.fork (leaf 0xfe1dc39867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1622b448831) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1c61cc35863) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16e2644b893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc29833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c45782f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ea354698c5)) (.fork (leaf 0xf21a432849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de39c63867)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb8569236)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619c32863) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a224446889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xda19416825)) (.fork (leaf 0x1622b44682d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c234466851)) (.fork (leaf 0xe21a433865) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f63cc758e3)) (.fork (leaf 0x1722d4598a5) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d232463889)) (.fork (leaf 0x1ca1d436865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644a889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21d439865) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x73066)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a473869)) (.fork (leaf 0x19224444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc157b2f4)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc217c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239464869)) (.fork (leaf 0x19a2444688b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12222408809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1a433863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d639c71863)) (.fork (leaf 0xf21dc39867) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619c31823) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f636c4d85b)) (.fork (leaf 0xee1d439833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc5588f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b635469853)) (.fork (leaf 0x1d21a433829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x10ea1b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee39c71867)) (.fork (leaf 0x102a03) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb6565234)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1021842c821) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16224447889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622b45588d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c2344668c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e43b869) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1151c7)) (.fork (leaf 0xd219422825) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4768e9)) (.fork (leaf 0x1422644b889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xd219c32863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x6604c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x18624c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xbf57723a)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822fc5b89f)) (.fork (leaf 0xbe15c2781f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f63b47586b)) (.fork (leaf 0x11318d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646b899)) (.fork (leaf 0xe21bc3582f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62b45588b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x128820))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3a4728c5)) (.fork (leaf 0xee1cc33837) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1b432863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee1cc31833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xba56d236)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619431843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1021c43786d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a433865) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1822844f891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb255d2b8)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d432825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b22e44c889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce394718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x110619430))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x179eec2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235c4b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1622a453889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239c64869)) (.fork (leaf 0x11e23445883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xc357f23c)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfa1742681d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21b43284d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x14620c11803)) (.fork (leaf 0x1d22c454889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b63346588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d639c718c3)) (.fork (leaf 0x108175) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e22c457831) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334648c5)) (.fork (leaf 0xd619c31823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f636c6589b)) (.fork (leaf 0xf61dc3a873) (leaf 0x132834))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21e434867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x16629c51883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c63867)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842e851) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63ac718cb)) (.fork (leaf 0x12223c46889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x106a0b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1da3ac668cb)) (.fork (leaf 0x16a2cc51833) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1101c7)) (.fork (leaf 0xea1a432825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de39c5786f)) (.fork (leaf 0x114197) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1b23542c855)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x5b036)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x18622c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1141bd)) (.fork (leaf 0xbe16c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3ac718ab)) (.fork (leaf 0x10e18d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x1da1b42682d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda1341680d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da3346284d)) (.fork (leaf 0xde19c31847) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e26c4781f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfe1dc39837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16e2d4598a3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219431825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xae15429813) (leaf 0xde19c27847)) (.fork (leaf 0x15e2ac5382f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea35469855)) (.fork (leaf 0x1d21a432849) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb956b236)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xce19431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a228448889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63746d89b)) (.fork (leaf 0x108a0f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x17a2b44682d) (leaf 0x167ec829a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0xd219c32849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x107145) (leaf 0x2023e4748d9)) (.fork (leaf 0x1c22844f899) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c71867)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb155b2b4)) (.fork (leaf 0x17a2d4598a5) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1b232462889)) (.fork (leaf 0xea19422825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d439865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56831) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c63857)) (.fork (leaf 0xe21b43582d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2bc53827) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19226444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11e88c)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 52 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc217c2781f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x19a2b44888d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b43282d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15222414809)) (.fork (leaf 0x1762bc568ab) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d636c6584b)) (.fork (leaf 0xd219c31847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xf21dc39837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c456891) (leaf 0x180efa2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca33462845)) (.fork (leaf 0xe61ac31843) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61d439853) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba15426845)) (.fork (leaf 0x1de2fc588af) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635c69893)) (.fork (leaf 0xe21a432829) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16a2a4528a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1021f43a85d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11b806)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f63ac5586b)) (.fork (leaf 0x14224446889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646a899)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233464851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1101f7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021e43a859) (leaf 0x13783e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac728e3)) (.fork (leaf 0x10d1b3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1a432825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x6a054)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13224444809) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc05792f0)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15e2444788b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c64859)) (.fork (leaf 0xe21bc2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xba1540e815)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239462865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13683c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1da394668c5)) (.fork (leaf 0x1762d4598a3) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca19431825) (leaf 0x12581a))) (.fork (.fork (leaf 0x10613d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba3546685d)) (.fork (leaf 0xe618c29833) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61b43582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4e01c)) (.fork (leaf 0x1ca2d452825) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043f841) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbc5712e0)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16625449883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021c437831) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63cc758db)) (.fork (leaf 0x14227c48821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3a473867)) (.fork (leaf 0xf61cc3583b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb355f2bc)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d236464889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10813f) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ea1d439855) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c457891) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a452889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15623445883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc3d802fe)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45a839)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15626c45883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be35c63857)) (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x12620c09803)) (.fork (leaf 0x1722c454889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d636c668cb)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc48831) (leaf 0x17d6f32a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c31843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a433829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16629451883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c638a7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb4d62234)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021842e859) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15e27c4780f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be27c4781f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x10d1c7)) (.fork (leaf 0xea1a432845) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3ac5786f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ba35462855)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5a034)) (.fork (leaf 0x1131a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14622c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbdd742e6)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0xfe17c2d84f) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ba3346288d)) (.fork (leaf 0xee1bc33863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea39471865)) (.fork (leaf 0xfe1dc39857) (leaf 0x114621440))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x10f1c5)) (.fork (leaf 0xda1a432863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x10e1ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439853) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16eed629e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d21e434865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021fc3783f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb8d6a236)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 54 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18e31461883)) (.fork (leaf 0xce19431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16228448889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x131832))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x15a29416825)) (.fork (leaf 0x1da2c45682d) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e234466891)) (.fork (leaf 0xf21a433865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844f899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c718a7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1722d459895) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1b432845) (leaf 0x12689c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x202384688a1)) (.fork (leaf 0xf21d439855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21b43584d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x79072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15226444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11e80c)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44688b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d636c6588b)) (.fork (leaf 0xee1a433863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4d88f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc39857) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622b454831) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1aa33462845)) (.fork (leaf 0x1c61cc33863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61d439863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x20230440841)) (.fork (leaf 0x17e2c45788f) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x110a1f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021f43a86d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x10218428821) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a224447889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e2344668c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e43a869) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1d239c728e3)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1a432845) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023c4688b1)) (.fork (leaf 0x1722644b889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1101df)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1766e55c8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x6704e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c72869)) (.fork (leaf 0x18628c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822fc5789f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3ac658ab)) (.fork (leaf 0x13e2444788b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde13c1780f)) (.fork (leaf 0x1762bc558a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ce19c31847) (leaf 0x1288a0))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3a472865)) (.fork (leaf 0xee1cc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ba354668c5)) (.fork (leaf 0x16e2d459833) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xca18c22825) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61ec39853) (leaf 0x133836))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235462895)) (.fork (leaf 0x1d61b435863) (leaf 0x12c828))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x87)) (.fork (leaf 0x16a2b452825) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043f861) (leaf 0x124e42274))) (.fork (.fork (leaf 0x10c159) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619431823) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13625449883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1021c437869) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a433849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1c22844f891) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x138840))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb2d5e2ba)) (.fork (leaf 0x16a2cc52895) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d234464889)) (.fork (leaf 0x1ca19422825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f63cc59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ae34c63857)) (.fork (leaf 0xda1ac3282d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22a453889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1d239c54869)) (.fork (leaf 0x13623445883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc357f2fc)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2d857) (leaf 0xc658523e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23a472869)) (.fork (leaf 0x15a2444688b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21b43282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x18620c21803)) (.fork (leaf 0x1d22e454889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x11419b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d639c718a3)) (.fork (leaf 0x10a175) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c4568a9) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619c31843) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f636c6585b)) (.fork (leaf 0xee1d439863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2c4578ab) (leaf 0x16b6cf29c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1c62cc51883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c53867)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb5d64234)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 53 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1021842c851) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63ac718ab)) (.fork (leaf 0x14224447889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23646a859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e43b875) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1e62d459893) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1131c7)) (.fork (leaf 0x1ca1d434865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x114a27)) (.fork (leaf 0x13225c4a889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ec35863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x5d03a)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c728c9)) (.fork (leaf 0x14624c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11d88a)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f63b4758ab)) (.fork (leaf 0x10f18d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3584f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762b45582b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x19a3144684d)) (.fork (leaf 0xde19c31827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be27c4b88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ca38c62865)) (.fork (leaf 0xee1cc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x16e2d459893) (leaf 0x184f02602)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce324638c3)) (.fork (leaf 0xda19431845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61dc39863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xa213c2684b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d21a432829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x85)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2022043f87d) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb9d6c236)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a22c448889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63746d85b)) (.fork (leaf 0x10c16f) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2b44682d) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233448851)) (.fork (leaf 0xd219c32829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x109145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4c821) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb1d5c2b6)) (.fork (leaf 0x17a2d459895) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1d432845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1d439855) (leaf 0x110619268))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b435865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a473869)) (.fork (leaf 0x1922a444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc2d7e23c)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x10e1e9)) (.fork (leaf 0x19a2b44680d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1942682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x15e2b45588b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1da344668c5)) (.fork (leaf 0xee1bc34867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4781f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21dc33857) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e22c456891) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca35462845)) (.fork (leaf 0xe61ac31823) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1cc31833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xda19426845)) (.fork (leaf 0x1de2c45788f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235469895)) (.fork (leaf 0x1d21c434865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1de39c638a7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb7d68236)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023045e8a1)) (.fork (leaf 0xd619c32863) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b45588d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234466891)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x129822))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1161f7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43a839) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de3ac738e3)) (.fork (leaf 0x1141b3) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b232463889)) (.fork (leaf 0xea1b432845) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c4578ad) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x72064)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15224444809) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe17c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15e27c4888f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac3384f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239452865)) (.fork (leaf 0xee19c2b837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762d459893) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xea1b434865) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1726dd2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d61bc35863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x4f01e)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043c861) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbcd722e2)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619431823) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1a625449883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f636c6989b)) (.fork (leaf 0x1021c436869) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822844f821) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11a804)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c457831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a452889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13623c45883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc4581300)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27944f18afe8537106c575429991062272149c9db15e10a463558b7d0d590836572820d15c61fa43f1428f909a2bba146caeb0a3e0cca0b6c6d502cd025604a853502d90a2e3b7876685131dbc3b98afe850f040c07f80070ede20c2142c91f15fd0a0e7c4817b1f150a065738201047509fe3af8b930ec109f6570873b17261ce211fc23f15cd08de11b8aec847708ec573427b95d609ec5aa833084f70cd457542798ace2bca12ec2e305ba0552038c0710c9e2bb2118c2eb0461096e377875e84b305c436787150d9109161228b47047d095e1e083bd02b10956406880f15fd093e57385bd0412067411d424d888216642b1424992be258c57f4233922208ca123c953129a2bfa11bc13b11da08ce48a816684630b9c0aa422b8ed22e3c3b14225822e04640ac42218b36158a10dc84713ce26a210bc56304270d9c1b2815482772bb4474813b11d908462be87c6841f2b741fe807101cd08161ae835b02a907ee19d834102b107e67d68fbc831f063c6ea41f7831e374a0fac18f1ba107ce0c78dce83e3063c6e641018202339a0f7c10119c907b60808ce283d7040467041e98202337a0c1c18319b1079e0c18cd683cb060c66a41e38306334a0f0c18319a106160c28cba83bf061465c41dd830a32da0edc1851969075e0c28cb283a3069c62c41cf834e315a0e3c1a718a907160d38c528387062c61b41918322309a0e0c191184906860d08c188357068460b4187981206ac0c38bfa837f06ac5fb41bd95b621820ddcad70c2505a656c8168811f2b6404741b9909e2bba0dbcadf011206d620c810883671ba43b341b18eda1b4c3a041af8d721aec57f41ad95de21144f389aa821b043456f41a99bce37a40d1c2cd15d5063e6e480011b9506363f387e90fd61fb40b388af11662bfa0c4c06d00d10236330808d15c9061665781711961060e6668ccf02cb1bd437b8ae502ca2bc20c0cce919d605fe3898ae08203336c0ba8cdc81eb320c07a8c848017002c64a8c83190a05fc00581a5034e32540808c4918b231ac0058c9718e631f20bfcc5d165a317a080cc85190630fc5918c40801706b408081a718b6069462681a3187a06446168183030206140c4818d02fe002c7dd8fb91779002e0058bca82ff05fc5ec418d831a2f8a0c4c18917e106160c28c00830306046084183831e307a080c1a7034a062c0c881a118de31c462e8c5f18b231246258c3f188230e46138c190202061c0c18bf917f62fd45f480a117cd04066048c03180a04040d441ad98e632020d5c1ab17ca05ac5f341ab83062fa20d4c69115bd069e627817318a106960c581a31875062e0d281a70316061c0c18c0b181a30145fc8bfb17ea2fa404f8be6834f068460d41a5832230a20d1c1a30342063c60e41a3832230aa0d0cc13000630520c8cc2102de308a0c7c1810316303a0c0c18503022ffa0c2c189030a2fba0c4c18d03122f820c6c18d031e3ee47db8bba831f002c5e4418d82fe2f5a0c5c181030e2ff20c0c18503022fb20c2c189030a2f7a0c4c18903163edc7da8bb88317002c5e3418982fe2f520c3c18103062faa0c0c18503022f720c2c185030e3ed47d98bb6830f002c5e2418582fe2f4a0c1c18117b6060c0c28fb11f5e2eca0c2c00b1781060e0bf8bce830306040c18fb31f622ed20c1c00b178506065e8817f95b22f32005cad5177d00260048b79001505f60048b77001505ee0048b75001505e60048b73001505de0048b670015001e0048b4b001500160028b0f000d05d60028b0d000d05ce0028b0b000d000e0028b09000d00060008b07000505c60008b05000505be0008b03000505ae0008b010005059e56d8ad715f5056656c8ad515f1055e56b8adb15ed055656a8ad915e9054e0058ad3001105460058ad10011053e0058acf00110536566800a82972acc00541499562002a0a3c971001505164b7800a828321ec003413f90f2001a09ec877000d04ee43a8006827321c4003413790d6001a097c833000504b6417800a82531c1c00341278e0a001a092c703000d048e380800682231bfc00341078df6001a082c6f9000d040e33c800681ff19dc00340fd8cea001a07dc673000d03de338800681bb19bc00340d78cda001a06ac66b000d034e334800681a3199c00340cd8c7e000a065c63b0005032631a8006818f18cc00340c38c62001a060c62f000d02ee3168006815318ac00340a78c52001a052c627000d028e3128006814317ec001409f8bf2000a04ec0070bee001204dc0070bea001204cc0070be6001204bc0070bde0012049c0070bda0012048c0030bd60002040c0030bd2000203ec0030bce000203dc0030bca000203cc0030bc6000203bc0030bc2000203ac0090bba002a039c0090bb6002a035c0090bb2002a033c0090bae002a032c5ab0011018e2a0800880bf14fc004405d85b2001202dc29300010166147800080af0a1c004405582ea0012029c1730009014609d8000809704e4000403d8152001201cc0a7000900de0528004806b02840024031813a0012017c09b000900ae02e8004804b0164002402380aa0012010c0250001007e0028023000d00760028021000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x6fe0c08cee835707141ba8383038206ac0df83a8892f1b74571449580762b721e3ceb91d6e0f1c75b83ff1d710f1e4aa8aec842f2bcc2cb821682731db409c437395e2165c1e340ad80020dca041c16f015a020c034449382de021c034424d82ee24944ba417182de01b41aa8068828705c40c9815f02850836100820c836306c45704037849a2bca017c037005e0ec201cc03100720ec2248c3b716420ec2120cae7047a2cf4120448f95c61f3c5bf87cc891b2bcc2b68b470acd0b0e1618ade815705cc055448b8ad62bca243c56315e512162b68af28907128c57844818fc22b9223fc7dd15c911f63e58ae288f71f2457144798fbe2b9223bc7db15c9001e003883088eb1d0c570438d871a2bb2239c001106905e60bc8a6c88e326a4577446f93ae2bc20bdc17b156d11b64ea8af088d7277457840eb81d62b72234c1730cf5119e4778aec82d305940b4408f8116023a14ac001052911964768aec88c705dc4ba4461914a2ba222fc8a315d10e3e1c78aec87230e445764395872a2bb2216c17708590e4e1c98aec88bb05d4384445b82de01a2072c0e515b903be0778adc81cf039c56e40e981d22b72076c0ed15b90c2e1858ae888b305ac013430986122ba216dc00505b5115e2528af088ab12b4578445389562bc2228c4a915e101860018060888b05c4364422384462b92197c32f15d50c4e1898ae886230c44574443f93562bba21ec9ad15dd10ee39f8ae088731ce457044378e822b8221ac73b15c110ce4d78aee88632274574442f91422ba219bc33715d50cb61968aea88571f1c5714429934a2bba085c10b15bd04260848ade884f1594579442584822b9a121c24315cd09161228ae688471aac56f442182de191220dc6af15bd104e3528ade88231ab456f440d8d4e2b7a205c6a915bd002600485d4880f12ec2608afc87d32b843888a410e7d07760b887a504021b243768ae4838f2bbc5258321060500ee01d8ae90c1e2b820d0c1dd038e328c6528c9b193231cc56e811f15be320c6448c77034231743418c5e838f071c64183e915ba31cc63b81a118ba02d462f42d79d1a0b5c747440585de0bd40aa43fb95e2167c578816303490fe668e87751a3d043e0878ade83671db40d94105845604143b8816687eb24944968afe87530ea460341c7838e32321f9c3871ef90fb61c38f7a87d3071c6474383870630ca1bac37518850f9e44f8ae887cb2b8c3f587ca87c33d3c7a883e10a5e2bc21f1c5290a362bf21f0cf4f14be3d421efce3b068638f21eecd710fde35ca1edce8d122e3a3a1ecc8a514962b821ebcdaf04d636b21e8cd7f1b0235c46b98d65169235721e7c7d915c90f2e56e80e7164e03921e4c95512a22ba4170830a878f0b2c256430f95d20c4c589830e878b244c4878afe8787193c56e80ef162603aa1dfc8870757182c44e42738e2a1c640ab426b90462b9c135827315ca20b456f434d841608240aa43338de61d7a195c3d7122e2bb20e7c62303870ccc57541a7894e2bc20d2c52d0655062e0b58604830b1c8c38e815683070eac73c411395ca1bac3f487dc8203231c461815681eb2b7c0868b21022503ce1df83bb15f9033e71d834d1c79002e1e183c50202060c0c88ccb030a073c0e1800b031606940d38cab193232b462e8c7301e6317464c8c2f019e2b72079cc37189603d462f8c5d1936326461f8c4101e61a2456f40f598b2311c62b8c6d18fa03d464841c38386319c6398c7a839f31cc0e78c7d1926002c65643c5830233d21e1cd0719ed077e0c08cf28323077c1e181c7192606440e78c7e878732a40e38c8d190632146538c9b165e32620e3c19118e631ea0d0c18718c506460c381c318d1061e0e383c3078a06440d083a9030d0f161c18c3487870dd462243a987522b7c602862318050ea6601804f18090e9e6dd80071b790e6e6fa80051bed0e5e701888d1c090e2e763829b1d910e265708aef1e86293c7a2438795de3ddc1908f7482fb3e740be8f9e83a33e940048fa6839f070c63681d106ea069462441c3839e0e1c1c181c2870f0dd46234383985e2b8c618807115b9087e10f8ae486eb30fc0458c4086e70b14177829482731ba43b2413795de04e409b89a486e31f34571436d8db21f321b5ca3b145d096e12d815686d33c7c25f8f2086c72bbc4d58b9f135903fe56f80d701fe1a9a1afc8e715d90d1e3e28ae2820b1d7c0828762866b0c8457743318ad22bca195c2cb09450ca64bf898102ad0c9639e8ae086472bac20c804706590c8654a8ae2863f13cc27e8afc863b058410f431b816e02e40aa4319889e11340aa4315915a22dc0b3430d95da23b45cf88ee860f2b7c35480d30d490c164748aec8607269c57743019e3e27ac79042ff925624c40b342fd895a2cd4253404f809e2baa17dc78f0f1a2bfa014c02915b90be643f815685ef3dfc2d18f8085d31fd43f88afe85cb1bcc57842d98ece2df43b242d7924224740b342d5930e26140ab42d391022272168c33115d50b3e6918d38859b23c4576423d847a2b9a161c0d101ba1aaa15ecf5b02f23d7215ccb4504790ade74683c31d1d0ad60b3884311e10ace1a98568811b1c44517408b8116023456f42b19cbe39d2157ced502ee3b5a150cf8505410aae220856285532d842b542a78fc62b92151c2831f210a861418f8e853f)) (q (ReplayFast.packedGroup 6 0x6c6570876d0da606c45bd84748acf2b9c132856681bb1db40b340d181ba0344206458595c61fac32685748b072b8c40687e7091d15d6571847b170e11f20c3cc73030d07462ba8ae28357074401d81aa88a7386c71740e79e3e282c790402381d6008c07343d39d1a0f4c74741a795e2069c5aa84528b033bf47894325864a10ea232cd471a9d0bfe136823e82073a3417f8e8e81af035c068846481ef040c07b8464860b0b3407d83048aff094c5708a4103610bb617982ed02a907fe0fe81ff02a915f66eb828f1bb1100e75b84031d7115ee6b887fd1ae515e6128824b15f915be3f3856e85fb0bf4578445f96f6117a29dcae50fd214ea2bac6d915c10db6570825306da2b8a2b8cc9b193204ac098815885fb0b2417e412382460dc2295c26f0a5600222b7c7ed15fd15b67428e9a8ad7375c0dc8dd88ad32b9c1368567832e08ea2b2c0bb014610322b1c2670501030621a80c1086d15861f48325970e0c922afcf010ab73c5c795432b865605622acc4c109760a8c26581c10542077a2abc7eb02cd155617982ed0699154e385870f02ad15466a78d648a9b192c21045498606048c219454590920ad621880c308c108de57682370466193415a420d8402083457245438e222b822a0cae704960984122453f95ce092c12f8424841b1b9c106453d885603dc1b8453595de146429a452195de2b8436c8a4f08790ab62908ae4837306e41568aec8a771bac240414982922bfa09ac847085104ce09a813315f914e6305818a8a6f262c579844b8896262457840fd95da192c549850e81ab035407e84228a1f2bb4424850e8a6b2bbc219843d108a14ce36b8166827b10f409e83028a4f253c4ab829e8a471b5c23d45218ca61fac28ec2a7172211e228cc9e713d2059a28ac29d0529014616482948097014402584868a271124223815485fb0bf4578432186422bba201c40312ba2bb21ffc51312aa0ffc576451392b22ba2288ce9b1d3a0adc7408e631cd9143e57689510609143656e80ef163a03a20b0caf10b3e0584241450b80de03aa284cef91e1d07d67748ebd03e9141e7498ea68a0b079474145019cd23a0a25cce691cf912de7208e56896b06a471544b39c2e38aa1d3ce171c610e5e1d38396896335dc6c644ad9aee364a255c4991ac112a66a58d60894f352c6b341e983d234e20c0c1811a29129667e8d148947060468744a199fa343a24fc3d71e4a12e478643d7871612e4788438b87160f5c25b8eea87170e2c77d43d787ae07d425a8ebe87af0e6c2598ea8873707c42588e9483e307942568e7e83cb07942558e6a83cb07142548e58838b07141eb8e42838b06a41cd8e2c835306a40e281e503e2377a0d4c1a91c31071624f81c5094e369224fc49d094a363a24ec49b094635e224dc4990942358a24cc499093e353224cc1e9093a34ea0f4c1e103d234920f0c18103c234420c4c16f002608140c4418183ae060467f4027801e00340b5804704ba009a034c16f016e01b40ff806883f3299c30c41bf959621920c3c187191206fc24d8ca083af061c0eb81f919150fce24c83f2899b126426644c18982133227fcf1d1e6113ee78d8f3089f33c7479744f79e363cba27acef11e0d13c67788f0489db3acc1ba44e79d123a82272ce8b1d3d138e7448e9e89c3397c73b44df9c6e393226cce391c9d135e0f98e22831f36640c744d59b36063a269cd6f1b05133e6b68d8283df35bc6c241e79a82355a005c00b1a61061e0f3818718c9079e6308c7883bf3e4c26741c19f263e620c8c1911a31002e0c8800b1a3506860e08d008323134c0ef81ef03ce06840c88cc889a7070468244d18382340a267cf9502f90a8e7c382a287e73dcc1f944cd9ee20fca1f6cf6f07d9132e7b683ec89333d0424c44c19e7e12621d4cf3d075112ee79d83a887073ce41c144b99dee0e2e25b8ee686eb3b141ba41f79d8607da157cec1055e0e2c76742af855e3b7225bc4b5096e3aec1c58eca896f0abc76c44b59d4a12ce74884b19cf612b673384ab9caa12a671f83d79c520e6e0d48e1483e737940f941ed9bc607b20f5cde103d50e5e6ee81e4835307c41cb839b1bb606a46f5439b873637e21cbc3971c0d063e6d5818e83c736a40f141db9b4e076a1d3cda3038907c625381f1074e36841eb8db0874f0e9c6df44a79b1612966ba84a39abe12866a4849f9a6e127669081e99a1a07860c08cfa83af327c0df4181893606040f481e1198232740eb4181830233b224dcc8703f3318463a41ab97ea06aa0e8cbf3035505f60fc81d102fa3e8a0e8c1d11f5507e60fc849b02fa3e8224dc1d11f51126624c8f5907123d3224cc2bd1ec90ea61d48f5707123d2a1d4c2bd1ec50e0e1c18f5507123d221c1c2bd1ec10dd61ba838b1da50dd61578ee083ef07dc1c58ed083ef0abc76f41f583ea0e2c76641f5855e3b6a0f9c1f303ea06a46f941f5873638020f9c3971c1d07b60f681f3035237c20f9c39b1bfd07b61cb8e0c83d707ac0f681a91bdd07b61cd8dfc83d70e5c70541e583ca07ac0d48dec83d70e6c6fd41e5872e38220c7c18f03ca0f5c6dc41e5874e371a0f1c1f703c60f5c6db41e3874e37120edc1f503b60f5c6da41db874e370a0e2c1f3038a0f5c6d941c5874e37020e0c1c103da068466281e48383060467841bf837e07ac0f181db1985) (ReplayFast.packedGroup 6 0x11c45ce843c85731e84571423f95ce0ae411f45638ac62b9a088c11102cd11e6135826508f10a1648c82848c23297406e87110ed51786570876d0daa10da027c623009e2b7a269c357118a2bb2199c8250665090e573823d1656090a225caf10b2e112c0d241ef89a607bc6b88d731ad235745a48d5a89eb16f418c8486829b08042f04149829a05220a5c303029610fa208ce3b1c7a0f7c45a8ae886eb0324054841083d70dd427a41db83b607aa2fbc1911a5913d62fb84f48c0317dc78141f3855e3a4c75641ed83da100c0f98e248bf307b471045d583da387a157c2af0bf107de75881f68a5f14bc52e8af08a5f14bc575458d95c22044571453986521862283c0810a0d094e387853883a3094c0e884368887175457243d984a6074421a43bf877e2ba210dc21b15dd0bbe1ec8ae8831300340c4409185de163203ec09100f90bae22382ea85cf0b9c221860086d33c7c79083690c21185630a8ae68c871e5c323865108410cd62e0833514e20cc2320c20302fe201c11d463f83722b5c42844a589a2129231ec26b103e0912285c50b15b918ee13582670bb317645724639911622240ab41dd83ba2b8a31bc44115e118d64248ae88b1b110c2c646339d5e07da312c1950093012422c461982ae061437687950b931b4422245ab80fa055a215cae30c3210aa278cae310221b6430c85c889db18945774415882a0faa03ec07d00f21e542d540bf817e03140aa40b5816a2b721a5c4ed09e10d261a4834b15f918c674b862f8bf23aac157462d94023c8206ec77101b9049e0938166869738ec1a58e3c8a0f0ca44208472869338f471d834915d50d2e1a58aea83eb141c0fa462b91920d4c57642f9910a0be2314caf3084e2d8c24545c18b822b1c573462788f22e3423f46258db228ec181461b958e2b9a30ccb97068d185e5728d5b07ba35946bd41d795ba31cc0eb455f897617dc2af440795c61fa42ba435b919623340ab42eb86b60a7614e82dd0b1904760cf800d05d600b4309411b82360474203822487a336041e88d5b1ac918561218b2904750b4657581c316a60b42148c29115bd184e0aa831b08b118462628afc863b2b942cf831c8c1f02fc22d402b9ae217b46b94025804a00ac072445b810a116a248c5f71e010ece165849087632d341c8410b898e27ac578410982122c9c085428f87662d4c1d841b983720a3c574439595da0e5458e838e82ef05dc57f407180e22b72304c40100060562303c003079a05620afc15f0905175e42d8472821b010c08645af90fe11ca05ac0b50d062b7a09fc461056a04fc0b342038bae080c572422195e60804110434f869e02f420785ae8c0b106404483ac88172b7c2058b810821180e08d811d15f918061a882c90a29017602e81588bff2b8457786d9149e10d20ebc18703ae16c464145e595de20fc0e3430995d20c245ac83108ab305d40b344ff95de0f8478c84ff0bca15622fec3e10ab10f5e1e3856b0356100c24b83d689db0f1c27641f58ad60f1c0fa438b892e15ac1e381ab08060e2c78a42af878e0aba268c49709a10e5e20183968353125c20181ab035238c20f5c40303d5127624b81ab093a364a0f6c40303d9135e20184d68343125c0d041818356125c0c04191892e06420f2c1ab0806125c0f28e7c896b06ac24b8403096912ae24b81ab0955126e24b81ab093507c60d58403092e07c20e2c1ab092e100c0e28e56894706ac24b84a28bf706ac24b849d1b1907a624b81ab03d1075e24b81ab03ad061e24b81ab030d126624b81ab0932359a0f3c00b03cd141624b840303561412260c3e109810fce1f083f2899b0f8426643a987c20ea225dc3e1097513d62b584f489e315ac27841f7878e07da1bac3c71d6a0dd22fcc56b1dd917de2b58eee8beb0b241d645f3832606540aa45f1833a067c0aa45ef87a235146a745ed90021ff40b345eb8536259457582cb0759043e56f8419021e0434042804702a917a6574834100660c42038c07115c5179e573819704ca090a2f2cf2b1e5a0c047858f128bc73c7c2008f208bc32b9c13380b10849177e78f8f211402281c12441e18356125c0f083f9059d177619e833f15f9062e30d86070315176e1ef8e2f1c22386a2ecc477172e0f3a2ebc79b15c517563f5865308fd174e4f584c915e115f642083028017125c67b85d3001515ae77185371dc9125e65e8aef092e32fa1f0c3e115d506ae0d58adc880715ac2be8ae8878f2b741e3840315d1174e0d081908ba319f432c84208b9f147c27745398cfe188429c45cd87f233e22e5caf10596147c24145c984a60744215435f95da1934498835e805300fc0148458834b06945784401941628240b340ef87ee100457e402f805e00e407745c78116197c1d845bb82ae06142d945b7853625941db45b38cfe18840c545b19936047c64c414195de2ba44228461028210a20eec1570da206145718157065207722d7c3ef07d5028606580a102ad16b633e867f02ad158657087710e2215822d5c15705aa1bc412c45a9814e031c20645a787fe0fbc4a545a58142027c209459d88460294209452395c61fa4291459595c61fa436b83708b1f2934577427d95c2292c36c827c83632b8438881b0822310ac088847c8b1b0b1c14a45898d6a1acc57f45878eda1b9c3b4445f88be11821a2c34502b1))) (q (q (ReplayFast.packedGroup 6 0x3c7c2c78f2082bf35140e240138026003c0af41438412004c0a1411d8022003c08e418f831e07b225ac4b509ad1a760c784d683830a8c0e044e18d3a1382350c69d1ce51a7e34e8e708323064435041e39b2e078a2d1cd290d3d16862d08af1154e168c57245178a2e2baa345c1ff0d1513d627a8af28b7718e42dd467b8cf62bb20a6c14d15cd141e03d85068cbb163440945d1918e17422e4c7950b910fc605783f085270a4c57841bd834606f21cbc6f5072d17ee45588a90add001664d8c99000a15c22a6c65d0a9912762fd839685731ba415c41db893a076a37ccaef14722124181455b89ee156a167c2cf094d1bde4aa83fd06191bd66a285fa8de325942d686ed974e252a32dc65b05211a8e5728aa50cbe209437985d8805f00ec01745bf9c8e1a8a16fc5bf05bd1ba63008d7a8dcb187c20d46e38b822af410b46c588321b12370c88b111214e233dc843125619ea29dc2ad0a76059a300c3dd1ab90f3651c83cc800b001430c453395ce185412280b9069904260848ade881f14cc1b143eb8c023c5a16fc40f05be0faa159c20105651b7e7098ae915d6389c1ef84b68d4b1a9456f44ff9d3639b43198e8103d618c427f46dd9b2a078a36dcf1f0bda3c820ebc1d7094117d62cb8155042617d236bcd270d3d1b161b386c48ba3192c2e846cd9c8a1a8a365c1af0a311b2601281588d8f128416745d18f2e174216dc33b05b51b1604283ac88bb1bac4f486d70fd21172361c2cf1aa1104616784a887db38ec71e841111622bfa15dce8d1d1e0f4c15d42a187da0a82360ce1d1c5d0aee49882ba84b7061412d46bf9d021af672286a31cd917f66c881da876f0b3c6a88d6480bb0edc01a805c8667013c1998ade80a70224029455b8ab617f235dcf1f0d363c82304c60902a90fc6016802687d70d841f880bd07d5042604481088d732bbc35bc84914722a4c18146af87be384225bc4b3096d1ab63ca879702ad1aae42389b0845335c41148d728d532e343b1440d8caa1032222c6ed08891786570871114761782082c1b302ce187c08246a784d61852215c42b15c51a9630180f488572a4c36c842a8b931c7437685c88c0f2bcc2cb805109630d34243413b9d1a3a3c1e986070205031e57788470961029605280c70ec503de09d80f702cd0c7618e84b68c13084c05644cb89960a820ebc66d03ad13fe17b860109fe1822157c3570d2219b415741e18d2219b40f045fd85ee17f21ebc6910cda0d5c2fb83d687070d5c348866d0bee0f8424b856b078e100c0d5849f07050e2e1ab86910cda17dc1c544b786ae12da0d4c6910cda17dc0d4449d8cda1a4424e44e186ae1382158c35705610606336818083cb0d5c33686910bee079218ec66d0d220c72255c66d0d2212aa24dc66d0d22126a0f8c3570d2219b42fb81f0894719b425145fb8cda1a442fd41e98cda1a440f441878cda061a167c691059d1266348866d0931079e34881e680171a440058d411ab114161ab86910cda17dc28242a385ee0a8a150c2f705411a8e1ab8e5a8d431a4469f469f8d2234f234ec3571cb9155e3f48556838b1a441ab866d1c4e071234dc5ed02e61002256c4ad03b51a6651d846a8d2f105c00446958c1a059a349c8490cf50bde17b869315e23dfc5538f8085ef0bdc57246939efe16847c043d19ad60f42091c129024508a63f7822915c91a4669982031a6917be5728d5d1ad217ba1f2cf131d2e0f92347c4911e2d125624a830a8d1b091c166408d94820232258caef13ce10ca1aac4b1072d01a6043835500d11a2e0aa831b0426124a28bc2e10bba2bf428b83368d1312e40fa43b5876a2c941db42279ae2089c6b946879936326436086bf15fd11ce0ab835b08e51a160eb866d98ba02d462f42b99aa23594336420384060ae457342b38b360aca341c5d51c6516be46585ae8d03220444381568cff0ddc1db467b95da25441664253910a094a235cba7145d0f3652e8977145d057e57885130596057a0a1c51302850a4e1498ba108d50aee1e6892b057519e6165859f0c091566044839a89ab076c6bd8d9087cb18bc77e439b875a2d7c1d7411187ca0442157c5f7055e125c20181ab07363ab20edc5f703b50e5e2fb839683c717dc0f144b58bee13520c7c5f7031d0c762fb84b4838b17dc0e241fd863a07f457242bb8ab2056214ac2bb052919de5738265047519d657882cb06e60154241456795ce16f42b3467395ca209437986530bb100d61db8035075917264c085c88ce30f6c73c44659afe0f441ee84648cdf2b7c02680f48bdb042c2e981588bcf17b4571456795ce179c59485668af715ec571466d9afa351425446099de63bf22c7c5d30c11049e0608127086d140e46e88db060511be281858f15d111b6578846d175611ba1a2c9650cd9033e71d8e3d019e0d12336c5ad02ae22144a5447588ea2dec21b460982161822029cae504ce088c029821e8cd7015422a46698a3e12ba121c3d90485199e31083328ccb38ec18a8e3c8cc71b4c3f4876d08b91986575852d009a0cb20dfc1bf10a5194637684448c9f2b8454984f08bef367c2c68d9c832317dc0c886491a2506460c88d2a8c93347468f8b431a150d5e7298e5106ae2324576464595de1b64424862388522eac181413595de2a4c3f587e90a3204d40b346198d6e1af40b3447195de) (ReplayFast.packedGroup 6 0x220c14c8461022206340968575037607e432e455b9b122bcc1f1800b15ce2bc42cb8d451aa607bc34e8ae307ba2bbc51c8ef3056e13447518f0b1ed2190c2e086e30bc60ed41068d5b0cca059c6b484df108a35fc15886dd0baa38cc724869f09ca0d2c2ad84910c663a6c7438e6d0d9a38bc70d85fd060a2b8438d86d91a2610a46858a0905f91cd657285c10769060634284d115e2344c0c08d0b0ae214b433543fb89a211946bf871b1ad2344c6ad83fb1a151ba65718845132a1ba20fcc1f9102918fe579859708fa0de42e343b595e6080419d41bf88120eec1da41bd8c7e06fc0de4661911a1982399c1fb039d1cc60a886b30d950aae1558af286b32bcc110848715ca1bcc1ac472d95e6165c154460395e608845b182a88a2b0b1428a45b3910a16ca19dcaf30b320aa2152c33b0549130e52b8a3108d510ce2198b8b087d12f636c8744844f089c002411b823612f4261860287832bb403783c08e572e741f34087810e2b922a9c18d07cd11162a984448e4f0d54114c2290e4d0a9615283108e532bc428f844106e50ee61a9825707710aae2cb82aa8e3f0a9c38f847688b3182c22c472787ba00ac5728003044e0562392caef12ee13b2353c7710c3a1d92115c61f0ee208aa34acae10d2a0c92346c68d0d4e1762391c64d08d10f8e0c8868509a1012605c802d009101d62dc870480e701d403983e30e091c863888a5d08d50c161008ae31a8a0c120bdca930fda24a4501817a864b2b8438880dd06490b9657285a10b2e0b942ec470d8aae2b8a020c04101e91c1e579834d084d1986575841905961982380cf09137a3c2a218cae912a210c2076caef0db228ec09e40eb95ba03ac076803b07b1074651d81d08b4b18bc15b8e9688db197c2d2442795e6109c19843cf859610641dc416382ca058c1e743b18e220ec21acc5a10b2e11b2059c3590165058657882cb02c11b1e34286c683c3078457043af85960eba36ac6d5141626c224acae905c2125237fc191034233da0ddcadd007606ea302c60515d9087e10f8ae086270b8418946458c8a2bb22a2c70115dd076e0ed8ae2857315145704237846e2bb20ffc1ff15cd07a60f482b880930044024469383d21c32092c12515c10efe5d683be8baf25e42eb462785c21c1a2a6c8bf0a9914262848af289031a4c57642a995e60aa4243435d8c4e2b92041c35d010502ae03780aa82872b9437f8480815b0d94056400f801e050a195c32b1d190ebe2cf83ae80b71c441b5405980b2016c241471f8406168453b848682eb05d416b42978b3a059a14ac29705291c760608122871b06e41c6432b9d1e0f4c19541ff84ce07fc11d43c187820e42307c06d0c1d047e209811f0d61020e0368082875b005c00882130b360eb238dc6d707f22b82363cd0b15c233dc1fc86c68cd719ac24143b192ee0ec21a2c07b00ee01e41a245d7907e175a160c22502360b0238ccadd00660464074470d857217f234cce990c5d008e011825687972b741fe802d07950ef601d842e857f0ef415f85b68d1b2b9440f85d88c0b0f1434641238a7a048c0b345fb8b36181214ccae914720a6223ecaf30b2e144c246418d8e1a22a40c6411195c611f42fd8110815b113405643b194ba11aa024c5f300910e3e57683b1071d11966a785ef1ad6119233fc17f0d310dbe1b7867e89332b742bc850c81570f0403f811701550fbe165803485731a142688d130dae354424c82b915c502ce1f780b283b7126c0ed47179aba127238acadf190a16c425147138a6e1be207ecaed118e03f2387cae30c9610aa340c3f915c1141e340850702ad119e2338f28886f10dc577470d8ade22ac0c6445995d2292c21842c185821152057c0af08b1087e060816c810f021c10f467595de28ec4bb86748e170ac4271470789e60cfc18746d38aca1a6a33acaef0daa27a41b146458e0e04fa1d5c3ab02ad15165778ae308561b64549864d06c604f4093448f8a8a2ba221bca930c890c7e42084ec824b2b8c3698437024a123a0b6caef0a3210f4063816c8627177418f83128c8b2bbc52586448c5b18bc35f8e9687572ba444283aa87cb05640fd8045067108de11b823307c9117e22f8ae884eb2bc42cb867482132b7c0268275021116a63168f1e8acb15942d4843a877f0efc194418b8316055a2e5caf10b2e172a384c3a507460cb2383cae91752231c08082f907551b2e4f189e50d951c162c98696843f2b942cc8163043d004e57885970025042656f8419021118d630688af114d129e6a28d4f094e2b8a30bcd7b03c5147628e8ae48c03392427044ad86aa0f7457144ab95c612ac1ee8354886318d42184415819e05cc33243059a9e185a166c653054d076e256860103b504fe182813f059907de74b81f6816702cc20a42078bf238ca041c2070105116e109845a8c130c643044703824a059a380c29f15fe291c21f46ff97060a9a37ec203066116563688302894f129c15c45238b2a148c2c68071079507060e081de8dcb185c2fe46199936186464c40a595be0294372442796de109a37dc18709411bd6724869e8a130d8428444ff9c66392427084e309fd1ba62ab847a8a13165c24344ff9c5e1a7c3668e8509fd119e779850880c3384423340438086018226bce871d35119e1d385bf1c4e12ca1f2cb7f08cd07b61f28f26838b)) (q (ReplayFast.packedGroup 6 0xa3a166c7eb0599089e639823515ba1044113463786b619da054c0a90c6d0aa629b897d055104f6329871e824711c409e812280971624211400f8096003a33bc64302ad185e20f8e6c859f357416741e383c60f7430b41e38d86078a332c6cd0ab50e3609883210719078e6ae8d650cca078a335c2070ab9198e34084fe8873386c33542cf8d86198a053c6c3059d028e05380a3087119ae2a686228ccb3514208459595de2a4c4638101065216522edcaf30b2e11042424231846213ba2aec6f50bb61572331cd6509fd158630685608cbb162c2b9848c8cb703c46a384648a2b386c28a41d586422a4c54181d48c93082c2f8463f84c218521cbc681072d0e9e70e83a68c6f028c217445195e2115c5b78450854b0a9457442ff95ce02c417f440b8642102a315cf1f140e3c821f7c59707dd189e3328ae907be2baa067c0cf15d5167e222832b19f11566165859f083215622dfcd0b0b7d188e2ae861f9c4e38ba0aac04902a906de56f8047036d18462c6880b047908ee13588210475183e0cf8028867b2bac19e8409066d17f636c8aee80832b7c08c8040888b111436b85a30c9208d227fcd4515c6135427f83dd1aba10421b5c48715de14dc1b545f986422a0c1984125824a14f40b385190d5517d612b83908bd733dc0c3445988b22ba22f3c59705961b122ebc4d10bdd1756305827c8b9708d420841b5809a06d2230c84912a211820c3c1870dae168c32486fa8b872a4c19486f88b7f045c68985a3065633e437d432783ce0c9a250c4a909a207bc07884a08af712a426881ef0bde1282160c2c115e11576725869e8ab7392c35044e19c96138215fc5f9057d15362fc8e348a93175415f45158baa38d20f1cd7d03c513fe6be85fc89b31bfc6a944d38dfe3552005c6ff001506460c88d5289a306446aa44a98322002a0f0c1e1095112960f08d50888b1a1425243bd8d0a13420c3c18709490c4e1898ae8816b02d40ab430593221ba20f4c30515cd01ce356844480cf019c03941db83d2076a178c2f1077906ee0dd8ae880930b8c02442e58b360b92169c2d315d109e613c8af28967189c57444b18f2e15321c7c097071d12b636c86b6846f183444c8897046d129e43f88cb0bad127668986810dad0c9e0f7832687f70fec6c4849d1aaa063c36e8d4508c9128636e818e864f0c9c0c74117830e1342078cae51ab60f7404a406f822e01bc078449b9586126a24ec00b1aaa07ba24dc68509a206440058d890d3a07bc6a28d5286a30d4428a44758c3e18421ebc49b07ad0fde23a8ae087af12b438b438b87160f5c7944007901a001a095c12b022e0fda094c731053d041e0838129054d10d601d843481ab2bbc54980d487030e04579447d89622bca113c355093a15ec113442b95c6193421544738a9204fa236c62b09a62bca222c1570d9e111220fc5bf1c4e12ca004c41f0a520022219c97706d5102e541842687f7064434284d087ef196c56f43e382ca1bcc1eac6370b950ef62e1834e875b16344058424871f02742f343858aba153c1c7438188820cea1bbce2715d60afc26f86af0ba90cae68583f902d10c9e23286dc862f1ad423442d3947220fc16943058be619da13cc33116e209e2177c321150618a216ac6c70951005e29887048023005c0088af3088e085a0bac17506550b1e1a98155069a183a15fc4d91c4e38ca059c2ed01650a766a284648523196416a425f8832022416283ac846b1a14250421d95da01bc1ea83f7072507e64b0856e83ab02445764115822e01fc08a41cf95de21144f3813083771cac177418195ce362418285fc82d3344c36b41338dba078c1828d86826310cc577405380a62b92096c81b0515044612f826915f903963118aee81ab2bbc4bc857c80272bc42968012816f01ec56f88250b76259423640b590aa20ec23940959ad235fa048caf30b2e0d4c246408f93fe281457f405f95e60d4c23e405195e62b9c028820915ba2bc405b80b90a26165c15485c115e50166373866280a32b9c56e8af115e602dc05c85130e6a2b9c56e831b000202e45798205017a02d40588adf15e202dc2898b2900a22b740588adf104a0c6c05c8af3040a2bc405b851315d60a742028091058e2ba44418aef147218fc0dc8ae915e2147c5798add016e02e428985bd076a02d40588adf1652165c396847d06e6172c11c8235041a15cc2bb838106f20e140b285cf0e0a16dc38f805f08260a4406a8133039e039418a83bc80a30164045865f0cb217d414d859708fa0b242e3863f15de2b8c1bd837700a2172429c85bb0c4200ec20580e50262095c335832715d501667998adf15e608146418ea315e2144c639868515ba0f8c0058f691b122b9c5758e27053a0b1c7088597056e11f41908ae31a8a0f746a981ef0d3a044414d89650bd616dc15f803506de39e41bd837906fa014473283fb0dba175471984d903021c6c02c8aeb15e206940ea852d02b61b24197405980b20c5c71d86c7094e17f470d85c109fd016602c866b043a05a404a808e82232bc4579820515be2094575829d1c222b9c5718aef15d2389c79980010d0a104c2ce86210a7217443cb8e650ab6033408882010dc5044656f8825082618842ce829115e62ba451c8ae30b822ae455d8933022221142ab847b0e3e26543ac875308d504465748a3915c6) (ReplayFast.packedGroup 6 0x1fac31380030c1a137c1de8257056206442db83b301e2320c2ce83750dba0e1c41583e70302253c00b856f05f60094799401595862b9c576820904162bac1668ae915de000401a897f002901165038a01131e2ba455c898112fe2b941df8041129e1004059814e804b28840bc402380022b0c573820115ca19645788aeb059614b457683530406165c0d580230536259402e836f008a0094197411b8b1a0db429e83f6804700045618ae704022b94576835304060144011403999ee111201acaf115862b9c5768b4715de075405b83530b2e12140ad8a3b0db20804572820b0412080c00084ed01da10f40dc8aeb0a5a0b340d2837315d2059450084bf140e220c55c85e504b216b401a817f04e6196401c8aed06a6080c2c6822d0a7a01d42c7821d0af100e617f8149105602cc4b0894f0dda0334108847b0e5e154a01acaed15e22b0c5738b4715de1b640ea8aeb0a5a0dcc104820b059a2ba413a83530b2e12142f281a500a22b0c573820315de1b6451d8ae9023600040b282590b5a2bac441843d15e20b2c27681b901da2bb41a9820115ca165c0b180770cb2048c1ad80cd08f61fac3f7870d0b1e183401a80ab00720a6c1ba83ff0375058e5618ae715de0054000414982ca2b940838163054e25843f381488247008c321829b12ca00d42c7410795ca048c08382968047196457685a70356008c1c941758b1a1c720adcaed15862b9c5a3820b04120494575404b8ca6012a092c2ed069d048e3f5829c823716340608122822b3ccc25d411380e2193a084c537095a2bba020c639008103d603e80e18c7209cc02040df95ca1bac08982030d19033e2eb849c816720644158afe815f2bbc4bf857c809b0ea4026409d8c160f62031c6bb02ea07b2030cef30b0101361418388808316b40c5401584a60772000cae1008200540008ae9086d00062e08ac315ce2bac56f80b104da06d4042810915ca010400a8ae100be055457780010db22a4c51d897714ba03940dc80ad0cfe11ac12286410b1a013202fcae70326082430a404d95c21c3c139804c8083017c5748aeb15e214b400a8ac315be2b84573826d01622904020811515de1b6454988490e2610a42f6837280bf2bac5618ae700922bc42968adf04da02c420c8115036a0b2c009808504260554289825d052a0272026cae10db22a4c4bb8a3b0249005e1038e1b071e38bc1a586cd09ee033c18a4015957a00545618ae715be02c4576826d049e16f42b4820b032e0914575840515be013429282510b7a065c13680b10cde005c20c80df015e184c18c82c509de02dc19c80630d49005655e801502122baa00acac315be2b845778a3b0db23bcc7328aed190a045c67b818709a22b9c13680b10b6236245728d5b01e212841ee86dd002a25dc57582b706a619bc0da805f15de25dc5708a5d0cfd017e12280db01c2351413b8c731a9e07843728355057e3874158854d0c4613945628ae704da0214576897706022b847998615041202cc751834b00be082457682b71cca15b426b8e791cda0e8403083850599017e3198357054207040ef84bb1e561a3c78487010cc2016a00acac515e22bac2968aed15862b9c56f826d0162066c02083530b2e0b2c00a866f048a185406d80e104a2046c0d384570a9e056c2fa4015832a064c5788adf04da02c42cb82c7002a111c164805f05fa15dc0e480f5023610742dc852a839307240e684828713077c0e04387830e33da1c1c2a11e560e0c0e04315854218cc18a81c0870712ec0ef43158abe077a157cefd062907c60f88e99055d07ce74b81f286af124427c431589223c6217bce871d390ba674284e6857b3a1474e42a38952133a005c00b099d079e0f384ce83df002c0f742a19ed21302141cf690999077e7b484ca835701c4210417d870613640d08d13046a168c6a783d10dba1a0c37a8e851d3618cc2488f171aca135470d8e2f0d9a39b47408e970c5e3bf47898f2d07520a8400581ef096a152415884e3069613ec1f9817d05463e6a0bec1df02fa3ccc2e2861a82fb05f41ab866d0d2217dc1e3856b0356100c24b83e1093e3cd41418f5307123d1a141c2bd1ebd05f60be8f6b070e3de20bec2f71f0605f47cb82831f190b3612e850a84ef0d8c1c6400f801e2bca006c00d08b5054e13b8aee829f0b3457240b786a6197203cc153029e22c43f982e9062901ae03b8079016d019e035806685eb0bd4307435185ba0d42024c00d009112963358aea8583111425241a795e2046c29682c102b6069a288c2b109c90fde1fb80c10e0509de4238a090851066e2c88277001105de2d4862b02ee0da2057c04d03360bd4057438d871a10f2285c35102a911ce001805d051e0a6c045859c807300e428544138b6e171c20941258182049208ac419009a0452207c5a90c5606bc33b40059e3e3c8407384c900090f965748aef01fa2bb44248a9312a228e4194859508e5032606486b0818f2bbc54980c70a32103a0dac1b515bd033e73c8511019e3a121c7ce7909ce138c74282b71cc610e2067c61f0ab5027613a83e4813716a43158afe803f35cc1c78d70803b007c00e80ce812f024c04b86268037026c04e86268033006400d80ce88c3118457442c395da399415b8688853b0b0c23d413389a20a7409946779e3e3c842d485e3140e1622147c35304ae)))) (q (q (q (ReplayFast.packedGroup 6 0x27203bc00f15de220c04340458a62011200bcaef1106003c0118017089a021a00bcac3002e2b941ee8d5b0546362406f8e110d3a02345768ae715d62bbc55c8a3b0db2003c1808ef31c4e000455d807d004614dc1a982b71cca03bc0cb85bd08820bc422782790c2a3c24751831b0b26162c135826d04c209046a28cf7190609440c88187069203c46a784df0dba1b9415884a51c361394717834b0d9a13dc73684d700ee1a3c795804d1e4e3c4c77e86311d0239e425385ad01b103be5778883010e003a06fc883001e2bbc01180df089a021a06fc08d15d6008c576835315862b9c06f844f019209e206fcaef1106021c00740d98b42073c57289650cbe0e7c21180df0b3a0e540b381b90d661ad40a5854481932bb41fe831b02aa05c4036839d072102365618ae71106003c57780230416023405c8319010d023657788830046003c046844d010d02365618ae715ca2bac57782031106003c51d80230a6e073c000834d010e13a4312803b104a0ab419240878e220f3203bc2b70c6607dc7518e81024a060c0b8402395de28ec007897715862b9c01182010ace1c82011cabd0b822bb45618ae715d602dc1a9800f00022bbc4bb8a3b00ee18a424382ef0aee16842c987250372008c52e800e8047008c30a8261010e0104388846a80832ba42ee8aed07fa12cc1898309008203cc20480d90859021e577897714761b6421e89e301da2b9455d807d157217942d6808704da09ac57286590f2e041c0fc8478810f094c0ab407795de28ec36c800f12ee2bb45618ae700022b945758abb00fa0d4c1018209041602345618ae715da2bac577800f12ee082c10482cd010e16845728a3b15d2073c101800100ee03243398000819320941f184750a7501de0078077000102361668125091a2ba419085e5038e220c55c84710b5a06e44f189e50192008c00980b90c1210cc139865901de1464306808d0a3a15d440c80b3019a149c4b0894a81df1fac00ac6470ae9004e5748ab9110628ec5728abb002a146430680f5011a196457280130a3902360468ae881932ba455c888314762b9452d89b71376110c28c860d01ea196423f808d8fce063429383e6810f2974007407791062094046825305220b92011c1970cfd005657287eb055a004e1b6863c801f2af400a8af10b2e2b0c57385c10022004c132805f0c2a06542f9821308fa021c29b800e8027005457885c10022165c5618ae7002614dc24383670be6185457581d30895004e5728aef001e0d9c01188c9002a2bc42e08011174e01dc5618ae7152628ec57580130a5a0554574810912a221241b986d5027d02ae573831b0153184415c400f804600042e8801515e21704008859715862b9c19a800f09da0c6c5778841048228ec139858d057101de5788597002a008c1a985c115862b9c5778a930022003c154831b09da0904472864f00ed008e55e802280ef01dc57240718b6a15dc198402395862b9c57880230892111c18d8aed002a170403b8ac315ce2bc42cb8aeb0a5a170402280230a6e00545768353066a13b40dc8449088e0c6c120824b066215cc2bb8aef14761b6421e8ae5015213c425f807081532bac2e0801515e22b0c165852d08a202a45788aeb0a5a0b2c0e584508153074c30a407780d207a2038c07100810116137869680832bb407980ef072500d64a7825480472af45788597002a2bb41a985c1090d0056577871115862b9c1008ae504122d1c1018af10b2e000401180150ba22a4c2c280450a6e25fc4be8981065201040b58401042600d2022cac315ce0804572801515261b6400085d11476082c57880450a2602bc0b581dc808b080c5618ae704022b9400a8a930b0a00042e8802314761b645788aeb0a5a0dcc3288401015e010201ac2fd08f90096297846a802b009429b897d0029009655e8aed06a6008c51d8ac315ce0804572820b04122d1c1018af100020054220854f088e11ac18d85f30a5e150457582cb004a14cc31e826f03a61d6c228814f098a12fc2c780ef078100965618ae70ea20742011cabd00462a4c5618ae704022b9400085d114761b641048b4704062bc42cb80250a6e25fc4c08329008205ac109847d05fa054c2148557037211ec30388e10c72116416e8aea804b28ec1b14023957a28ec36c8ac315ce0804572820b04122d1c1018af10002005429b8441088e144c21e813108d60c6c2f98a8b151e2bac0aa8ae9107e211455d80230ea20742011c2ff0c7a008c33e8659041a130c3ad875d029e106c0d78166804705ac56181dd15cd005e0d08cf6802b1c445768af115862b9c5a38aef0412082c57582cd15d22ae44418597034a0594296827506e60b2c000803512fe26042d681d506a6121451d86d904022b941018015131e28245008a0702ea011403b801706b6033423d87eb0fde155c2c780ab056a11cc4a780b2802f00045618ae704022b9432c8aed15e22bbc5038a0115d22bac16583530b2e190c011840106f202a415a860d0b6e253c21780b3019100565618ae704022b941ee8d451ab6079c6c48aed0412082c57582cd1c221a745788b4715de2ba455c88830a5a09d41b982cb1c4e000401a897f130216b40ea83530b2e12140ad8ea314761b647798e6504063c2c79084290372211400a80770cb2046c011835b019a11ec20383050fda) (ReplayFast.packedGroup 6 0x25dc578853707f208b46398715076e13540ea8e1115ca1e5c7798ac31b120f746ad800b0d3a15244bb8f0b145217243888abb15722af4574888314961b640878ea3048a189c1088ae914961b6442281410852253c50189fd0ade09541b8421182ce03743068211097a389c732880d08a610e40c88f210136263c4a78634845b3bcc6428aef12fe28a450f8ae507ba356c5618d8900021c4455d8ab9157a2ba436c810f0a72182c11982d7048208b2122cae50f2e1fac323847a848316fc6c484d51a8a1542119c7710d4e1874354422d9d4638445748883149610c47328c85039216fc32d86dd0872356c005869d0a9214441a58adf0b6231cc7088ae91106292c2188e651a1607242df865b0dba10e44bb8f0b1ab62b941fc8ea319ee0fa4255876f034a0324319868f009205c40e081df02f23c8404d898f129e0efa106c211041908761a5811b031505fe57982011496180c15983810a6e1134227832115e214d418d860d0ee205fa108cae912a2123c4a284b105f10836574895104660eac4a8864b11e503d657286570d461bcc2538aa515be18ec07a80b104061ab41d685d482ff292c36c827d087605fc30841ff89aa07b20afcadf0b6232146c4815e83f32b9441286d9055a07e435689790bc900763888a5d0039043e2e08abd15e5036e56f80ab0162099c0a6825f049e043c06d868a83f319cc15685a10df904f6412813c83ef158457041f3902e0a2a00dc6bd003606920f8cadf016202ac0ff41ef833e067416341ed8b7e342c5708cf707f21bec1db41eb834205a46a2855083cf320c67b86fb03cd07a66418adf044e1a020f3c4110d010796129815683c327a402c41dd840603d20ccc3550331076e25286f503761a0c6a384371c2507663888a5d01da041205fc44d089e13ac05f407d8ba201f429c41d3807207ba0e6c4d903dd072e26981ee807300e426941c98bd6134a0ddc0a709fd01f652e807c801f18cc1f5800e82b739e415b8aeb07be056a0dbc453032102ae13380aa836b0bac38341b39a8a029a0d7c4f70c661a3c0b881790353077c0d3cac5038106961d38616818f2bbc4bb80c682db0554338816c82730c7c57741078a26142200ec13916fa06ca00cc5810032041a00dc01d00361c9a03ac52904d201d20cdcac300a106661d386171d01065e575851b067e0cda0c9c3a703231af40c980c90321003e0f5800e832b0adc0aa41839e4e060a0c9c2b70a2106461a5818b89ee062a007c4fb001d01860ba86f50ada18cc0f586c10d7a3a0431883eb09f605c40e081df00c204520c6c3530bb5062e0b8863303821a3c0bc81de82433a0417b86330d1e01240b881c103be05e408a81c5024216020c3c1db07ae38740d441859e5a0a0a08acf2d0229060e79683a882fb3cac14141799e5604520bace1d0a9905c679982a082db1384174416385620ba20adc60109c5055627084e482a30b041e841498d860f4209ac41f0ab504c63668e6e814709ac0ec80a2816b1b8405a40df81be2bca033c5b900cd004e0098ae280e301c457940b7816e2bca03cc15100f1019e1388066810b11042cb835305ce11f2006c3530e5a109c2248513001a0dec04240d98b321064165808900a60ee204ec6df1e26036477e404b9e56012a026cf0b1dfe3c4c7968467009900f60448aeb013a106401e83ae813b2bac33c85e7083207ec04e821281ef2b845718aed15261b642f080f7068d049671384a482472b946ad83dd063904861e98630815702ac56f40b58b920ca405a411b9cf20adc2b6410d9cf20b0a084c2c11ac9041e25b80d8810b165c04283ce81f7144c39640f595ca195c3f5835c81e7351423240ef95be0da436d82630242043206fc5130675036628085a481930adc26b40239dfe008a05fcae7017e158a062ce8100321af2059c1f103ca398c15b81f2813b097404e40ab818a06da051c04f0ed10276023827a811b05cc06e408782ba19a203ec1850ccd017e685805e80ef18c420a86be80c7013c12d405f95c233dc1fc85ca8097018c026404986ae13ec1808f0a808b209413f4041877a167a009c7eb01f615d2000c001157a2bca000c00115c1003e799838280032e9c2e08ac315ce003c0008265040218540cc859b0ace065402f8213157a29741b54001801e2b9403e801300022b0c5738aef086e25dc36c8a9314762ba405783630e4a278c4f281b90ba22aec2d680f504e616ac0b6813502d6194c326864f0082065c55c85bd05fe16243918aeb124a149417080ad01660d3405580450ca61624025841b12c2027c12a85fe808b113c277404195ca194c2e8827300fa18e455d89e513c610cc55c89b71376162423b8723124a02ca011c38b02f9004e561801315ce08042b3800f002e2bba009cabd004614dc0078ac315ce2bbc51d80130b7a1c82009c01315d62b0c5738aed15de003c011835300920c842a785470ae615dc39280450372005c0cb863f008101265618ae715d6004c574804915de2bb40118353001e005c226844f069a0324198401794760ec2009caef14761b64000800f15ca2b0c5738abb00fa008c29b8ab9002e0c842a7854b0bca071c21e85ad00ee065c226844f06360904009889715862b9c30a826d04d628ec36c800f0002090430883d909e209cc32386590a321b2c051841a8027004c3cb86ad04e6)) (q (ReplayFast.packedGroup 6 0x164373876d0e222aec55c8ae91106287c4c7898d03e60b640478adf129e0efc14c845f01fa1e5c01d8145080e148c06580cd0b4d000e0018aea800f36240ff4003957a2ba457786d9021e000c0058019021e2bbc55e800300162bcc1008ae90026005c578801b15d22bbc5618abd0006043c0058013002e2bc4785819b15762ae47518ae90db22bcc10086b91cca3bcc29f80011c4e362452583f91c22342c1598075064215dc2b98d4519ee07dc076834909b207340d081670d3a0cac11a84df01e606cc0dd81e3024a114c0c8840f02ee206c3b787f7000d006e56f80830156037a00ccaed0d71004e55e8af304022aec55c8ac3021e00640098adf017e180a00ccaf304020e04578871114961b6406d817f0b3601a4159860306a613d419081c7089a113c27584e9017e02e4238823f0476278c4f281d107b21624144803b112622444b0861308c6013c07f40138db2292c0878abd15e608041c08af1035a1a544b2810f157a2bcc100838115e20004511871115762ae456186d900321bbc149812d13c62794293829f050a16240098462803319544b2825315e608041c08af1094e16b400c8157129e05bc579820107022bc42cd82b30c060d4c27a832109d602fc05c8471047604a4211401984a60d6c378401395e60804525859b00d20acc301835309ea071c27580b911220f6411f400b95d2220c29b897713022bc41da807680072af45798ac31b1200043888abb15722ba44418aef14961b641fc810f1c223a8c6858ae51ab60f742e4800b0d3a004c03b802300f2005c02d84c315e23c2c0cd8e271de61ae473280190126000c04b860d0ee2137c25e8c73008200e432d86dd0d061bd400d8ae914961b6441f82d3029600d200dc07315be1c541db84d508a6064478f8f21038a132403f82cb0b2e10641dc401995d2004c57786d90d7239947798001110601e402d87111c4e2af457285c900ee005c0cd8f0b0986008c7088ac31b12342c1ee8d5b00161a7455d8ab907f2043c75182d700322ba457786d9002e2bc44418ae50b9201dc55e810f010201ec41f85af0bca02d40b38af306a624240ee8426803301cc64285bf0392196c36e854918e61c541db84d508a60494288834b1a8a0b541aa801b019218cc347804902e207040ef8179022a006435d407395ca292c129882512ca197c2d6835b00e61ab44a585a70356253c075856f023e1d640a1407995d2004c5778ac300f22b9456f810f157a220c2e4807715e6008c0488af108820754579801515d1024652586d901ea06b434a407995de2ba44418ae50b9201dc009809080ef2ba45258aed152625444248644804738445618d8900022b941ee8d5b00161a7403b8c85039216fc32d86dd0a9239e40098abd15de1b640878ae91d460adc03c8aef0db22ba4009810f157a288c5798ac315ca01dc56f8015064206347848abb1572000438883e303e62a2c1f686b91cca3bcc15b8c850b7e16c473c83dd1ab636241fc8e111d46342c63987151a8a06ec2088355034a389c74084b719ee02cc0114079802e2bc47858ef30d72351473285510e1613541a58125014a046c790818a8047043401140158e22292c27680ed037220fc05681ef00f201cc35681f702ce155c00a4079949605ac305834d048501de5778ae50b922ba44418a4b04a603bc574800104a639e40098e111586362457283dd1ab6002c34e8abd15e61c4455d8ab915de1b640878ea3056e0d4c048801709862bc47858e271de61ae46a28e6509b203c436e85490d061c2c1a580791de62ba471380171e162bc45798353056e39e45258e111d4620fc2f2843f084e01040c0807680f301cc07c8a8b081601e437a811b0c661a3c02481710382077c0bc8f21014a01040c040f99de639e457486d90d72399415b8e1107ba002c34e85490e160d2c23880a509aa01042a840ef95da2a4c4a88849020204fa03cc659104a38ec71e862707da01e4323858908d2203414340a595d2389c15b8e791c2201de0928453023618cc347804902e207040ef8179022a3c7c2c084c900ed02465728001104a2ba41298abd15e61c440878a2307c60b643b88091108a20fc0b386ad029d0246579835314961b640e3843f031a2bc40fc8518802738445618d8900022b941ee8d5b00161a7457785c9157a2ba4525810f145225fc0778aef12ee3c2c578897f1452287c29b8e11158636240008ae507ba356c005869d0b922af4579871115762ae457488831496043c75182530b5a0ca435680fd0ba219640cd8e65002625941ad86370b4e06ac020862701d6134c32d812b0dba07142a48e270d061bd43968ef3030206da009cae50ba2399457480fd1c2236241ee8d5b00161a74579871114963a8c73c81d50e5a0adc04883530596165c7798d4509b203c436e85490e160d2c009841907660e6c1b7837b01f203aa009c659104a2bcc64180a50b7e060421c811b0c661a3c02481710382077c0bc85e3081e1fac323801308d103be56f8c85016216fc0e4865b0dba1524077814115da2a4c42488b9041903be4bb8f0b15e214dc5748883149638447518ef304222bcc56f80670832165c73c872d056e02441a981810aee0ecc1f7837d077603bc732870b08720872108caed07ca182c2184141958636240008d0b15ca0f746ad8c85039216fc32d86dd15de) (ReplayFast.packedGroup 6 0x398c709849b0b7a36247518d0b0b3608841b28367074a0e642f882db0c2a07c4114826b04ce1864082822b190631cc0b989150c9a16fc0e481ed09461bdc7138cf70bde078c26a85e909be114c341839703b605640aa86bd0dbe0d2c26b85010c6618c41ab82af0096021c784401195e600ac0178f0b1de63a8c7318aed07b6000c0098e1309362bac1ef8e2709be362400083f90b7a2bc467b81a10656342c11a8aef0072052436e86830dea14441a58d450376114c35e84d70c661a3c27d851f14762a4c36c871105c20f8c39482cb04ea054c0088d4514762bb454986d915722aec1ee83f907b6398c5798ea3040608042c185851ab60c9420883550dbe14043188581030a07040ef81830c5616a404d85df0bc6091c1e280c30061004600882ab06ce0e8c38485f1066e18540fd808d014500c605d8462805f2bb45778a930db228ec05780010b922ae455d871111721bcc3928a5d12ee07cc423843d13ca278c12383c504921bb4186864d006900ae0098af30b7a000c57582e100560ff41a98351016e00bc001802b15e60d4c575835115de000457085bd04422b944bb8031033e07bc324847d15be0bbc2d088250ce60762018c0010006004c575802b15c22bcc2de835304422b941a88aef14ba28ec38885fd009201e41a6835905de04dc392812f037900be578805107aa1ca4165872d010a165c02a8649005a0bd42e782a5051e056402e84f30062102420b849880572b84576800315d60b8457985bd0056067c0ce821304422b940178af315d600042de802b033e0674109822115ca0f8c26e871115da000c170801314ba07cc5778a3b15261b644bb80d50e4a10f403e81b913ca278c56f80ad0c120c3c058864908fa05bc1a185a10a720ae455d8233075a095412380c70c76035c0698939049900be57887290596165c10b86070bb62bbc1018239045e06e41908a3b0db216142148153064a00bc2c7402b80062bac1708af30b7a00ac57887290a3e173c16584fd09e602040008d0b00062bcc2de8aeb00562bc467b81a10656134c3948aef0db20b842e7846f15da2a4c0a98ef309fa0f5402a816505963c2c38883f91cc60f7c73c80131c26126c6c48ea307ba019c1ee8cf703420cac5768a931e16398c7098af30b7a36241018201026606042c28d5b1a8a152421c816300be0d2c1aa81a51d020bdc319868f09f61b7c25c8699009a07d41e9813b0b1e0162033c6290c2a019413582151ab603c436e85491c4e1a0c37a8163069601ec510843d1416131c09d85710ada18cc34784fb03d6135422986bd1d0218c402681f509721b7c0338c8318e612aa03dc2e10ece09fc06e804f02e601ea040cae5040218a430a8065067a0442033c51f05c20b2c19e841904c6019c28b407b83f60a32015c0010e22398c576800315d60f7c1708e790026384c24d8af30b7a36247518a5d15de3bcc33a8a3b15261b644bb830101ca10f410d81b913d602b403c8ae51aba080406d859b0c2a09ac133822b03b2320c081802b02e6072404a86dd0a921c2c1a58e270d061bd42b6863306ae07b426a84530d7a3a0431882af02fa07040ef81830b023c2428f82cb138e12bc13f815d0e6501e657786d9147603544bb80010e2216f4001804900fa0d3456f80b1015101261f883330239005604c810280272b840248aed0026000c5778af3040217f42de860300d20acc29b844d089e17c40e3831b0c22225c13e401380922bb45758aef149601e45778a4b15ca2bcc2de800303c225dc0e7801306a6113422784eb0d2a01dc56f825303f1004e5778a4b12ee073c57281e10de616f41a8835303ee1a542ab801315be07bc00a83f1069a0bba03cc1f715e2147c0018af305d616f4220805115de1cb404281d50e520824105864905ea1a6c1188a290a4101de1f882c680e70d3432483f080971aec025404995c22bbc4248a930db2292c5148302806b028419240238af208f200fcae911062bb44a88aef08b20f9200ecd0b07f2094c38a8410803732142df8d0b0e2a04242e683b68007000c5704019859606fa005c56d0c661a3c27d81710382077c08a868100161602007c56d08a618b40074013827a2b92005c63108220662001c10f15d2220c5618abd0e222bcc001857f0016053456f825307ca002c55e8af30002000c57487110afe043c561814d15be007457885991e16320c1008e111b12342c0e9869d077a2bbc073801f15762ae436c83f91d4601441c082a9084a130c77986b904d2389c732801315d22bcc00e8af10b320aa436c86b91cca0e047138aeb1de63c2c7088d891a1631cc0e9869d0072039c1fc8059140a33dc0d8868702a21a4c40686dd0a2a114c2ae83ed0a920642009cd5d019e1b742a4868315e6080429f8d891a160acc2bb85731a8a33dc0f68349044e135437a819280170004001876d157a2bcc3888abb15722ba44418aef14961b6457286e700b2172422e8a0b15e20064575800315de2b9455e8ac300162ba45798abb15721b640878ea30026389c77986b91cca36240008ae90072010432d86dd1c221a0c3b68ae508ba074c34e85491e1601645028d5b01ce007c6a2855109aa114c2ae819107da20342f0401995da03f4549895108c2116408085070e2612040d18147011e07cc297859708a9004e3b6845d00b2282c394400b8002))) (q (q (ReplayFast.packedGroup 6 0x1b647518ef300560d2c70984530d7a135c00886331e3e3c843478153021613ec1148171034e077c08a85810c62140436f83551a8a017a004cd8919ee068400580011a162b841fc81690af6134c2f78023000e2bb411a8d5d076e078c15f8aef0e2231cc5728af3002e2bc42cc8f0b15720f6c1008e6300062b7c64285b10162099c1cb8aeb1c4e0f7c25286c10d7a043c55d814d0a7e002412881d10ede05dc779801080572bb445c8a931472254407e83450902143c19488f50a061b44283402395da2bbc0058e63000e36240018ea30002342c73c802315c233dc1fc8017034205a478584d30bde15ec36e82bf021e3bcc0158e130872058c1a58aeb1c4e0f7c22986bd1d02048417b8099012618cc081868f0c6213ec2c08171022a06a2015c6d915da03f412985c280472bcc0058ae50b362bbc100800700062b7c133808900a6088c570801715e207f401e401d9aba342c67b81ed0df6198a005c00b15c1005675184df094a058c2b6802280172bb40058adf0ba22bbc54986d9147600540358539015d0056003800115de005c7858aed00162b7c2e88a3b0db217245498d0b190607242df882500062bac1ef8ab90e220fe47318d891d4639e477980af0b5a03842dd853904a6027c7138e130b0e005424d810309be1c2c1a584f702e2069c0ef81790d1e18cc2b686f50d061b740a486fb19ed005656f85e30ca60c1c20d8967081d0046751851109ae008a005caf300162bbc008810f0029006e05886db038a193448a864f0dee1c6200ac26704022bb454988b9157602c455c8711029a0eb40e8842b0ee61dbc06e88470c0a2a740bd4011821e2bbc51d86d90b922bb4549800b117202c43888011104a17444b2865f015e1bc42d685bb0a720ffc01d809f023e03a408980ea8023356c0008d89190a045c2df81c9094203c436e800700022bbc00585b100062bac1ef83f907ba36246858c730036135415f801106aa1c546a2841080233bcc00b8f0b14762bb454988b907b602c43888e6300063a8c0ba86f50a220d2c71386c10d7a135c319868f09f605c40e081df02f2045478f8f2101ce160408585d30c62140436f82250a1e08dc1ec83c2801f0464017400b80020fe41ee8d891a16002c26a8cf703420cac6a281d7014d002e08780010016099c0588af315d6001c577801715e233dc0d0832b09a619e4236808908320ebc7858a3b0db22bb454982011c4e39e400183df0e22398c6c48ea3029a0eb41fd81d11a8a10ac2f080c109be11942f180dd02061c2c36e867b094a384c007400b821e356c7138e7900062bac1ef800700021c441ee8e6315da36247518aef002e2a4c36c8a3b1e16002c7098951109203f477980af0a72182c2d98c85022e16fc0e484a101e2137c36e84a502c600441aa8d4518e60072008c34b1cc612945768a930d82018435e8e8d06be0482005c00700022bbc5758e2700060f7c7318d890936114c26f86bd1de6005c7858d5b1cf22bb455c83dd1cc63a8c6a284d918e603c436e84a502c60d2c0908abb01261fac326842b0022002c40685a90136194c1fa83168017342c38a82d506aa398c57681a50016005409040119cf2398c75184a508a6058c0088023869606ba009c53700b62bba008ce791cc62bb42b682bd018a0aea003caf3000616f40098007089a113c2208aef06362bc400883fd00462b941008ae10bfa13a427584db0a8628ec3088435061606e439283210565008e0088af3000e004c0018aeb15c2136c275844115e2000452e86f307fa1134227831b15de16f43888a3b00920c641a68205031208f430a808b07b209ac10c85d9092a16840dc85f90e490046579800708822bc4226844f06362bbc29b80130b7a000c0008aed15260044572820115c21b6457582e10e22297427584db027228ec392823f05021844060821f086a06e4135864d07920c2c07b80e308da231c249868b0c2605ac031401195c22bb4579800708822bc42268aeb14ba13ac03c400795c2004457985bd000e2b941008602800f0044015800700a22bac5788af30b7a000c5778a3b0a3e0b8400087110bfa1ca4165808503aa008c19182f514422b7c21e882512ca197c369402f80660d04021402395e60bac2de83e3010a1cb408e8073009e011456f400795e600442de80070402180a003c3dd00020fe4008802b0006004c709849b15e616f46c48ea31ab61a8c56f8c850392001c6a280f10dba152428a8aeb07be2bbc779830100462bbc180897714763bcc00180130056004457583df000229741ee86a3190a2bcc2de8d5b15be001c7098d891a16072407886dd0a2a126c2a48d450b6217f41fc8ea307b60d8c639805f19ee0d540af8187026a04c40b680c9069618cc1ab8e270a0a18c4157817d0382077c0c185811e120bac4e280790c920d4c1ac40239cca10e471384530d7a0654064834b0c660d5c01182eb00e61cb2011c3dd15e616f46c480011a163c24347817d19ee070437d81df0822060c1aa809c80232b840018aeb00562bcc2de801115ca08040178af10b3200dc2458af10a3e080417085bd0e5205841b2836707460e9403a833d00ca0c6c2f88197004500be57786d915da2a4c51d8977087a27ac57580130e4a06e442383010002297433a8ef30e222bcc0088ae5040235741fc800307be0b8401588b907b6) (ReplayFast.packedGroup 5 0x25944128af3000e2bbc00b8af10b2e00241a9805114761b64388800307fa2bac1658023002200846c48af300120004685800715de005c5788d4509b2004464185bf01e61b74193800300162bac1ef882505d6389c26f80050db228ec02880231cca0b2c4b2865f1de63c2c38883dd1d46080c1008209041606041a68d5b04ba1294016856503ce0d5436081911e3e178c35d87eb068200fc01481c3045e122410781d50ae900861548427081601c423584ed01da10f42b9852f037200841a9806d03120e841c9402181f600842c681d109e2049c3a780d08043109411e801b805a0b8c010850d065a0b4402b84170bb900460038aef002e2bc4579800915d60b2c2cb805114761c44001801b0002342c0038aef002e2bc40048af31a8a13646c4800300162bac67b81a106560c9c07986dd00a20ddc71386d91476008c7328f0b07f20f747518181094a08d4008400b821e00046858c85039216fc56f8af3000e2bbc00b8af10b2e00240288f0b14761c441fc83dd1b12000c75180f307f6351436e8aeb059633dc37d81bb057e002c7328e27094a004400dc00d05520b8c01283228023389c20c8af305d60f7c6a28ef307fa0804104820b069a356c12e8077005a011c208827b045e01bc1aa83410d821b6c0c8400b95be000464285bf07f63624579800906a6342c0e480f30dba001c577801715e235141fc800315d633dc37d81bb057e0f7c2d88ef30b2e0adc00280511e160f7475188b900160f3c639808900fe0f5c6ad801b02ea061c332816d069613dc0b881a703be05e4347863309ae04c47138122800b043c00080111a1633dc0d0832b09a600240038aef002e2bc477982b71cf201447858a3b0db20fe40018d891d4603cc6a286dd064e2bac1ef80231cca001400b8af115e60d4c57582cb19ee068419584d31a8a0c9c07986dd056e39e478583dd1d4617ec6ad855109aa0afc385805f06aa389c030400599061bec0dd82bf0e16389c0308015000a31cc1eb402385962bcc17588250b2e0d4c2e48a93015e17442d6815702d618840da834d06fa00342094011821e36240008d0b19ee068419581cb07f2134c64286fb02921b740c78adf15e6001c577801715e2165c00482b706a639e40288f0b07ba000c75181b31a8a135415f8aeb07be19e41d98d5b08220d540ba815b00163994713806080172bcc1be837f084e06d40168027045e0f2a004cd890002002c00480411a162b8467b83f9046a0b3a004caed00460f6c7318d8919ee068400580011a162b841fc81690af6134c2f78007046a35741db81e3057e389c252851100062bac1ef800915de2a4c51d80171e16)) (q (ReplayFast.packedGroup 4 0xbcc57785c90db22af41548427020e00342f2816f03ca2b7a003cabd15e50016575800115d20b7c55e8af280072b845758af115ca000c55e800115e60d841008aef0442102c36c871315da0d3c03482f301bd000e5748aeb00020b7c55e8af280032af45618af300063a8c0008d0b1b12001c004800515ca3574100800b15de00445788f0b0b32043c55c8abb174e0ed42a182a91de62b8467b83f90db228ec00981a102d2134c2f7857b15d6389c36e83df09be003c56f8c8312ca007410380150b1a07441ec80c11a8a1d343a781e90d8219940ca834b00321b645798897038e0aca00cc6df02620324319868f09f605c40d381df02f2103c20685e2802b00140018af300122b940088051021e2bc41da800715c208045d380130a5e08fc2128aeb15e61664100835300d20b2c07d82b300e215cc00d400f80062bcc004800515ca00440878af115c208045778aeb0a8605340e88775001e0362008caef000e005c570400b821e001c004800b15e22bbc57086d9000236240028ae515d61564641801d039216fc2f786dd022e15ec5798353003201d400183df1de6014478582010b3601c403482b71cf20ff415482b30bf2037c29f84ed0ae600b417183691c4e06e42ee801506221ae4732400b800e2bbc00b8ae0800b2b8408780050016) (q (ReplayFast.packedGroup 1 0x1416f8ae9000e2bb421b400785e2005c5774005957a2bca001caeb15c200045788003000a001c16f800915c2007a004c59700020d8405e834f0aaa) (ReplayFast.packedGroup 0 0x5718add00022b0c5734001821e2bac0008ae10006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080008004000000080001000000000000010008000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080008004000000080001000000000000010008000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080008004000000080001000000000000010008000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 87, 100, 156, 175, 206, 219, 235, 251] 0x800080008004000000080001000000000000010008000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j9.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
