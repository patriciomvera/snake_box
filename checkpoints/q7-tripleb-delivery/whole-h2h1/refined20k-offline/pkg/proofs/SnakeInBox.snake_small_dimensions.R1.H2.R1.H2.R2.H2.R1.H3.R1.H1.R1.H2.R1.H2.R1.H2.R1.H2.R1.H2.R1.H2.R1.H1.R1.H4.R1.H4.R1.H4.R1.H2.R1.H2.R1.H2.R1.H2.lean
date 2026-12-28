import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xde1a433863) (leaf 0x121812))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x130830))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17e2c45782f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21bc35867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2b452825) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d639c71863)) (.fork (leaf 0x16224447889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ba36c6a8d3)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340880d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c457891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61dc39853) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5b036)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13225c4a889) (leaf 0x125643274))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xbd5732e4)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 38, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce1bc33827) (leaf 0x123896))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2744681d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba15426845)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635c69853)) (.fork (leaf 0x108a0f) (leaf 0x12a824))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb4561234)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023846e8a1)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62d4598a3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1d439835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1322240c809)) (.fork (leaf 0x1da2f4568a5) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc4d82302)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x122894))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2844e81d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be3746d8cb)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xda14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16625449883) (leaf 0x13783e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ee3cc738e3)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19231c62889)) (.fork (leaf 0x1d61b43584b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4e891) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be36c6789f)) (.fork (leaf 0x13a2444688b) (leaf 0x134838))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1161b1) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b235c63897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22844c889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc157b2f4)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124898))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14227c4d897) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xee1cc33863)) (.fork (leaf 0x1622bc56891) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61d439853) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c460881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb8569236)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x114621440))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba354668c5)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc33837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc8589310)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2844e88d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e63ac71863)) (.fork (leaf 0x16228448889) (leaf 0x11862926c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1d239c728e3)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d61b435863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19623445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x79072)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644a889) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4768e9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x20220438861) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xde1ac2784b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c436851) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2744a815) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb6565234)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ce394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10c147) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62744d81b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xc6d8623e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce19c31847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17a2744a81d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021f43d85d) (leaf 0x105603262))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1722d41c835)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635469893)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x110a1f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da394628a5)) (.fork (leaf 0x16a2644a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb255d2b8)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d232462889)) (.fork (leaf 0xf61bc3582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822844f891) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15a2744888d) (leaf 0x110619430))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21d439835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12620c09803)) (.fork (leaf 0x1d62ec5582b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x17627c4e89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x10215d) (leaf 0xc357f23c)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21c434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3546685d)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba35462895)) (.fork (leaf 0xf61dc39853) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba56d236)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d636c6584b)) (.fork (leaf 0xfa1b42682d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x10d18f) (leaf 0x115623444))) (.fork (.fork (leaf 0x101153) (leaf 0x1ba36c668cb)) (leaf 0x1ee2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43b869) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc5388f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xca58d240)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219c31827) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1ec3983b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16224446889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1be36c6b8d3)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61bc3686b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c457831) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec39863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x72064)) (.fork (leaf 0x1d62b45588b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11d80a)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4778e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xa213c2684b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c437851) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22a453889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb5563234)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61ac2582b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227448821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d639c728e3)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762dc598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1d42a835) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x19222424809)) (.fork (leaf 0x1da2b44682d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11f88e)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd159b244))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c6589b)) (.fork (leaf 0x10817b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635469853)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d2394628a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb155b2b4)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc35863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1c22844f89d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11e88c)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4781f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746d89d)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc56831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235462895)) (.fork (leaf 0x1e61d439863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x5)) (.fork (leaf 0x1762bc568ab) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb956b236)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639471863)) (.fork (leaf 0x15e27c4780f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1dc33837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb212422809) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2c4578ab) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b627c4d81b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x120890)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd219c23827) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1422744681d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xfe1ec3583b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac3382f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1101c7)) (.fork (leaf 0xf61b43582b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1962ac45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d82a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b22644a889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc568a9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1d439863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023e460881)) (.fork (leaf 0x1d22c454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2644b893) (leaf 0x139842))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11b806)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b43584d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15629451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce39471863)) (.fork (leaf 0x15e27c4788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62dc59893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc758730c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19631461883)) (.fork (leaf 0xee1bc33827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021fc3d877) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1171a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb355f2bc)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846f8dd)) (.fork (leaf 0x15a2744680d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762d459893) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfa1d439835) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x18620c21803)) (.fork (leaf 0x17a2c45682d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1762744d893) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc3d802fe)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c59873)) (.fork (leaf 0x1be27c4781f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c457891) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3746a855)) (.fork (leaf 0xee1cc31853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x4f01e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbc5712e0)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da3746684d)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d639c718c3)) (.fork (leaf 0x12223c46889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1be36c678cb)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e434839) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd216424809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc5382f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2744d895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xcb58f240)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219c31847) (leaf 0x121892))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e639c718a3)) (.fork (leaf 0x14224446889) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc48831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61cc31853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x6a054)) (.fork (leaf 0x1762b45582b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644b889) (leaf 0x125643484))) (.fork (.fork (leaf 0x109159) (leaf 0xbdd742e6)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c632c61883)) (.fork (leaf 0xee19c23827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc3b86f) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb4d62234)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x10e18d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62d459893) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21d42a835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x15222414809)) (.fork (leaf 0x15a2944682d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b62744d88b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11f80e)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x118a2f)) (.fork (leaf 0xee19c31847) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2844e81d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6589b)) (.fork (leaf 0x102a03) (leaf 0x103e00260))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635469893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x16625c49883) (leaf 0x1378be))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb0d5a2b2)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b232463889)) (.fork (leaf 0x1d61b43582b) (leaf 0x12681c))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f89d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15a2444688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239464869)) (.fork (leaf 0x1b22e44c889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11e80c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e2844f897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x20238460881)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb8d6a236)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d633c6588b)) (.fork (leaf 0xda1ac2682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1ea2f45a835) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x120810)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc5789f)) (.fork (leaf 0xee1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3983b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x15a29416825)) (.fork (leaf 0x1de2bc5588f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac3384f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a228448889) (leaf 0x118629450))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da3ac728e3)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xf61b43584b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b454831) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc5588b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbfd782ee)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x20220430841) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c69893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc60881)) (.fork (leaf 0x1722c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb6d66234)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x10f1f5)) (.fork (leaf 0x14e29451883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xc758723e)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce19c31827) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ba2744a81d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105e04262))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2bc4782f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xb2d5e2ba)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e899) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x116a2b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762d4598a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1d439855) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14620c11803)) (.fork (leaf 0x1da2b45588d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xc357f2fc)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15224444809) (leaf 0x133836))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc54831) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x87)) (.fork (leaf 0x1762b4558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xbbd702de)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1da1b42682d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11518f) (leaf 0x13683c))) (.fork (.fork (leaf 0x10c153) (leaf 0x1da3ac668cb)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23646b899)) (.fork (leaf 0x1021e43b839) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xcad8e240)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5783f)) (.fork (leaf 0xde1a433827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2844e895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235464859)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd613425843) (leaf 0x14227c1081f)) (.fork (leaf 0x1de2c45782f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1a224446889) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13623445883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c4568a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61ec39853) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x73066)) (.fork (leaf 0x1762bc558a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44486))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23746d89d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c69853)) (.fork (leaf 0x1021c437831) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb5d64234)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1822844e821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e2444788b) (leaf 0x13583a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1762dc59893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x101147) (leaf 0xba1340e80d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1762744d81b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc658523e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045f8a1)) (.fork (leaf 0xce18c23827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021f43d86d) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e29c4782f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e6354698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x13a2644a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb1d5c2b6)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0xf61bc3584b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13a2344580d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16e2d459893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21d439855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x102145) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13e2744d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca35462845)) (.fork (leaf 0xe21a433849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3546689d)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023e440879)) (.fork (leaf 0x1822c4578a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61d439853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x85)) (.fork (leaf 0x15e2b45588b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb9d6c236)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b42682d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b859)) (.fork (leaf 0x1ee1dc33837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xea1541a815)) (.fork (leaf 0x17e2c4578a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc9d8c240)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde19c31827) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1101d9)) (.fork (leaf 0xf61cc3583b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xba14426845) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10a13d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12e25449883) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1de3ac738e3)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1181c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227c4e899) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc5582b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1e23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca31461845)) (.fork (leaf 0x398370680ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde14427847) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023c470881)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb7d68236)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d636c678cb)) (.fork (leaf 0xfa1b43584d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16629451883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc7d8830e)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1dc37867) (leaf 0x123816))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17a2744681d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc4782f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c69893)) (.fork (leaf 0x10116f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15229c52889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x138840))) (.fork (.fork (leaf 0xea15422815) (leaf 0x11a804)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2744680d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xea1cc2a835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12222408809)) (.fork (leaf 0x1da2c45682d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62744d893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xc4581300)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21e434867) (leaf 0x12589a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e634c59873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15226444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c457831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0x12c828))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x5602c)) (.fork (leaf 0x1762b45588b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbcd722e2)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19e32c6384f)) (.fork (leaf 0x10716d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d639c718a3)) (.fork (leaf 0x14224447889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1de3ac678cb)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e42c839) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1de2fc588af) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ba45af86e6863329bc53c8ad4862b05ec0d342bf857e2b0a189c8ab0eda177c2ca430f913a251c490430790061f1217ec8a903450bee1a48b2306890be63b48ac885ef06f428042f58d022b12050c0a10b7e2b02179c4cf15910bc60de83bd0a010bbe182830103050aee18482ba85db237c0ba88e485d706b43b086750ce10b96560815904510b8e0d686750d7a19c216ec84311bd0b564738b7711c90ae635982b88597002450e8a7715510b1e27884ca858b24fc4a48ad4858713cc5458ac0857b23b415e42c19256249456a42bf82f2230c15ec8f1034d0aee183818285731a444c18670856f1ca45ad87228567047408f81a48563221c44581a2855f2b041148b0f044905e656188bf02f2230a156c37306e2060a0f9c88503e50aae1ef82a7910a247214ac34f06aa0692148cf631ee5075e0eb8db8851f075c6db428d83ae36d2145c1d71b65070e0e18cca8513070c66442878386331a141c1c319890a060e18cc2838f071c65e427d838e32ea13cc1c7197109760e38cb684ab071c65a41cb8396327a128c1cb1939091e0e58c9a8483072c64c423f8396325a11ec00b191d086e0ec8c38842f076461b421583b230d2109c1d91865081e0808c1683a7074c603420583a630120eac1d517f1078e0ea8bf683932fa40f181c917b5080e0f18bd684032ae417241fb956a0b520fcc837158907de48c8b7d123907d644e81f3928e245a0f8c72916861c9a0f7c68b0e4d07b60d585a1112616520f5c1131579077e6e788491ba1075e6d680011b5d008e18f8023064d07463778b3d0dd9073e6078c11012f16a404b8ac28397324c0d68c94838f32c46598698838b32845858ca2838732fc0d88cc0820731fc63e8b0518a503a663380e918d1002e0058c7918ce31a40e0800b039a076463c8103185230e4625800b03b2040463c810318f6317c6308c53188e30dc0f58c26838330f45818c3e820731a46338c1f15f63082005c1ed0206076461d81cd185a075c60e81d3181a07140e181c70396073c0e0800b1ee23dbc5ce400b80162eaa0e0c1c11771073e0e78bc28397072c5e841c7838e2f820e1c1c317e107160e88bfe820707640e6810103a607546278c51187a30fc61c8c291856307c6108c19180e2fe40ef81c9038a2f645ed8bd51792040c5e341df97d22f8c5f280f703bd07b60ec81cd0202318c6328c5303d2312c61c8c2b03d7305c6078af5182107a66298c3d15fe30fa0f1c1e3178a06a45e341e3838a2f220efc6391579076661781af1861073608081d7183504060ec81df039a07240e28beb17da2f945ec8bdb17aa2f240808bc683bf07545fd41d983a630220ebc1d703aa07445fe41d783a6302a0eacbf300062fd20e9cc010356300a0e8c1c3039a2fba0e1c1c703862f7a0e3c1cb038e2f3a0e5c1cf03962f020e7c1cf03a23dbc7b68b9a83a3002c5d441cf83822eda0e6c1c303922f720e1c1c703862f320e3c1cb038e2efa0e5c1cb039a3db47b58b98839b002c5d341cb83822ed20e4c1c3038a2f2a0e1c1c703862ef20e3c1c703923dac7b48b968393002c5d241c783822eca0e2c1c3177607140e38f671eca2e4a0e3c00b174107160e08bae8387070c0e28f691ece2e520e2c00b1745070e5d881c195722eb2005cab5173d00260048b3b001506fe0048b39001506f60048b37001506ee0048b35001506e60048b2f0015001e0048b1f001500160028ae5000d06c60028ae3000d06be0028ae1000d000e0028adf000d00060008add000506b60008adb000506ae0008ad9000506a60008ad70005069e55d8ab715a1069655c8ab5159d068e55b8abb1599060e55a8ab9159505fe551800a82fb2a44005417b90b6001a0bcc857000d05de42a800682eb214c00341738d5e001a0b8c6ad000d05be355800682db1a9c003416b8d4a001a0b4c6a3000d059e350800682c319bc00141558cd6000a0a8c5d3000d05362e88006828f173400341438b92001a0a0c5c7000d04fe2e28006827b170c003413b8b26000a09cc591000504de2c58006826b1624003412d8b0e001a095c585000d04962c1800682371604003410b8afe001a082c57d000d040e2a380028203151400140ff800e150c00240fd800e150400240fb800e14fc00240f5800e14f400240f1800e14ec00240ef800e14e400240ed800614dc00040eb800614d400040e5800614cc00040df800614c400040dd800614bc00040d1800614b400040cf801214ac00540b78a3a002205ac517001102ce252800881630f9c00440af87c60022056c2fd000902ae17d800481530be400240a785ee0012052c2f50009028e179800481370bc4002409585de0012047c2ed00090216175800480fb0afc000407b857a000203cc2bb000101de15b800080eb0abc004407382fa0012038c17b000901be0bb800480db05cc002406b82e20012034c16d0009019e09d800080cb02dc0024063816a0012030c0b30009016e0588004809f02bc002404b815a0012020c0ab000900be0548004805b029c002402b80fa0002014c07b0001009e03c8000804b01bc002402380da0012010c0690009007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x6b415c41ed8bee1d740f645498c522d1431741138226045a175c98305d502e60d780b889a7134c56444cb89962b222a3c78d158115163c58ac08a871e1c56043a7874e2b0a2a0c001104906ee0dd8a2c8a7f267c562451b800a21720dfc1bf0a3514f64628ac28a77230456142cb929e0b2a164c001059114e64618ac28a6f000c2c643ed835a05121d2c3a515850ea61d48ac287570eac56141b983720fb229ac1b10d6114ce0d5807e8a6306a401842ff800a0bfa0c0c1b1030114be0d686708447088c5604225844a2b0215ac0070569089e1138ac08a5b2684562452b93462b12294c9a51589149e0df8a9c8a4b291c564400980122aa2291ca41159114864cd8ac48a3f2924564451d948a2b2228cca43159104460888abc821f043c55e44cd899a2b2228bc647157914560d585948a23192c55e44f78c822af2123c649157908563228abc83ab002429340c1848e0304643810318fa31fc644865718d231b462b81d5187a179c61f41c1987a17d461f40c189ee08546348c670382085463384f70182075462c8c41042612240e7820503c612ac1018bd315d22f520e0cc5318ae07040ea40c1987a030461f450d853609aa283cd7d0fbe35ea280ce7107e239ca1fdc7db07f507de49685e503ed13fe3ea85a70c5513f648b8b79123913ee68087351a05045608a8abc83df1cb40f742b7856e059c39881a6895712ac5f34215842a31c224fc49f1e6d13e624f8f3489ef085463941cf839e304a244c489184513d67888a171e2513ce71083571c4513b66a887971aa513ae73888f31ce5139e403894d0c7e0442272c09f09c7252c55e44e1863e028c19044d790f22462268c0050349133e6c988071b2113166af8d611aa2354c6a28b1b1a79130e3c28ac08983200c3e044bb8be61f0225bc32715ce0c8a259c2c1123912be47788eb15a90ee6444888d058f0b1c564423d8922062423542178d7a1b140d142078b7619020f4c4cb1591076634a8720839b0bd420141cb877223cc56141c78daa1b5c0d141c58352153a0e1c6d10d92068a080c893111e068a074c91b1702245a005c1c5095e070c0e381d3195e072c10b8207001604040e681d9191e31f46488c3d03d203a461f8c7f0bf63042074cc17185603a461f8c3d18fe31f460f8c2101c618c455e40e99872309c61b8c4d18be03a463a4207840e311c11e810318b5085e11e8103042e317c63b800b192112be24d8cd8838b33b467584af19b60712257c1d3195609f414482518936335a0e9c251095e085463b81d3042e3182257cc8d042a31c46338c69191631fc5838c7c842b074c62e8c5b03d207560e48c4283a707241038c488393085425784b303a6075425581c88967073c60a44af89123092255c4ab157a2f942ba8be289572f8c02f8be48953367c0038da0894f37740028dde894b37ac43c8dec89473a844a68e9e89432b147838a0b1e11127e5628f3308963cc224ecf53037e3d5210dcf5b00123d7210bc207189a086c24481cd1851081e10b849d039e081a24ec489184d126e66686d9199d1266118820d091b02444968ac28443088456042fd85fa068c43589168913307c0508c20890f31f463f86650cbe069a242c5590de11206345872488ff175c2aa854e88733b9c21c8ee886df2b144d08b731345059e39081670e450da61b78369034908a61148ac088fb00b4020820a88f727b45b389f288ef112c562447189a22b22232cabd0be61166401864088af0a540d2805105f511465648a7b12f62902226c97112e6068a225ca5509c22b22215cabd0c8a10ac222c651034d110e528896714911106236846f15a510f657b820e887708bc0a78210886f0acc0d2803d01c110d60b182208867030c062818288630ffc1fe8182885f0d1c1a58aed12b22af2216cac311862dcc462442b957a191409e864088530a54190442184d62c743e6441f917e2b0a20cc99d15890c56474831511bd105e117822680d70884112806b082708c40d2441193fe2b12207c6610cc62b52204c9c7138627044e281a70cb6197456a44059dce2724774440384162bc410744018b3e189a17ec8ab05f90fee35d876f0f850e663ed839887eb143c2f287db0d6a201c3e243eb8fb60faa1f9c7db0f850fc647f88f9034d0fae35a85d910061f121f4c9cb139a2b521f3c97f12fa068a1f2cd071a350f8e6a882351aa50f864748b4911c5045e08b8abc87b31ad43e543d7918e2b0a0b0c13902c2068a189c59706250f4635d83c78cee19c21e1cf1b03763c7218ac1410629046655e82a302310f0608c8abc877b252c16a4113957a2be408940a1814216f455e43b59c8a396a1d7ceab03723ab21d6ca1b13e90e5679e8394873f2cb4269439d8f1e2b021cdc49106890e6628785d90d6a0c1a0dec1bd1e8d0e560de8f448727270c4e08ad485d71acc34882ea872329dc5368ad4870f0e1c323438f8df21c243754387968219220b6c6eb02da1ba21c1c67b034d0dee248834686eb137c26843638b2e068a1b0c75b0ce10cfe543833e86bf179448e435d8e5e1c9a1adc72f0e662b520decf41037a3d0a19dc33b15790d663b8876f03450cfe34a8784867b2af4301860f0c8d0cee3208b4d0c850ce60a881a6866f1db43b581a2866b1f6c2ec862686631b044f8432b8bbe189a194c6b913e9080610088488637)) (q (ReplayFast.packedGroup 6 0x1c32005c2910aee1c4c67781e50e16002a389c203001507960f28cda8e233adc4c08eb88523328417a8ca2839f073c2ae82908e1b3d4410d470b83a60302384c0bf031e1b6a383c1910deb122c23546e7831e00d2026c04d006614c2372c1a303861b862f8856d03891b2e36589ba8dbb17b42f881a28db7015c01a466992de292a01ac0350a61195628b810b09ed05de0bb86688ca7194c32a8ad487af2d141eb46d993fa2b12369c2df05910f3e1e7893d15851b3e01c8530825b04dc096862486772af42dd833a8d9705dc4d941f18e5a1a240f846c394f61aba0f1c72d034d072627d8d0a8207072408181e28d7f38ac35ece011c29079668081e51a051ac634081a68d5f0af41f082d5107a16c40d346ad8d1626ec0b887268d573b2476d411b83b21a5408d46a99a4e34ba353cd510f46354a0b4c54502d2130a352c09d01711a8e474814111bd1a8634a8a1503b2046e08d87268d3f15cc55e469d8a5e068a34dcabd053e043a34bce691cf5020604085328d0f36ec0fc8dbc85c30b8416446818dd204ac377467d942a0762338c1cb034919be50c80088cdb1e540d3466b9a5e3512334c17b11cd199e2ce85148cbb05cc0b585468cb72af432785b10a2d192e564864989be1332323c5b70a291916241846a8c77169c3f4862685a71f6c31d41f983f20b4c5614643924e24d41c9464188e6010c18f463f84462c34112463b8d6a1f3231cc7c116c21f1a31ac6cb0d8e068a0c6c18d030518c620486050ab2152230ec29904d5185e35f86bb0345185635d83c68c2317cc49685a30c9e1f6c315460f92d225ac0d1460d8fa61b043e64145828a060a302c9c5138e069a225c4df08961462301c6c113fe27d2300c7f70f9e1f121fccac909be11c21bac375159107861fc83f7030507760ee81e1034917fe14c8275030a09aa225c44b158917f65648a5112de14622fdc037033a14c22fac5eb0a290f4e1e989391585175e0498ac28bab25dc4bc81a28ba721dc48b45d1925e0f3c56145cf8d6a1f4c3e4428f9dd60a3a2e6cec71db10a1e75d8e97050d172e73a8e848b93393c73345c79c9e39822e2ce271c79170e6fe8e1084bb37f470b4205840a09722e0cd571ad515c66ab8d708a2734ac6a044cf9a56351a24dc49b1a3508fe11f8cf88957338467c44a9847e33ca253cce119e5129625084cf1ad9128624f84ab1ab1127e24e84a91a85127624e84a71a59127624d84a51a39126e140849b1a110a0611f828119e908fe12a823f19c500c6007800d0352015c177803086c31b1c4b581ad0d2219e41b04313835616ac18943d1835a25e43b783d085532a6448740cd8552033216bc51305ad07260e4857083c7072463681e30942321212ac1c904aa127463743c38786127a2b2c3c30ac915862b085648b7f3b9477b45bd9dc63bda2dacee51de916ce7718ef48b533b0476945a59d823b422cdce8f051916567368e808b2739bc73f45919cda39fa2c7ce451cb916367238e5c8b17387471945899c3e38ca2c3ce1f1c6916160ef8e088aaf155c70541d79aee075a2c1cd7903ad16066a78d628aff35346b1457d9a9e35922bdcd231a6d15e66928d388017002c68a45778016344a2b8cc6d04a907262b881c9188915c66208c5884373d2c10d42899e92086a13ecf4b1e9d09467a48f4e8183030467e4203818233ea005c0c1001633fa0e9c20319c903062b88251051209f406081d3195915c61018ce88ad7080c673421b9e9a086a0decf3f0379127e797849e8acb3cb424f44f99e5613e22b1cf2909f10f0e78283c28ac33c0c1e144899e021222251ceff09110a3e77e828e851b3a74146428b9d360a2a1d7ce99075e128c75243af875e3ac20efcdcb03bd155e6e681de8507372414142799b8a09e212ecdc104b9075e6c681d68483362412042139b0a084a102cd810409133e6aa84ab9a7e12a669484a79a321296682849b99e20a0611f8cde84ab320c0f1423f8942126c1408255194a320411f449b89363342250cc6b093b310462a41cf97aa073a148cbd3039d086e148821b093a3d6210dc21b1ec10a4614884a1093a3d5a250c21b1ebd0f0e1e18f1909423c3a1e1c3c31e4512262448f1709423c32244c3c31e410a3e1478f1509423c2a147c3c31e3d0a3614684a31d510a361d78eb485170a2c2518ea685170ebc7594287850e128c7514287875e3aba0efc2870516077c6ed428b894e37a2143c4a51bed0a0e141828703be3762143c4a71bcd0a0e2528df484f309e414181df1bad0a0e2538de484f312946f9425d84ba09e40ef8dd484f3129c6f1425d894a37c20ebc1d704ba133c6ce425d895236aa120c28f0482133c6cd4241895236a2109c28d0426133c6cc42138952369a102c28b040a133c6cb420589523692101c203050e030465482788407126c66a41e383c60a0c12e8241194d078e24d8cd2839f084c24481cf040a078c10184aa8aa725e433c87610a5d0f7e74a8e9307be3a4c1e78e9487bf24bc561415f92b20f7c55e406b80d62b0203fc1ab013e01fa0a2c1ad032e057c0a2454f8356166c2ca44818e5a12022a6c1ab010e01fa242c7310909152e0d580bb013e01fa23fc9ff0d021bba21ec22f029e10f421d4443835211fa1e3c1ad078d105e2218ac8881f2b040ac8416881327044e1840f081110062ee84008573) (ReplayFast.packedGroup 6 0x1d940d14177914220ac23e84b9096205f477c850f13d227944ed848d055212342e882f5035e007400a892d0fb60e943e287c303f2201c5b6852d158201ac24c80a1036605dc0e8868102e105f645084fd105621e424685d108fa0bd428384b1098e1c34629892d124e24d43118621039214142858271041a126443a8065049a091456083a50e3e07e456289ff02fa1ba40db81b50a890726258848d0a0e1c3406b8c53077e228427e8df910563a0c2638f270972072462986230972019402586c110510726496848d1c96184c30d8623003a005479c8d170fbe3b0c72f8d270af61cfc2bf850703ae16140e98c3f1c7207243ff88750c2d072663481030ec212ac0e48d211a3e34cc6978d49098a35146b98d5b048235bc14182131c0a09e47008e1b0b0e0ed42c883df0b4a2064435861716da203c1f947df9582104c35280b901420e1a154c065009608343ef882882e305c40d3417d958a27fc0d789e3042e14b420c85b902ee05f45348a6b0552243416a40d798a6018c06b820c90333b0c706870b09e638547218e2b1cae39047348e531cf639947458e7705163a1c3a783af1d9a1d442df46a5803a006c00a86a48e1b1cd41df870d125a392a352c4130d490efe73883bf1ce51cd663f8c7d02521ce455e470d9cbe228427e8df903a630fc39f8d271c72345c74182550ec212ac0e48d211a3e34cc6978d49098a35146b98d5b048235bc14182131c0a09e47008e1b103220ac386886f1c191c3674188a109fa12e42638f2709e637e439f8d271a2e074c61f82550956072468f8d2f1a8a356c6b7821304f2380470a8e5f1c721d846908d331a9213146b98241050638142bd857f03ae161470d8587076a16441ef85a91e7238ac7208e531cca39dc74383af0ea23b3c2dfcac51d863b2477085bf0ac206f438683950ac61cd425148419142252c48b447d8962207c23e85e504b62b0440f86c1107511f62f284b108fa007400a84b90826083c3f8825b0d8220a241fca5f0a4d20ee3ef87c78f8a2db43e146178f8e1f143b38616906f21bc40b48359cee397c7324831879a0e92417c44d105a15022e5ce211656388a143c5cb050d20ae450891690531f143e1880716da0892412cabd12a213da411c7c1169e1f22410c815034621d448b45e98bd230fc0818c6918ce1ce405f8c5304a9062e0c5818f0305207e104805b041d20765608d3b09da206e6a28d5a90331d3c1458e8b1cf639a472b870b1c851e062f48780861f07d45a8830e902f24845a889168d4b0acc3524413845e104a1e4c71f07910cfe19f8ac0902b226c44f81a2902721d444d8918901f227c2dc85148da70dc416783010da51fde0d0800d061200dc3fb44c59ac2131469d8d44870f0e1c55e441794f6105a400c15f113a13f23fdc0c90a611fde0c184330a611ade35b8555038910fe21f8ad28fe722443f1c92d12311f661348d668a8b0c8c5908320867305a42a2833911c51f5e05d80bd03051f2e2e8891c8f771d3c76643c988da110438883c907b606e23dbcb2107551ed62d181a68f5317e42fb81a28f4f043c57e81108f4b028447147a18d320fb23cec59f105a068a1f9c61707e51e6e3ff84c2873701741cd471982be252c38c8abc8f3326f45ad89b68f2f0144089453f958a29444b3853e8f2b000c0d240af815e0d2a3c7c3450692124c42489b28a7f14fc5aa85288f1b1da453e8a4a88530c0c214478b908615023c4c1f5128e21c417e477f8a1e1dfa3c3cac1044e2be4111478580ba2af23c1c14b04fe08223c0c93312311dfe2f287db0efd1dee48b85d30ef51dfe36087c3147a285456286030efb21dc3bdc87506b11de635a83068eeb1ff4110464792ce29ec52545cf8ffa173a2ebc1eb005e043a1e9c3d304e2038449b85d68bdb17b43234773959229ec44e851c8edb29f429147618522030468784fa888b193c2224759841201bc106475785a20c9a388c12102462b4a0abc14902ae0fb22cdc67f13fe1ba22b5c67715890fe6564856b07fe0fe22b5cac909be134a1fcc2ad07f10c7618e8b27064914ee26f83a689eb25442f98916894317440af8920860f17cc18343d795860f5c29d43df87be166a143c71107be0a1a147c4f5051d0ebe1ef83ae85230a442b542058d0e081213cc68704f1073e14881cf094235c2141c68705051616343858484070a4410141d38522074a11fc1cf052208fa060c2910181127e14881cf093d12a60e782910951129614881cf0949126e14881cf09350a0614881cf0501095614881cf04a9040e14881cf0205127614881cf093a351a2bdc00b0af515e600585788ac313d42b043c389ea0f0a2b2c4f50ac9122627a8488894713d425145a98e2216a22d2c7110b490a2e1ef828a851b0f7c748828c8ea31c4475e474f8e223afa2f0c5dd0bc2068a3a6c16307d906663ea8742832b06540cc81828e9705941134749833e06840c1474787c6357a3a2c9f713f62b52215cabd01ea15a42154741890a156439887408e87200c36687cc8de31bc43a0cb550dd51cfe6a8824f1aa51cf64f88a148e772b243b48a7f0a451ce663f865718f91cde4b386050a551cd677884048e5720cc0d34729839e0a4414084fb07c91c86190871f86a20d4c569471b928e248a38cc231045e115c389c29505b60d2a385c4f31c5d15de0de8563072a))) (q (q (ReplayFast.packedGroup 6 0xf8641e879902f60f82337c9530cdd23064718b8511c122de2f288b68a83068c40a8540917f124418183408453104c114425584aa22f661e85e7187d228e6988d45114522ee3868e1891731d6c3ae81a2848b0a54122871e84ab0954081873918d122de3ed87c48f3b066c30e43d795860f5c3ce842c916b00e42ae86f0916721d4301452f8daa14ba012c9b916ee26ea010c021004a0c8a1b4ce2106d2388a458c2131ab635ba455c3af1d911a1e34a89be84271a1c10942058d0e0812120c6870481160e343858283af1a1c0eb44db88ee147a0dfc4db037d229e137861c914b2b2444e8522912f17643ea87cc88f725cc23d46a99abe131427686a88a4314845c4889691470f8c6ad41718d0205c4377489989ba06fa290c8b7116a148244bc8b7116a1062449c9b3171226d22e7c7530b9d223e40586950f2122365288646910f1f3c3ee8ad48f6b1ed4561487d8e5e1ccc162487b800a069a439c1e30cfe0742436c20f04161fc404b862690d30d6432347b58f6a0afa433c08d0d4907662b681d88ee72b0c47687728d67181441e89bc8bab037407286b30cee1a3c2ea406380c608921f9c09d07e50dee14a837a845b08cc1168ad290c702741e0486194f625ec4508371158600042f287f310ee0d645258a511589216643b885890bf1a64113415d958208bc0ae878690bb0d2c576834690b7125c02e834090b317c43a84857942a111c4f841f390de07ca42acac9114e148a429cac513fd1a1e6be87f11af5030634380c110a233da060c0c11a1d21466808d03162e33ba2eac5d50d39124e249848b1375213e225896f158919562dd8654909b21944b28a1513fa27d2324cac9055a19222fac1930be917ae2f585ef0345212e4b78359149502e62cf851480c306942098091005b013c030802d0171211668584fa906b2b0c49785388fc704043f1482f8bb21f32414c4eb1ced206639685758cf61bba02fc57500be2af23efc0970c5d1f6634a8a1513651e3e04982088ee720cc1eb472b857a069c41e88e8842f037c10b41d990160762369cac514a21814369853f0cf61caa3b0ceed09110cee55e895506751d4644e894b122d085e10b84428e9f35441258d52866f21d443b83368e4327fc2c0ca15065115f62c0857d1aa2354c6a48d3d163634ea0a1c6290286189a38cc27104d5070655e8c670382040a2d4c4410e4110864a38718851b10843e14279851a16a2109c21304f1080e1018d0e8d0f030468845a98e9e16a2141c74f1d9d077e141868703be382a39bc2831c0d1c361418e048db70bec3c744b9889a12e2369c737158906662ec8198854f03ac15345fb89e21dca215c0f1085517d605e86da8b431d742d085f48bdb0c242fd403580aa00d21fbc3f70da510fe44f85ec88733b9c7748439087d1b9e06286e683f707e40fd44ab852212aa385c92d0bb6247233cc9bb11b226e230dc6990d2a08a414d8ac08baf21dc43a81a28b7f29ec28f4117957a045c58081108a3b29fc28e40b381662b4a2d2c75f0a311636318836e8ab72b2421884cc8aaf1794283c7fd0ed20b4a145ce8b0515131e02c85308973068c0e1868f0eaa11ea258c5e704a512362ad855d063d11f62aa859a88f719e429743df92f62b22153c0df110e210c417426394c6149a12fc83d0d42069a12dc2710419095e137820c84a724b415341b5818e03240c14187889a11ea0bbc3df0b4904563fe88770d9a184a01ac0bd030e00d206bc8a101ae21bc4a3891681af05dc45084b10c36245c0af82531142186c48c891702be383456281770a1e27fc77c8c3f0e6a11f439f85071a2e349c2bd8e3909723ce474184c71e4e12c406b88a10c36252c48b40d7957a31a402b805d020633bc148876109f633dc6908d0b1a66347c2c08d2f1a9613142c18115091a0bd462980d704e202fc2e886230c4206d4070411589520f942678d5b022a052c156870c822b35d466d8241093e0a0c2b88557042609e47038e190b0e1c2c721858d04ae1f64131825b009e00b408a425789f60efc12b89331bf1095e283873f1a4e345c081829119ee342c68f8d2f094e0f942678d5b1ade084c13c8e011c2a3b0c39a88a11c72127c2e082050b8638b47208e590b260f7c2d285bf09e61712129c94b04be095c12985d684bf013c016811104be045a1dfc3bf09d62b0a2dfcec30b7d186e0bb84b9096221dc43a861a8b7f39547358e7b1d1616fa386c92d158518fe496891c836b06d418d461b803a0054134826304b6013c016806b03921ffc1e0cabd022a2bb41e0402d805a0104106417782ee12e436087db0a15185e4b28a130c05182673b83af8ea23a1c1d7450b803a00543e287c3100e2db4035809d15810cd63ed87c682ef1b0423e801d002a12e42588abd02ee2c2419a87ff0fb61f1219acac1082612641068097011a00b415483350c1220a20bbc8a10d82336c55e8177157a22843ff87c10c2e252c48b41779a7a359c4a5891d02ee142c561461790ee21d40be45bf85161d3c76685bf0ea20ebc41a8e868c2705f43e0450b925a2472271c01d002a2b04209809d0c7d04a609486571579018603080650419013e027806304190fce00e801515820a6c03542a98c562cf431641e38e62078a0e4c6c10fb605f43e641b78b72203c45882d48367007400a841301720274271417d8ece) (ReplayFast.packedGroup 6 0x21dc43a87fd0391008e39885590dd500864428ac5142a036c01089ff0fb61b044968455088e117422d87411032008c23b8a5916e6297c26682bd123a21f437886ef091a15ac1c280d90a79008e01087db0d8227fc40c8741091e117c22d845508ba111c37a886510ea21dc4f28ac10046244c564802113fe1f6c360892d08aa111c22e845f08b628544f2887710ca21d437a87411032247406982d30fea2014023847714be134c49f82c311c20e4c06a89bc808f24b402383e9034d008e4968a1501621bd43ed88b9159224b43b984df09a613341618385119212341938023034e0c6c1a78413039a050a058c7c3051a09c4136827301c602c42ae831b080215ac2eb40db8c06259206cc59f0bad03562eb88db0171034e40c8741125a034c23b8a5916e6297c26682bd10fa1bc4377848d02c20e1429e40d3925a011c1f481a6808f168c0bc804701aa0e1441a814d0c49011e18f848d01a6050a010c5e50042224456287f310ee21d4528886880432214010892d158a1794489891d10ee21d40be87fd125e1f843e880e68043221422e844700422b0422d81f7122621942f2892d123a057c38580d918a638342798df91a7a0f8c6348103052203042bc857f08aa08f46778cf7108a24c449b8d350e8e160c2c2858b08be27a443b88750876230c6ba82410e1a3864717855f0b1e349c55e8ac50dea101476a833313ca3a0c7618a151cbe0f3c37a87931cbe167c02384eb1c1a13cc6fc8d3d15820f8c0818291018215e42bf823d19de33dc4228931126e34d43a385830b0a162c37a84051daa349c4618d7504821c3470c8e2f0abe163c2c881770b66095c28980db1592137c1fc838d055a052c31682190415036e21688ed11e6121c2b88c5304fe12dc32080db0d4a07b2023c59f0356039437a823d0f262b2426681e9008e2b2426f855a808f11dc16182bf07ae233c46580b913661a64316818305920cbc19184b7008e1eac08543cf89d61e4c2eb85910d2205dc33c85b3138a095c24385710a25036625b864101b20f3a21dc7d5117222f414641ed88760a52010c885158a00842f3892d12261ff4366887710ea24740be89050fc21f44073c91f127e25241c94021910a117448988650ac6314c22a844708b608f40fb8ac508be1bd44b2893d1d063b0c50a870b18d2039c532802081cf285449e845d08aa111c22d823d0e1631a448988650ac621d443b89db03ee2b1422f86f512ca3a0c76183e918a6179c49680210f26242c1b08925034e068c09e81ec81c72b0456484e90996134c5968772804338342798df91a7a349c2bd8ac107c615fc12a8291018224dc6998cef19ee211449887470b0616142c588c31aea09043868e191c5e157c2c784051daa2b2472f84eb0f2616440bb85b304ae144c2b88c7d090e008407380e3000a271441e806b058626f22b8ccef0f69095e1f184f31bf238347938ac90ae2084c35f89391cb239a473d828b0f763b7c778857709123bb476d8ec9075e39dc7328e531caa39242e284df11a6170c2668205070a0e342e083271ace0d3c2098256927b1c2c55e462b824a18aa35fce0d1bf213cc35f447b8d921a3c23d49098b7202e2470c9650d2200944c9852e8f6b12a43da48d9857a168c216488d8d320bd41f647e5911222323dac3e509f51c6e442871a8ec33bc476d87610aed0fa6562883307d11dce3c987238ee61ed2288c445085615a45a485108c5b052c1f6412b92ca1e4a085c10b0c5a041409587228217042c09a872282f32b2426684df02f21e4c3da46258a921574127c24f121218aa024c7ed0fca2b52019c033009114c60858624866700e429883330645158e06a86408167158c1ca40b1863e0c8c05880b28e1722144a5870a8dc71b8c31348bd8fe209bc3e147299a2e22f439445c591b217120e7c8bd1a2e073a2c7c8d90b1d0ed646c83b4847f22f411f449f917a345c24f44a9917a12a2252c8bd1a2e129224dc8bd1a2e126a140c8bd0501040e45e810287cb345c1f2449d9a2e22f424e457b9a2e15ea005cd170016348c69c41bd91c206f21cac8e1072924e646c8e40926f345c69049319a2e347a2afc8d91c85011e2af8047064d157e49b855f0c4d1c6e437871a925f27a43e649258b4e1f5448581250c4d242e3ea84ff12161522491c8471379247e22a844708ba117c22d8a150dea1a544b280248093012429843cf8666044a023c3cf008d1e4e34589c7004919b63c9866c922724b42f28918921f00e4018490d813a0442485c55d12130f3c18f4907950e1f6238dc92d0bca1c6a482c5e50f9915de47085650aed240e1f18d3a92033574693851291ff27fc36089ec91fb2b2444885fc91f3254447bc86f1235239e2b882128b4b2b2452985a491c71ffc3a9860c8b97172c70648e19e722a2479d48d99c6e228471c45799a2e34842bc44c59a961312127c62b167e18ba125c24f0496069246acac3110a24b429c4747958234f46a48746807f00fc1904215842a182c0e248ab9db639dc45548d3807e0d542a248d1807e10a2438c7bb1dbd21ae435887103452326464883d0f31232607e80f50c0a2b121f4cac5138a14a20c6c193031905d60ba883d0f3223a449f83e8918f057c48e48c580661512023c0470c4d230e69383e31a5e206a0bdc29b032209d405f850f04d505d60ba817b0f31)) (q (ReplayFast.packedGroup 6 0x22443c68ac10992016402a89250861016656288910f1a2b0402c82990c2101663e4807b16660ffc56281f90a7e270c4e088910f1a2b0407385f30606271c52884bf096a260420782c111221f24562878d097e07e429f89c31382039c2f98303138e294426489810922017c029805908620b2c0af891d1256091c44885f301861dec1c842478a9a0b8c0508a7b0e56091c27b86590c650b2e2f98ac111220b2c0d585f30186009c1c8806b0ede1e2446342cb8a9a0b8c05084e514f61cac12384f7123a19644958632858310cc1c886010db628e43af84b30582057c40482cb0f8a1fc424c86ae8db722442f983030f1a2b044e08a5113860e443008a390ebe12cc16089531012002416587c513561b6c3f8849905291abe1bd80850f2a1aba463c08501460d2a219c19b08651f26448870b157a0c4436087c88623143c0fb892d0bca066c248830308d60c44463839a9287143c05f894e8f9317943e4434d810a028c1a64863957a047443147c98fb60fec3e1877102991f0604280a310b912ce4e089c30be624744a189530726221c4ab43918be6180444887c30f82292c3ee88090722250c25946118d8217cc3ed83fb029a1dc43e440e78bca1f6c30880e70c09255e5038526929f066c14f87188f931f0c5a987c8929b17943e1487b9ab60902125c79f10f6092a34fc9bd16ba26e209fc255027d071e0e3881c886710cc38c44c39c5e157a09fc4ab0d49046e56086950236130c2a3813f0d3d20962dd88e48f6b383427987b4901b1ff436689448d972524542880d00111a7e4dd86cb0cba069a10dc69f104906f60de821a928b1f5448245c191ce17040e7451181e2144249ec0bf127920b639b8e188d3b18d434e439d96960e723c6ca510f191e2e2fc85f70f52183c416878a924711dc52884cc851329ec491425184a20a223d5c6950f55208e13781b51045250655e879312960094288865b0c0924f613a8185104524ee08184a6927316c432649379c5e2042498ce5f0b8d0c564e383149157299439148a38e1631a2434c4df01260832342c9730eca19cc342852e86772af42b9880b06751fde01981828f1b259c3c647ab950e211c449476b9a4e34bc26787aa8bbb39ac73d436b813a095a1b2c94b0be62472122c22d06d60d92121c24504861c7a2eac01d013a01aa06cc5dd01b1163e4558eec8b0b06d43858abc8b0703b43b585d4801f004400787f683bf160c0ef427d8b0616120ebc1d70b0906f60de827c84a306f4128455f8abe163a42bc55f1cb120462af8e568407080c49b40c1818224da120cd7504811e166868930879311bc1e4418b817e062a3aac89d10d11b962eb86e486670ccc5644521928e057c4a58785068911ee2908ac4842f034410b411590ea04521eac75508f502f605e83d48cdf2044337484590a6215a349c76512d61a4c30a456b908a15aa41ac8a30ad5063e0c788348cfb1ff433e492f95821d9c2dc87fd067d1e5e55e811f0f2d062e13a818a924b021c2a54323950e0c8a3cdcac10b761e6a0aac02502aa0dba486ce7b1cbe39a2164c2d9059101fe045807e81070264041483f927620fa453c185114d18de3f087d1072518ce31b88090c6612bc16a4129957a04a448648dd91b623720f4ca8103d1247e6ad88e6908b211445148dd91ba26f21b2c3650825243e72f8e6492171fd43a2451b857a181428d81a692130d643f24901834e00144644511957a03d42884213800a104a0e7c1cf042523ce4a5891c91c318144de48c9887a137c03048378bbe178c0d146ad928e20da191c6ad0645154e3488552917b0f9426742e381f60b8a36ec94b0dba2472153c875054d22ce53887448fb32a1c421897d0fb120ce2db83868a3720f4419851a913338b449c43858bb20e120c5c18b0a19212e2fb85d681a71b3406948458b82356a097cc7f025e31f225cc87710ea12e241ac0c9121d208e14f826a8b8313b469e42058b820812215c42b034d2076437867889771ffc25d47cd85063b7a2e0c4f90b810cbe6fc8e0d09e60cba315c62b0c4d1ed670a85aa85270a4c13547ab8ad60f8c6ad47a79252219448c4773836206923abcd7304811afe3fe817d10451a9668589308cf327bc5c589ea8ca7167c2164651869e1d5a320c14b0e9916ae71589388a9f16ac2a7436586ca08b2312c4a707c917b60af892085ff0d3c17f45eb93ee194a2e2c20b161208322d0c3e51a6113e61f28512872b13e41ca4579875e380473b8e150aef39942b7ce2b1272394a2b5cd311a7620746a289008ad33994304456394a2292a2adcd6f042514ce0d2829505fd020e04185328a7b0c9c5758324894b129410240b98172175a260cee713923ba2246c96f0c05015602a80bd0bd910ee2f581a30ade07121eac03700610a1614283d511310f5e05f82710a190f3e5318a5d15a90e362db85a0870b200c2608b690f890cce27484d909a50cbe2e185c486472a1c12f87d885c703bc15e85b107790ade41989a684af1e9c55e41ed8d220b8a010c5e5004107a6402800882f302740d2414d8bae1fca085c3590e85039e2ac86510a91036e35c89ff1031008606d802081c707bc0d38569056d036e53d8889142a2b144bd80b114a222cc43b884a81b31d9c48440d594e22b52069c7fd0f99011e36087c2804300840238885122502c64b28602808f) (q (ReplayFast.packedGroup 6 0x16e02d80648133056410c40818132020216bca53113a191a161c6910d390a1613f8413005a053c2014249942a27c20cac195098d019656180650f6e092212bcd2f0e8e352c354424d94421eaa124c06500b60ea2121cac3125a221446a88cb123908de2ed88f2846709541488cf70d4a34c424e856b025108ae3ae8514841727fc4f64201893e17020f3c5ad0a29073e4a58824836f2b040c18163044d063656487690ed905c6564889d08a105b65648a7b114904f6564850f0c9504a612a829119ee1a9425383e50ed6349c24f81cf1206239a093c4730e0d04863a483d682330634239846a80130c0c004408f90060b4a039cabd03d601cc15940838106060a039c08f073501b6039806d03b5020e3eb808281cf0d14047c08f0681027e3ed894c80f32124441834080132b14004807880fb2b144ff896503cd01ee1da8590801301ec2818509092200242f28885125a2474290802906ae0d441a989490e162af402e891905562b143ed811100fa2b0404f82a3052a107c1c8813d0362146c49687db158a156420080e68223281c41f409f95822af415184e3013a13a4088812715a501ee03d888503ed01ee03e80090fb62b142f2892d0e162af4155839b06aa0d5c1a7807b13fe26045608abd05460174209813d110a24b456281e70a3615642a4863b0c4e1994094809702220694050840f040212b408c847a80f701f4560870b157a0a8c00485e5125a0aac1cd834f06aa017445f884906ae22143ed8ac50d8227fc15a807b013e06c40f3816d052a155409480c30c1d046617a820a8187167c154409f9582104c15e851b035e069420782e505861e9203ec7fd110a036426b402788da0d4c25b400980b21c2c0db800900fa2af4560815f11020174151825707360274013407d8bca094a02cc5030509009e56082a3045500263858abd036e2b04151805d0922030c0db8ac10e162af41518ac5110a015402e84910bce17e42fb878b10c6183c07681ad0cee242400485091666140c01380a1013e08040c18119124217b44a38521117e07ac1a9835100fa048402c8ad280132b143858abd110a1e2c33b86bb0bee17e430781b715820a8c2f3886300aa017414280270142027c100843111e223b447788eb13fe0ad41b789c102e21f743e78887058a2a0400440c38262095c04e82330a12140c074852106a60a54122840f09d2030a119cac10546124414280e90a4208ae1a98355069e0a54209840f09d213bc061c71f0e22030a098c15f01d1046656288ad115e27fc20c40278bce2af456082a3110a017401382570232057c25083db07ba04844908929026214fc11982248403124410041b78e162af44a181b7158a08ac1218693046e1d9c2eb42438ffa18e211bcac5036e08ac442892d123108ae48a84e4836f08ac56288850d2603a448e81b70ece175a0dbcac5110a1a4c0db85d684572b1434985f70bae1392014c34f06aa00a210fc50f0f8908660c481dd03b505ce0b9839d0cb904f6478892d110a12440d785a3055204f4100c2d502be14844a388bf052a212446082c3081d07ee3e9867f0ddd079e562867b138e0dba014c029048506e627783dd03a90676560817d0f35056e34c8024828b2b14302852b07d20e0a098c71f08820c9a089c5d7016100b6209802d0349043e10c820e81471f6c05140cd8fb620ba065cac90ed21472013c027158a2b2444485e50fe617f43b787710bad028e2f087c280a7014c1a240799592222420b407795a608b413d820c80eb08dc38f4029849a09240d240278606009c03c838b09221c2c55e805d00ea0d340fd82d706f217943ed838b112a01e43858abd00ba1b041bb802b0052043c34d88070f8901d6013889502be24b42f2891c808f05641154027808e119c013405989b214fc1794027808e140c599850f0a121c2c55e805d00b2124444287db125a179412981f70556028c290834106a601dc36087c30f8a201c5b68ac1048a0e4410082e705d20b5c06681fb07420e5c1d182f309d21c7c0138abd00ba0154492814502b5009e03a811309ce06cc013821f052a032c0f3819d03b501d6098807509fe08320a2c1450292060a0adcabd065a0dac14a4123824606e2004c9c10f9e1eb43d78615135e26ac4748009095d04d60ad81da808f0c0c44281f7008d01ee2ac8549026a1bc2023c4910e162af43e0831100ba011c03d83ef110a179449687db13022b1402c89ff1226277c48e883f0556252445f884904020b9c16b81fb06ea0b0c4de841f8c6210242d182a886231c2c5628047157a015421881ab125a24945608693110a175c3c58918808f2b144ff88850e162af402c8311110a179449687db158a07e44898813008e21dc4f284331246107a2a6c4e9088114fe2748ac109cb2214349878a89af1f6c3608913120a1d942eb402d811a00b2061c27b018506060f38180899316dc46f441f8832058420f44bf90de185a25ac05f00ba13da259c849108e0d1a219c3a1071613321c8cac109e21d2a165c7d311721f0a051c085014610ba160cd2f1036156a15ac47304790a162378284848f12ac27d86a481cf27fc2eb89df10ee0f9c0aa40c383ce0ad202cc49111221f2425f8ac50f1a2b0406186c100b1030e55e805d09c60a8c20781f7125a179448e84d702be0a541a240598f922b140fc853f01ce) (ReplayFast.packedGroup 6 0x1aa017cac3073e0fdc4b7889d0a4a16940308af700d6012c427802f03661dea10ac6cd0d32085448287430fea2af423a8a15125a0aac17d805f0e4a1cb223acac3073e0fdc167896f113a105428c853d071e293416287ca842b1b343dc8a150e5a1c9a0b3c6cd06ce09a42f381b50b0a2af4561874310060e7c3b78771042900ae1cb81b106ce09a413282610bce19040158265158a0d9c09583970c82059c5288ac308ea13dc1fb817089ef179c0da87431579059e44e8ac512de059c3de876f0ee2175c27b4167958a191a015cac9058e13c401588a1073e0bbc561870b125a244c2c28abd10260aac43b82df0d9a059c14a809d01a608820b3c85b05f6285402f80f70eea059a069c17d01a511d6562896f0f7a1dbc3b885d713d628521cbcac512ca14ca095c367158a09a4132812b060611ac23a84730ad50b360008a7b06b2242431d8ac3072e0184164c2cd059104ae50a848b0255166e0a5859a80a70a5424b80530bf50b6e14a82db068d11ee55e847a8b1b1ffc0e4452d90ca19c228bcac50fb627fc088858c89ef28544f544e7869e18ca23dc8030c6d106e561809309be11ea20ac9fb0fc224d45278526871f283c4fb89f086cf0e3c20a841b142a1b344c08ac504c2179c2738367158a1b341c78a1513020fbc4f889fe86cf2b240b883a90ede089c11085d7008227ac3b7889d0ef61e240af894b06ce2af2273cac50d9a0e3c50a89810d5e0fbc4f889fe871f2854366852d13022b142f382590f26213427381ab125e227c35786bb08c2112421880c9157a1acc401894b0b6e08dc4a0851709ee0cf44ff860b071d139e50a86cd13022b1427387b9100605b455e80c9018e1a0c21880ed0d220b0c35389f089cf2b143668a151302179c31b868301ba03b40d681b509ce27c44ff46bb8d9a28544f889fe8d672af4401870b12961444561865b11a62402357cac90ee205c2353c99100491a0e50a81128c6f28544a08691042913963e8863709c914b64c086830eb61d7435385d7084514a62948b570a59139627289f08d53246c5c289188d4f179c34187b90f7a1d6c3ae875f15920ffc1fe81b504291a7633f86f2842b2af44a588210bae15b410a891a8d37200c2884683958a17f40cc8abd018e032421885ef13fd17f62fe8ac88ce70d3c1aa80608a6728543c944238d9a28544f5434388460d0c02885328ce324cc2f38671170a246a338c8650f01197645086ac8cb3227411b424f8a8e093a31dc86110a907b63ad897f03d910664378418838b21dc0e2421b957a200c2f9821a8c7311cc18188d28c670b44192449d875e1eec76f849c8c271ff43094631803a007c181829505b618be245885c8327064c18486ce8c4f3b54213429f900e0a7c35041739512134a062c0c5006e05ca25dc75309750b762dd8a8705b912ee36084ba8c4b113430146178cda0e722fec96f0bf918462808003098d183e5448a7f073d18060d3866d0f3e21a21bac09306e917f6529851889c311cc02184e0844702842dd82228bf71c4c0d243ad90de0eb20f7ca1503dd148e53d85bf16d6148a2fac9311cf1158e53f888912de158a2f7c6cd049117b635c82488bc31ff41ec41db854601740ed449b89e2126a2a3c55d0c5d14963b480d2828305440a085428a3b0f8c3538ac089c72af42ed894b070d12861c584a08407080c68080c103a6336c58a8d02869b138c1a6449b8a3a2b22100c20102510b0e06e82c285270614411423384da0a4a0cac49b046505ce008819480970074025416b82d605ca013c303004d023e2ec808e856b0c0c15a44cb8ea620320f4ca1f03d10e7e564839f099514665648525170e1462044c37301110e8e43c83a2810302ec040439d95820e742a3407982be01e2088c7ef0221092e3d1824a8b830c342fa40d9911603621c6c88b0719131e2638e708b7f16fc56445978c0a069c41e879883cf165c0f3459b821e18b22b5c7db07c9156e295888d137515365038a4f09e911ee23d8ac285971b04165454b836214022a4c67b03a114fe4ff82488a3b29ec2fd8b8d0a45145617a814b063505164ff814489ff29ec47444f58fde149a273c3fd15920d640b844e5916626f226bc6830ce61a7224ecac51d861272263ce73077e19c224ecec9093912b607e80f5142a1aca250c26f11a6018222ccabd0ada17bc22c449f81ee0aba24eced5080a1d8223dc2cf074d11463f4859a888311cc2a2443b845a083a20cc5f312a203a2065cac9114a22745c680ca882f25bc47f43e98fb61ad43a043e58d6a2062114c22915810ea644e80cb171a1cea1b6c4ef0a990226044854a85fb17641b6855505f90db61b6886b115210ea1d1c84910fe0d021d0c0910b890e6e4878e7c857319dc15c439788ee137c292438b84de10f21c1c6a509f50de66778cdb09f618921bbc27109be1e3a1bac4df0eb109264b2824886cf05741b340699582104c0d2840300d21e1a147c5cd051d0d36560830305460d321b6c86b09e90b6642e834500a2015c0d282d903050d9e181836686d70b3c17043678916115c00c82e8869b103c14a839a808f08bc023432d8286078a193c2bb118a060a025c015009601aa16ec94b05b90c460ae8456848b08bc118824506ce0db40d242e982ba0b9e0d2829505b62172172c473002a005c468421984fe1e3a032c89103ed))))) (q (q (q (ReplayFast.packedGroup 6 0x2a2425681a7035e28540588303092211ac23789ff15821abc0368491056a0c0c560815f129624fc4a4852112222af41a8805d00f20d34544836d136626f400386fd072607444c984f480db13a427781e70d4616b43dc88490cb612d442e837b01921924014871f02b201b40a48180829711ec08980c9035a192209dca15016221dc43a896506b207f2087c523159102e6561892d110a043c561859f168a02e40778ac512ca179c3858913123a2af42eb8949017e19dc28b410f81722b0c56289650032179c21688ef11d61c2c48e8abd1292232c00480bf0c561ecc3e887e109ca283416240b995862b144b2802b06ce09a415e8885125a1c8c216847714a2168c0b984ad034d01be1ac81e680332b144b2806f0d9a00ac1b38ac504d2179c0ff804b158a01bc50a8ac100560d9c13482650bce096405f80c9021e05840b686a9017233bc101800b0bd20a4467b83831a6a15f40258747158a1b34037884d1bf209f42f3825904ca09a41b3802b158202fc064810f02c205b4354886f09e638342c58d3d118609043868e191c5e157c1f18c531d0603dc22583651cbe31a409d82590bce09941348ac506ce00ac0258ac100de02fc064810f02c205b407b891d02be05c422586cd109a1aa4437887710f2285421e867302aa0064168853d078a0f2c0d981750c8a11ac247843b045a052c0fa820e82eb2b1435d4155887a19cc46484a100a205d209dc3e903fa3c9c1cf864902e604ec256848681732b0c2588949110a2b143ed89ff0222107c46e8155017107fe55e847b1006252c38580e501a203ac44f85b70a22196c56186dd067a069c08584ad15120e7a0feca7b057212b42eb81e7034d07d616681b48367214c23989f082eb21141a2416d8fb61b3450a884d0ba224b456180f70896180c43c8499126a24143fa88050c86009434c86910dee175c0f386bb02d60fa423f81a707da05d453d864882d710f423982e50ca206920b0ca150d9a1f5416b8361128a1fd44028603142a21dc2eb88150b3a079c33380a102c224b43218ac3004a192434c861b03fe0fb20b0c91d0c56181446e410f82c2251c08741618f6202fc62980c919de080c2f4829119ee0e0c69a804b0e8e2b140378d3d158200ac1b3826904ca179c12c810f129625245c28c6902c22b1450a816b0ede1dc4089416b87c633bc101800b1a6a15f456286cd109a37e413e8e0d09e6162c7418a1515923c9c324839f09be06b45448e5f095a121c2b8883504821c3470c8e2f0abe04ec3ae811282c32b0c4968913102621dc0b58ac3158a27fc088841f06de0584371416b87d227fc08882bd083e10b40b0836e827715c46fc8ac5080a3b546778ec31a4e166c2898cdb07d2239c27d85011c0212942c887b5065e05dc42b8e550b6639a41cd8e65051639dc24e410f8f621ee4064806f142a1b340258ac100560d9c562826904ca179c12c84b103d22b0c07b877b122e2b24324839f10ea21dc26f81ad151222e40d1810f095a04ec1f488e5034e23ec0b5891d11ea24d41ad416b8e4e11fc3d0410f8c5a052c08740f7913a2284325406f8d9a012c560836704d2179c037816b00c203dc50a816d0ede1dc40ab85d7091627aa0b6c0c70192012c560836704d209941308ac909e2134c0d980130e9a07f40db416b80de012c560836704d2179c0b18abc82af03dc06380c900960d9c562826504c21dbc3b885d711fe057c5608631060610840b582af05be02740c1815708ad03de0258ac106ce09a42f384b101ed058e4a5870b01ef2b0c017889d0ef501be10a86cd00962b041b38ac504d2099413085e700c205b40d6874d02c61f6c48287f5100a0a243668ac1113a105424d8787044201bc04e80f701f20a5417d88790606205c4f6838f127e07d43a24289959200bc16384f1158622841108913014202e20b6c0c70192060c0d984b115860fdc0b64215957a023a0fac319149a19a20d9c0c9018e060c16f82ef0d9a012c562826102d6122c39e89fe82df0fcc560416b82be2b041a08421093d012e2f3804b0ffa0b4a0b4c7e1107d032e360890480cf2854089404b958a012c50a80b080971d943b385d6805700ac02587fd1581012e0158ac104d20d9c2f381b3157a09641328ac501921a1406c8ac30c1e06c406587b10ed21d4c3b38ac9073e175c26f86490c96012c32e882b02be019c34c862d01b5019e2a188db02de019c31680da8197179c562802b03662af412c826906ce2b0434281690c1e032c1fb81b500961a241ce4169958205ac543868d12ca05a410a89b680cf019c20e881f04120e241bf829508160d0a0b7c9c712ca26da06cc92d01b2175c354404b81fe03c4336879f02de07d402542158b72236c46b85d7122d06ce1348ac506ce00ac0d98ac10b761ffc2f3870b1586183c0b487690ece192c2eb8840841f2b2432481f589be052c10741b38d0a2b020b3c869158504ae44f84c8805700ac1b38ac504d2179c095802b06ce09a42f380608257271c4b2884714260a244de8a89073e07cc561406190de1ab40fa88a1058d012e4ff86c10fb615d2015cac5009600ac3ed404b93fe15aa017cac909e20e7a015c3970056058c5878167060209642f3826104d22b141b3812b072e14b40158b0f02ca058c0b3821503620a541aa834f000200bc38583b912262af443b809d01a6) (ReplayFast.packedGroup 6 0x34cc2be81d704fa095c02d814d00b6359c0ab81131a7635246af8d53018a040c14880730ffa086c2f2877705a5055e3608157158905362ab8ac8818b1d3c39f886f1ace09c46348c67083217cc4a888f9017e2b0c41585d10126137c062843682270534089418f82060a420c2c6c102ae2b120aac86f061d05360cd82710a1e001c30e411385be044c0e082908227250c0bd82df19b6074a065cd6703ae085c2e78d26801b00346b381d70196002c10b857d1a66349c2e740cb81820a4408186b518d2200c2ec87db0f89016e5608d3d07c60552006c00d03a603040c7800d03a603040c2800d03a6030400584cb1a4e34cc2be827d04ae091c0818c6900b606cc0608d271a66032c6a48d3b0299032e0818c690ffe076c6af873f01961d943b385d7022506ce56483a9158906165608d3d042e0f8c13e8d5f1a9234cc69a8d27048e040c0ed818518d1063e6338103048e06cc69a827d04ae1d1c2658d26830b06643ae875b0bae252c354882102cf188417b414d820631a43ff81db04e2032c3b287670bae044c10a823102cd044e0818c6904e208544208ac3079a024c11b84df018b0b441d3407392860b7a006c00d060621e4360832d1429003606282910182002c144800719b609d40068185029a179423987db0226053466d8043000e002456187db079a124423985e50a4a2b0414c80730bca1b043a180c70ee2175c3a84073957a0e7402e817b031e0e2c03988010851044e564850f0d8208f42188ac5035617fc1468ac10eca2854089428985be34d42be827d0e8e095c69387530fa61ff406542179a7a2b0400583e30afd085607487e30c7a085a0d9c00b1a6a15f20c7c75f0bfa2b120c6c97b0319053610a8ac481b3179406c40c5829a1b04062820319de336c0818c67127a143c2088ac504910316360814d03b6040c6338c6919b60314401808f142a063c08186c118ce250c2088288831f063c0bd8ac10d2a16343b287670e4e25f436f83c4831f002c0c78ac11a7a0f8c2bf827d1abe35246998d270eb61d740d9428984922b120c7c7650ece06ca0a6cac903b6040c6348a1510060a2456240c5820631a42b68877088500d63b7814c801b0c1401a8385006a0a44060800b060a0de40068d67018a1b9c0c78cef00be2af467b85f3070634d42be827d06b21d1a1c2c1d705220304005800d0afa0f4469a8d3307c6349c2bf82df1a7a03142e74035860a0f740818c6718d21c2401a8d6719de075c366838507b10f760818c6903b60c140068cdb03a603041ee80c100160c14006857d07a234d469983e305be349c2bf80c5097634f21eec1d704fa359c06282df1a6a095c3a388e31a4d0f661018d27001634cc2be43d19a762b04005857f0afa13b46938d3286f30a44060800b001a336c1238d350afa075c13e8d67098a03141bc8d30878b175c4fa42b3926617943544105820a14c210cc69107a1053e04984df0f0500ee10c827f029e0694159803a825f1cd409784d1090d0e562e48828851f0a3c1ca43b980122b0a1cecabd017e0a6c431439b95920ab43254153957a02fc3cb41498292054c1ff83ec872f011402186e886330c64564438f8b76252c46f437f9c9617242fa42b989be0ae43bf83ef09a90dee287812086df16ac44c85cb0b850d9e049875883ab0f7424a81d485f70bec56143658d8e225a1accabd129603da1a6c6c10669012e49f804a866b179419a434390662af2063c76f1006033203fc0c700fd0d065448a7b073d0cf63cf823515810cc64ff81d0865b19e4562431987de00ba18bce0d09e6162a180cac109e210d217dc3cd083500ee01d80e0840f15cc405820685ef1b4443b86e085cb1f5c070423784aa314c1e680930206319c05f8375086d016e123825518a6188c11b889b11421c2c32c8ac905ca187c37281ad1586095462983cd0206319c3f887d510d2024c26f841b00b61d641d387d705a210da172c89f01d60394081825518d2314c31186dc85bf33bc27d81fc859b0cb437542c7910a228456184df057311c459982f2855f1d942974289891a1df416942778ae2144a134c6cd04cb28544fa42618d9a213212cc54b098d08862aa86f0842b1ae429f41bf84ee141423c81be841f161c2c485cb1c31083612a84a6840f16ec4aa864c83ff1cd40978773090d07f667b86a483eb14a456240c3925a177c06141db8206176c63440dd81ba0394076876f09ad06ce2eb83e7084506064c083ef0f3105d6049820d10d2136a0b6cad305ee27220b2c80307b1058e2eb81ad07ee060a0b0c839104e15020abca1b103905566a48d5e82971aa448e889f0bad04ee43286a881f30c5c6fc40f7957a202c10340b99a4e0f8c2524071912218fa036ca150d0d01864ff833080a72244496891c8097249c48e402b90f20c0c33c4019910a03dc561400784d20d9c003804b158200ac0178ac915860b1c44a801904c20e442f38497122621e42108252805700ac55e804b1582001c1b382690bce058c047402b958a25bc0258ac10032001c0b2836704d2099413085e700c2227424b81db02ae126c1108787013a03e4038805310f20c0c20b40078d9a001c562824913fd001e2f3826906ce00ac00c80b901ee2b144b282b5142a0fa409d814b00562b1400c836704d2179c1308265009602e407b86ad056a0fa44b2813b073e)) (q (ReplayFast.packedGroup 6 0x29943c982be82b30f741ec823a81ef03dc55e407595820a540ac8075044d05fe562828d02fd0c165628ec3080a0f74438823b860a08ec16bc1730379098e55e864f0869097612e82d683b72b0c562807d115504b627581da820b2b0c4428263125a1fa435c85a70e6215642428105025a14dc3318495065619d41e785d71292248224ac559020a04b424a44c58cfe0cc2024c9c10091126e4ff86b910e506664a585db0332044c24d44c39c9615ba24eca610939091636088b6807f104c122803e8977078c2a481a689733bb424444b586f2065a1e3c17d078d095610a818f04a90c36779830c844b3bcc11243c39de60f0a244cef3091112c6778822484773bc411d44ab9d963b6a182cef906090f2e26183ca876b0ed41e544a7898616420edc1db0b250dbe1b78e54829312e40a441e183c22b2209ac0170269100e201886c824f143c093443d891610f2105c3ef041510462088abc84c7280413144a394321b2a24fc50f04a1127649a89fb0a4d061e3f48679030e178c2aa86b70e061a7224dc75d1041072643a88770ffa17940e4413b926604ea157c9730d1e0aba03fc37300fd12662f186d10389081e7788206838b15442b381c487cb1f6c3a083e50e4509de13b8ac2878f0f1c0d1412787de049a24ac6610a6d12365648a4d14de147a23ec7e908f9108e00a842283bb0b440ee40f78ada03da226c7e908990ba60b782e8806b17943b8803483cb079420a41278606049a23ec7310ab21a72226c6c508f90a3e5628ec3080a0a3a0a4c3d502910cee19d8d3c829311340a4411b95821ff44b286cd023505866298abd18ce1ce40b043c78d1e0f1a23dc2a3013111e63648552879f2b0c25783ce8237285408d43cf879e14e2195c59d065507860f0802e87a3243c1e84475800e1e72238c8431125112e13780070a19110e55e894b0cb510f650a8792826b006c00f813483b309b40ec42ef85de1fda16dc2db03490c1e3668306847f2b0469e83e3047e247a21dc651094110d62d8838683b309cc38f41c38386076211fccef047d086e629821a88472b0414d801b003a05bc587817884ef23640d341018202153a10dcabd18ce1ce413b419790f6086c0cb44218d6a22da11fccdb09f608fa161c2c31ca5107611081a28837259c1b2433586762b02128c6b50669081e12c825083e3081c0f88444865327fc194441987ba1012189c5830625105e44e86ac86270c4c0d14415829a0b7a087cac9113a25ec08744119296195213ac67f13fe09d2205c9ff0bd908ee77c84a280eb08ec03a42dd91360b721f9c5f10ba50946244825084b3130412c858e84a30894128420b9302082a131c92b0fd6098a0eec2ff07660edc569413583ba04d40d2425182e60942107c84b101e175a0f2c10303ca083a1eccec907b10f9e2e68eee85070a0c2da43dd8f7616d21ecc7bb1dc10f467358e7c879739a42ca43c19cd239f20c2c1850af9002e005857c875f15ec2be430d9e4a1592059cf2501650c167938560844b3c9c2b241739e4e02ca095c3051585044e401812a81cb227408940dd81ca0372026c30d0099055e1128ac082ab05cc0aa8156810f021c21b420f841e1a921d4ca150d9a27c21d0c3b50b250e562f9894b0daa27a436b8815122d01d603a8294871731fc3328c7c86d3007c00e8368870b16b42cc822a847b17dc11e4383930225bc1cf42d786de394a12accf704a905165628965028909ae14c800704d50a463af82d682ff0a4429540998132069206ac17f01a90dfe7258936840316ac10042b390ca0aca0e0ce0103810de62d088bc86cb1a8c47042179a5e085a101ca5b0a5507060e0820285770aec235433d958200542ea4205958234f41f18204865b05f4560430f8e8e095c2e78d26861313cc49b42c187c60b02114c229075d018e55e8ac1013a018a182c0930a750bf643c815f122d06ce70081b280c7018c1e0425d9c060972114c39506fd05e6560817904510bde27d893b09f10b1e11883a0840724dc10185cb1c29082e1058ac4858716ac48f86bc85730644137826a81c7200c35a80e2809b068402642b78cfe2b12051c0e501d61dc4051415582aa1a943c2885104190a4623b8a5308e10a3654484f113790a2627484ef0e3d09d60d38605056d086e1f1821a84ab1a940f281028473001c1354225852e08e404e8224848f2b24287802e848313c415c423f841a13e211ec947113e245a11bc33d0a69086e69d84f8842f351443d410382061a943c28851127508560c782de827f336c27d813e841f063c11f42039c622042100ce3110ad076e718855e83831cdc70d41bf8e1a083a0d9c70d1c35065e6ae8240832b080c699418d840634d2005c203001503060608d32830b030400541738e52133a0b0c7290a25055e3948d3082ab0954255414d84aa0a42081c103095505260b081a282571d6c1b24113858e2b22076c1950401037607682c28197065c0a440c994f605ca063c18d159100ce0648309034200ca062c3cb037d023e4bc80dc80e7252c095400d80e60304148810318d20314039808f001903163ed86b5100617643e2408f81820a440818c6718d2080c677808f1592250c0c2408f811e1ad44a880c70ee20bf2039c00d001601cc00680cb018a132c69340c59582085c13e805b1a6a0554564811310de1b0450d832c80e7) (ReplayFast.packedGroup 6 0x210c2b6875480c700cc5628967129629ec44e85db0efe098c00380cd06be07b40f082b9011e06e43b8894b0bb60d0c303843e80931f6c2854033958a01943bf8049158609041b988610606155c1f784f10e921bd42f2841708da11bc06680070fb600cc3a8885910ea042a019c30309162af4031817f05d218c4188803307b608b40db40658d9a179405183fb044501262f2804909e20c0c032407182be0c0c13789470321019635a806507d61f6c2838071157a142c0af86310621094e0c38038809301241298abc8093012456289ff09160bdc43c886f05f6108c13782e700061b4a0e8c0030e6206940e882f5103d0126562804901de03ec4448abd05d50c0643c884910fe2172024c8f1035e122c17b887910de0bec318826f052a115c42e815f1092012217dc3370ac50bde562896513fe1602175c94b0d850336066829b1582155a066c807157a1b0444e894b0be61dec06642539296176c12940dd8cee0372171c2c702d509964b2826485af195c07041ed8bca2b140f081ec859709c441d42c395860ab417d42b7951203920eec893092621244e481dc82572b0434a880b0b5e150a052c0a5025507162d882e3077a2b0c1f8809309be0b4441841bb913a2b2209bcac3125a2214398874103a21f9c33b8837009607141c981a30186167c09b842d037612ba158c44308550a7e4b88602853b09c423a426b833609aa12ec3570a35067655e8ac10b7611640ce42378c0a078c0d3868b046d04a601c84fb18a62af439c8c6719b604a42b78d270d7a097470683e306690a461f4856b0dde0af433b82b10ca6068a132c6b513fe0992147c92506f507be1e781ee84eb001421b426f958213c40ae40c98e4609dc23b80c90959099e14783c30379090e14f8ac084571f6c3a040fd81de03f2036cac50c0a069c2cb883d09e201b45604227860611cc21d422392ce28542eb83288427062c48f41fb95820f8c69e8d27031e030402d81fa84171dc403342039bf213cc006858a83f7040c10b41f99a4e063c060821504ae33bc66d84fb127612d20dccac50c0a1e6442186350fb606e207ecac3110a24b456280fb01fa09da0f6c1ed0b2d07de5608ac50c0a069c1098149804a0a3442f40db90e2052201cc03901b62b120f6cabd1006110a0f0cabd0bb21a6a0eac0fd01f6111449c41b98b2e1e6439688430839066627984a6831b142424781b8831733bc101414989621aac0a441878112036c562417f854a07520a4c4b90291059e5628ec3080a07e20b1ce0d0af105260b981bc8227359c0c6830f0eae24dc45d81f71c19036e1b0806701a203ac2fb82ca817b182427c82c2811302241488ac4811302242f9894b022606640b3814a81132af40fd80db09962b04564808905362b140a486cd07ee27fc0bf8267017a060c18080a10456058c0c3417f93fe19fc3e98ac909e20224366802f03c2062c1c1820b03521bbc030887511721bfc37d8615109618320a4c1fb01b61b34564817f024e2b0456287530ffa1f4c15b89ff0c1a0f54340884b0291036e06d8ac50815036e55e822303f62b240448a150d9a143c02b817b08620d043e982b703da2b144b280b100ce27fc06d84ad1096227c1c286b08447132c560420795920224218850f06f6004c324405780ae003a101ccdb05ed07ee0fd840b158907ee3e98ac3110a080c0fd8ac3159222143e98a150d9a05ec5628a6501b627fc4b283610cfe02c41e2868110960e1413a4203957a17cc3a1894b071a1d6c1f9882083f7132c56041f98d5612c425c82d683eb174419041db8982081a0c8c63108ad052656087fd0ea618342fb85f90d9a07ec31281490df6185a0bfcac907de091a087c8a3127504163fc835c81ab13ac2ee4049911213fa01cc4cb1582012401c8ac48093043c561892d110a012408281da8073043c01c8abd0656143c01f86cd044e1134262872f0e6605fc18c836100ce20542f2875d00960b4c0f380d507b105fe4ff8965142a29ec44e82eb14a60dac334403f86560644225403980721ae4195810f0a1e090c18c85db158a2594262845102fe157403f81f507fa0ffc231803f086107d63978ac513fe089c4b2810f06560adc2ed894b0a1e00641a0891d009619bc321820306b500fe0da803080730cac087850f04720a6c4a585db04c62b141138a1512ca0cac087850f04860c643c980c508e60c0c403829d0a22250430281a70d32001441e84ad051a2a0453883f901ca00e448e89330ba200fc18f822303f2138c2f581f4847309bc0c882388487176c4a58a7b04862b120bfc2b7158a1ae419889ff08fa28541138abd1296098c1ee860516ee2a04538817f06b6228402543dd84c60f664b284ad09350dae3b183c486770ab41b5424388f2294c44e85d30cd21d8c41042278fda1272082c6b90fd2008c4fc810480932b0c1958127125a17945628ac304be2524442804b0b4e29944b2842d044e090c47788cd0c5601243cc4227942a2b0c2d3822684bb2af439c8c5318ce03b42b7825d0d7a129419d8e0c839325940e48720879f1b34350410182fa04040d1400b832a002a0c6c2550319097e4968885123907be3028a8703de097c03641c3942a070a195cac508150b0e1618e64857f1a5c1e884eb098507a64a481e8845717942ce889f0455089e4b282268477079c0d142279586))) (q (q (ReplayFast.packedGroup 6 0x27403080088093102c4ff818d00b2012426f83cd10d2018c0e687f104f613a414483970b520c8418e83db02461124227837d00f1012650a8965065221dc66d840b034213ec72f82611c1a080c74184f31bf2101476a809104a60f8c6938ac31c9213ac004807b19de07e445d89370d2e0a2c13c85b31d86036c0248d3d0d261ff408083228143171c14380b2813b09846fc8965142a2af404e8d6702f6018204ec2531a4e31a40c780c1042a095c20285b315860a9c44284eb1d86392472f8abd07c61d5c45d89370d2e0a2c07680db02f6011c2b786bd116219ac69e892d0e46126435f40238d9a024412984f1157a018c5618023125a1aa2031c41309be024c434817f018d008e72f80a11c1a3a0c04884f104a6104c6938c69031e030455e83e310f221946fc820309e6034c6b3802301a602442098abd054604541c84023842a045412b8d3d02ba1e1c01187570cd606942638ac51d86136426e84df117622c404e8867067a055c0318ac31c920c2425386bd054a1a5c0bb856f0516011c20c80eb1dce10e4203840d015d03ae06d80f90c4e18ba069c39d034a2b1455e809110ea21dc13780d3157a21d443b826f02fa186410782af0ced0286437809114360282063c2cb004502862788947047a245c44d80e5038e2b12048c3df142a2b1419480eb0d5e175a041ccdb03a60b7c27d8cef041a0de411f406f858e11ea01ac32b037605640378083006a23f45624083958602441ef80c70b7e2b0423b82310b8901be0378ac3006a23f4562406f82e206ec037808305f202842eb8ac1129224fc35485d107be16fc134847705661b340dc830302d61fc456287c5091a242a0edc28b01b50726004840b158905962f987c481771fc413881648117010c13f8ac301be024c1e6814f05c9020604080bb0116137c018803a816712ac0598ec307ce1222064c9650191044e12a811283872b0c110829082931a7c0a48ac0837b0564250410b883e2b1206fc01100260b0a068c0df01a2070a01cc27100720dd2059c0b302160c32029c7d700a505ae0ac816a837300e411341b78d6a0f1a0d4c2710c01068e2cb8ac482031ea408041a190ea0a7a0ccc1c915890006000839a831b0a940c6416993f605a20c8c3ef0002091a09ec0010279061e000833282ff00e412d41738072096a0b6c2a71589059e01c8376816702cc0de4089808e036a01cc089007105660c38038829b00e46938c53029a03020a9c405158902ce059800102e5036e00080da827700040b341218002076a087c001040d042e000822481f300040ac40ed80020c1201ac035159103ae10c8ac8819b000418c402f800200ba05ec001073d029600084328147000432440a18ef62b22047c00107f1021e00084d281071dc456440798002133203ac00105e501be3b78ac880d315bc023406386aa01ac15282970e3d014e0c18083010d0006000832a8093074c0fe866b1d06397c275810f0179011e72f84eb0ad100ce0af891c800300045608556806302941d540018d9a0002016c3cd04fe0b8a000cac5000208640518066804701a4024400180022b0c562821904161f92000c063157a01fc26f82530efe011c0af800104e204840a9837507fa218418582c900590006023803314f622740318abd05361dfc11c807f158a259c00083fd07fe10c43a481b50bca1ad410c83e90fb600c445a872d00a6165c3cc884300dd00060198063157a0a6c3bf8239008e01fc0118033158a259c181825300c62af414d877f0472011c4a48a7b09be000443082cf05920b843cc8a1511261a4441b805300ea000c2ac841300f22b142e8892d126a190c1d384090fce1f7a03cc40305ea1b3419840238e9201e414d82390fb62b144ff802280f32b1410c8967142a1e4c2f287db13fe29ec44e8597011e2b1410c8a1514f602845628a150d2201e403a80eb044502862388074811f1e644dd88430d3201bc1f6855b0a2a28d42aa823a80df01bc0c1407987d22b1203acac5138e27144b381a700ea24441944075958a153441b8ac5138627044a482c508121f9c31482a90aaa0d8a029cac513862524397887d0c861532023cac5142a1dfc031889d006629ec1818047157a0a6c11c83e90835011e0318abd05361dfc11c897b158a1794023843d107a227410c83e9034e1dec0f38066808f018c55e807f0efe01e41eb8063157a01fc03c88490066211c42e8355069e13cc3bf829b047227fc4b382531a4e31a40c780c119b6040c12b8185008e07e40ef83171c1a210c41e8cef113a397c27d8ed518a607fc076882d00ea03ec0778501033217940298431043201ba029c0ef01f6140469380ed080a211c7068843113a3a0c235813b00a6174c07c8e4b06263b0c35e81c11a7a05dc15f856f017216cc1458e65065e21c430482590b8e1aac244828704cd01be0d4806f034501e60d0819f0e9210c419d40758fb6008c29981a6808f00cc53d889d0efe018c55e829b04720634135849100ba2b144bd87db13fe09cc136830300ea09b413984df00f214843cc835106a60a240ec8029139205b417883bb11820a54050804680eb008c032883d09660a2404781af0aae01d2047c1a709761c3c3c94065862a1e62011c6b90045018e019877f00c600fc5628967129629ec44e85db10060fa410c82d3146a1dc40dc86a303aa) (ReplayFast.packedGroup 6 0x1361298d27001e31a401b8d67042a0d340314037801e2af4195850f006e00fc0cc8ac0806f013402f8c53027e336c561832b0a1e003c6348abd158a094c6938199158234f404183e3053601fc13587db0cd600dc0cd86b504da1d04140849113fe31fc63e856b0cbe04cc09784870c0a103c065883d15120db40c082ba80bf2b0c0078c69157a0cac56282531a4e09c44a180bf007a024c01c83cd042a2b0469d866b00be062c48f8d530a3a1cfc1f482750351017e56183cd017e094c06f832b0a1e0ae4045802b01e6064a027c127065501360268ac50d260362026c00f18d22af419582531a4e2b0469e83e3016a336c081866b123e00240c54045829a314c1298d27027e095c0cc8096801f176c0074041816a0272007c00f1296097a007c0d3009a01ac0078ac2807b01fc055400f8656003c0b382f50082252c02b810f15822b144ff82af02961f6c310831a801f059c17a825304e221a41e680930656143c02086b51006252c5628c67009e16ec1ac8411070e017c16b800f008a00f4047824b151208744ff85430df21bb2027ccdb0206349c5608d3d07c60a7433582128083094c19582710566010c239870b1586137c1e680390082013c214406b90061ad43ed8164809b034c0268199158101360cc80e301aa34f412983e318a60cac69380e10cd6247c07488a719b605841dc805d158a229c1f4832b0f3a09b413984910532200c18180cd0d9a259450a853304ca013425983a3069e0d54144810700d5013619580cd00ba1e743f882990336229c181894b158a01340ea87170e0a224c3788a890aba1fec047404d819a2b1430281f7051a0132074cd3d18a6349c041803f0435038e3ed8306809b013404740e1882a229c09f40d586560e62069c0070fb60c1a068c0071acd00b619582b30606094c26f802c819f125c09a82da814f03ec05340c794b221f2038c071065502267418ed5011102de19589db122502d6287829b047102ce11a8868815f359c66d8c690206094c693825100c502b627982be81570dec008810e8153162c03d40a38b8e1f3414380a2814f03fc33d8236814716f4059409d958216ec3ec809c814316f4050409d90062b0419f80d102f9026e3f885e0812f2b0469e83e3042d025626f8366811b0a54290408589d62432040ce5f00e901a6100812c80a339240344049910a00f42f2805106aa0c0c024815f128e0d1422387a7064101262f2825e800721e401e886506aa2b14040815f0642000c561832b0bca27a44f289df088e112422780910602012426f8079017a1f6c3e388a115122b0427883648103020450a80b0810301441aa887910ca21bc1a2832110a6111c2f7404984e202fc08f803d00822b0c49685e501c2014404b8003110a1c2c35488130556097c216802703d621dc47688cf11962334560880702fa0ce2020c093079a0382013c091157a008c08f8355007a1e5c028815f004e0cac020887904e2143c007810f0a1a2b0c22981f5055501060af813110560cac06f828e804f21941e9891a8047009c0114035802a00742f2811d006a094c045870b00462b04020805f00ba0122020c01d002a179408e803504a6022c385802301022b0449682ab010a007400a827f0bca023408e803504a6022c38580231582010412980d904222b1417a82ae810b045c08a4081910a244a03bc201057d01d625383cb09d60dfa039ce4b1cbe0ed2031cac11a7a0b02030c7f102c900ae561814f055a02040c140278056009c2058ac480931b3433e4037923e13ec27c4027804e2b0c442804913be27a4432834f006e009c56180050012018403180271586057c31f40638696039c042805f090212dc2398ac5125a0fa413b406190ca0d3c22384b7014e3b9c761809104a6116c2458ed508be2b0c00489df13d238341018df910ea21dc72480051a4e018407180fb01de0712030ce83001233bc2758e0d06d20f8c55e8c6907ae08540898d670c260e8469e81770cd616cc45886bd0ade0354145804701b501260138ac3110a24b448c4037804e2b0c43c88851225009e04884df01260f3404a8049004e026c05680a701560ec401b830308162b1201bc09111421e9c273842f10ba0d1c01b80e9157a017c15681ad0bae16dc2324027812a02441e682530126137c030834f05a2018c013831d0606016456280370ca211242278075011e061c05182ff151213bc0d6884904ca01dc2eb8073019e0f2455e406390a602741d44061910a1e9a024c09501220f3426f8a1500920f3443c88650ca21b04422809c80930124450891280930184366804908aa116c03c4061942a01843668062813b259456240758126137c1d983b7070201e403a80b7016a01da04ac091079a024c26f803111420dc41b982d1074a02a40e58095013a057c17e891709fa0c9401b8183035a175c16a85b7157a2174030840b1589027604883cd0126137c16883a5012a02a404e83cd015e219403088530d9a092456240af84ca2b1204ec34b10f228540588ac480c719e45624061888e117432840498db227ba015c09110de251c0f988f710562b0c2e884df012600c2011cac500462854366826100560244129841318d22af425f80491cbe008c4b2853304c21b3450a84bf1c1a080c74184f31daa0244129827f11920a145618e4908ee3b0c275807b02ee)) (q (ReplayFast.packedGroup 6 0x8401180fd065600440d7845f0d9a2b144b28a150d2a128c4dd80270656120c247850f05662b1431c80c5000e08cc0ee81a4804f27fc3ed81050636190c33b8837028500865608d3d007e179466d89ff0fb602e4166832f125a0dbc7258ec3004d006619580110a1e115400c800f056637e470686bd04a6349c677800b032a008c629841504ae09f4279858b000231a425484fb06f2065c0d98201009e2b144b285331daa1b340a98e83120e2b0469e803f19b608ac05c832f06de0f4414582790b6600cc4968021014a0322019ced51d06392c1148ec301b5007600782b31bf2383435e82531a4e33bc00581950046314c20a825704fa13cc2c5800118d212a400884fb06f2065c0d98201009e3b54195850f158a259418181531d0621744248907158234f401f8cdb01720cbc1b783d1051609e42d9801d1c9608a472f80a28063004419586cd004628545628ac302da097407a802f13fe078c08881370662252433b883704bd00be28780b5048608e2013c22901b50096008832b0d9a2b1424c822b016a0cb408d401d9daa054c74180471d86036a00ac0110656049c00a80368037005407e8ac306560044093848b07de143c3668303158a08ac03e825d028a217423b8425010d0056195801103220664560401186560acc56282530bca27fc0cc87db097e2b040088ac3002a006c1f783f7019a0904234844f06e6035c2458303052a21741738427064e15141f6855d0a29006e00a800f056637e45628023097e383435e82531a4e33bc005819518a6105412b827d1ace1d5c0df81b309e608040278e830022392c2b783d1051609e40cc8e5f1cca13ec4b2800118d23b54299812f0c2212a430482050f9a0cbc0504015801e0acc6fc8ac5004612fc70686bd04a6349c677800b032a314c20a825704fa359c3ab81bf036613cc100804f1d060044725856f07a20a2c13c8421100e06644b28a15000231a40a981b1002e09bc76a85b3002a31fc63e838b00250056129800f056637e470686bd0ade13ec6938e830952081419782290f9a04ea009c4870cbe20f40fb4011801e0acc6fc8ac5004612fc70686bd04a6349c677800b032a314c20a825704fa359c3ab81bf036613cc100804f0842201c0cc8ac10d9a027c3ed84fb0bca07a44b28a15000231a419581531d06221449681110066042c00980111581004e01d8ed50a66009434c86910dee019c0d580c3080204e4092855d057a10b4042828b04f216cc009801f045e052441e81ff09520814197836f008e1f3409d401386060a54220854508fe114c224844707da0b62008c0150036007419e817909e2056a000c00110061082000c0111daa1c2c7258ac300460004195850f04a6349c677800b056637e40ca8c53082a095c13e84f302a6003c5628e8312ca14cc0138045002606fc0e083ff08c601cc76181b507d205dc28085b3005e01fc25f82ef1cbe383434b86bd051615bc4388e65024100be008809c804f0044020832a8027008c1958013091e111c3858ac3027a2b1400889650a66143c00c834107c211142ed894b123a24d4337804b017a094c36684df05660c0c1f487db00da16c416a815111f6051c095835b049e151c0c3847f071215140ec820880270cac01180010e162b0c09e83730a1e397c1a08019158a00444b2853304a63b54725894b1a4e33bc00582b31bf20654629841504ae09f418184f302a6003c7418119008a0fa40df81b3038214040328ec300ea1a5c424884702ee0a2c42e8e0d0b6621c41aa86bd0aee0482008c70b15860cac28783ef005e00641a08ac1039e202c34a81410d72010a000c32b0a1e004400983fd00021c2c56140238046009c00386b510061f6c0b24027804e00d456186b50046200c195803d1586037c0498049079a137c195804d0a1e09c401c808f00ae0ffc25e803100a5015e195850f011e2a2404984df02e60c0c02c801900020e3c0cf88490e320a84086810900520d22026c6b50fb6013201ecac1007a1f6c0b2404d90060592024c6b50656200c02b87db02c900d60138ac300460cac01a8027004617cc56184df1006252c1958ac50b7609341f787db0d6a087c03c860f11420bb40f84035958200f440186b50fb60592013c0230be622144a5892d1239008e0118d670656012401180d11ace2b1450a80b112ca0a9c43b8035004e1efc06e87a880932b0c01e8ac1158a24bc3498066806b2b0449781b68047094c6938cef032a31a410a82570eae00d402680038bca0cac5628037069a0f3456080230092000c132404f825a01ca026c32b158a00dc01e8ac1125e1a4c0334043958a25940f740378d6a1f6c2f28ac3125a2214562825f016e05a440983e5018e070a01ac32b0b8200ac01a8037009e00ea01bc2b3006a00dc2798df9001a06fc0078e0d0d7a06cc034820104a60cac021827f08e63b0c02683cd012a10a2026cac5080a3b547418e490ade0f4414582790b660222015c2531586037c015403b910a179412f8913022a01c201bc0370e360cac15982531586022c26f8093079a2bf4270803a806f0c0c195402b879a00aa007c00f006e02bc195804d00be0024561405f84a6137c01b804d1ace003c6348abd06560acc5628d27060618e4248805d069a10845608063100e1c74163802d0132314c00f81e512ca12fc09782e70f25) (q (ReplayFast.packedGroup 5 0x672000c007065600044a180030fb61de2001c007065600044a180030656000402a802b0011001e000832b000e002c00a832b0566000456282530d9a179415a850f00ba1244181818908e6285426f86390fb61f143e388070e2a2b0400c82c710de0264067801f069e194404684b30f960adc449401595860022005cac512ca094c693814d075e054c6298e5f0002003c19582b31bf23a0c09f86b913fe095c13e80150a1e140c284844f093e119c1fa83ad1ace091470683e9006e1f6c2b587570e0213cc00486bd0a0206cc00886f11c9615bc03b855d1cca0a2c13c85450c1200a414183911daa002a00ac0071cbe094c693814d075e0acc6fc8c53027e095c13e8ac513fe054c0008e8307d200dc25f81990ad614047068ac1039202f4279858b09e2392c03d8ed51d8605dc2d9801280171f3409d4007958a25941298d27029a0ebc0a98c531cbe000419582b31bf23a0c59983fd07fe0fbc7618ed50a6613cc00385b302ee006c149813f07d212fc00482570a023834725827d0151001e0008ac506560ff459983ff056613cc4b283ef0a663b54761814d02a6397c0078df91d06004c1498d67002e1d5c0d9801910de3834003800f056637e470686bd06560ff4599800107fe0a4c12986cd0bca0174279845508c2397c741800b09be18e400a86091cca15bc7258885125a244c155811501ce01bc56040078d7a036c10080068037094c69383af001e0acc6fc8d67002e075c3ab8010800f001c1454019958a2854058401780b60d3200ace711ce60efc0e587db0f8e1f1456088070131004e1598ac509e605340a98c53001e0cac6fc82531a4e3a0c09f83e9097e066400482570a0238345608d3d1c961af41f1866b0ade21ec73281c10c120f040ed4011837e06cc040400b80a22b0a003ce5f0159000600782b31bf2005470686bd04a6349c677800b032a008c629841504ae09f4279858b000231a400c81f9036608040278cdb000e005c0d880110d9a13ec5628965142a3a0c00d822b1daa14040cc8ac11a7a0a6c00e8c7f002631f200ec0b9065e0dbc1e8828b04f2397c0a985b31bf23a0c197836f1cca182476180da8033004419580b51582066200acac5097d001e008832b0d9a2b144b280150a66001c1a78295035e00c426f801915122a1c0b74019834600bc4ff8ac504a61d043f881d0800f003c1598df91c1a1af41298d2719de002c0ca802318a6105412b827d09e6162c0008c69158a259400a8533025e12a400884fb06f2065c0d98201009e184476a832b0a1e1b3418181531d0600742238019107a2ddc4218025034e03f42a2855d1cbe02b414582790b66) (ReplayFast.packedGroup 4 0x122000455e870b00022af42ed8001157a000c561894b04a600142dd80f705ba1a54543817d033a223c05d80b2800b001476a82b309e6000456284051586000c6fc800d1c96397c633800f04a63a0c560802d19b607ec0e08011000e000c35a8001157a200c5628ac304a6024c26f80f1014e21a40bf87f102c9001e00386b500022af440180030fe209c40b24007812a1844761869702ee0a2c2d980db097e058a002c001157a000c561832b000a2b040c887db0ef10016562896500022af4401894b0656094c2dd80f705ba1a54543817d033a1e442788191046a039404d817480070cac1818ac30006001c56280091302002c29982b3065618e4239825309be000455e894b10060e541588005119206f4030400b80123b0c5618003000e3b5412983e31a4e0004633818f018206141598df918a62af439c81e504ae09f40a98e4b001e3a0c66d815510f606fc0e0807302ee16cc00782b31bf2094c693800118ce063c0608c53157a1ce40f2825719b6055443d81c11d86260476a81531cbe2b14741853309e60fa428086970516036c3048e650252004c677400980122b0c00180070682000456289650a6607b2004c001157a0cac1cc400780022af419580cd0731000e0008abd12962b0416e8695150e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880088000000800a00020000000000000100440a0000024000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880088000000800a00020000000000000100440a0000024000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880088000000800a00020000000000000100440a0000024000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 77, 79, 86, 90, 100, 157, 173, 175, 187, 215, 219, 231, 235, 250] 0x4000880088000000800a00020000000000000100440a0000024000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j3.mp hpred)
