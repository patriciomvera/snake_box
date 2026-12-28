import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x149e8c288)) (leaf 0x1d62bc5582b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e635469893)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2b9)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1646c1580)) (leaf 0x1762dc59893)) (.fork (leaf 0x1be17c2b84f) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d63346584b)) (.fork (leaf 0x108a0f) (leaf 0x121892))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023c4778e9)) (.fork (leaf 0x1822844e899) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1576a7290)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xf616c2981b) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ae34c63857)) (.fork (leaf 0x2022043c871) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61ac3184b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x176ee65ca)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xd219431825) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d639c71863)) (.fork (leaf 0x16625449883) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21d439835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 43 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 51 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 47 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14f69752c)) (leaf 0x1de2c4578ab)) (.fork (leaf 0xc21642a849) (leaf 0x5602c))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a631461883)) (.fork (leaf 0x1d21e434865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ba2744d895) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x16bed029c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd619431843) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x116a2b)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61dc39863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1e638c59873)) (.fork (leaf 0x1c62cc51883) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x15e6b5294)) (leaf 0x1622bc48831)) (.fork (leaf 0x10615d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c23646b899)) (.fork (leaf 0x11e23445883) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc2782f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1e23bc758af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1558fa)) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d432835) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 45 4 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 53 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 49 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14ce9228a)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xc21642b849) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1aa34c62895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1101bf)) (.fork (leaf 0xd219c32849) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1762744d893) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1686c929a)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1021842c851) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x15aeae292)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee35c4b857)) (.fork (leaf 0x18624c41803) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b435865) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1538f6)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3a472865)) (.fork (leaf 0x16a2744a893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21d432855) (leaf 0x12681c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1131a7) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 44 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 52 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 48 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15369f28e)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xbe1742d84b) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1b235c69857)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa334628c3)) (.fork (leaf 0xf61bc35863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d638c658ab)) (.fork (leaf 0x17a2744681d) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x150870)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c31843) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16224447889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3446784f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1616bb296)) (leaf 0x16e2d459893)) (.fork (leaf 0xfe17c2d857) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1c23646a859)) (.fork (leaf 0x15a2744688b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d236464889)) (.fork (leaf 0x1de1bc3582f) (leaf 0x120810))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1de3ac6786f)) (.fork (leaf 0x14227c4e891) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x15787e)) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1a433847) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ce31c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c234466851)) (.fork (leaf 0xee1cc33837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762b45582b) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 46 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14be9028a)) (leaf 0x1da2c4568ab)) (.fork (leaf 0xb215c2a849) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e43a869) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x63e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce19c23827) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x105145) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2744d893) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1656c3584)) (leaf 0x1e62dc59893)) (.fork (leaf 0x10aa13) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15e27c4888f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba344668cb)) (.fork (leaf 0x1021c437851) (leaf 0xced96242))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844e891) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1596ab292)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee37c6b857)) (.fork (leaf 0x12622c41803) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19e324638c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17e2844f88f) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1528f4)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xca18c22825) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1a62cc49883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 44 4 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(finish h)⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 51 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 48 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x14785e)) (leaf 0x17e2c45782f)) (.fork (leaf 0x1b21642a849) (leaf 0x6a054))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43a86d) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61b435863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x107147) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ba2844e895) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x14f8ee)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xe619431823) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d639c728e3)) (.fork (leaf 0x11218f) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61ec39853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x14b866)) (leaf 0x1822c456831)) (.fork (leaf 0xc217c2d81f) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23646b899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x15687c)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xee1bc34867) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16e2644b893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(pinD h 50 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14685c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b21642b849) (leaf 0x85))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1ec3985b) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023045f8a1)) (.fork (leaf 0xe21a432829) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1696cb29a)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xe619c32863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15e27c4780f) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3446688d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16629451883) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x15d6b3294)) (leaf 0x1622bc54831)) (.fork (leaf 0xba16c2a81d) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19224444809) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b43282d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1da394668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1548f8)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16a2744c895) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1d432835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622a452889) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 49 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1488e0)) (leaf 0x1de2fc5788f)) (.fork (leaf 0xf617c2d84b) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c4b857)) (.fork (leaf 0x2022043f879) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x173ee02a0)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1c61cc35863) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be33c6584f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x10f1a5) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1626bd296)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xbe16c2781f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2744888d) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc3382f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f899) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x18ff1862e)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xee1bc33863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 50 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1458da)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43b875) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x2bd)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce19c31827) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x164ec2582)) (leaf 0x1762dc59833)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ba3546685d)) (.fork (leaf 0x15e2444788b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d633c6588b)) (.fork (leaf 0x1021c43786d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1422744c821) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x149862)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ae34c4b857)) (.fork (leaf 0x20220438841) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x10f1c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4d88f) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1776e75cc)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1ca1b432863) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e639c718a3)) (.fork (leaf 0x16625c49883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1d439855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 44 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(start h 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 51 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(pinD h 48 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15069928c)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1b21842c855) (leaf 0x5d03a))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021f43d86d) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21a432829) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17a2744d81d) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x16ced229c)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1c61ac32863) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023846c8d1)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61cc31833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x15eeb6294)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xc217c2d857) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15623c45883) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1857032aa)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de39c71867)) (.fork (leaf 0x115195) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1a233c64851)) (.fork (leaf 0xf21dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 45 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 49 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14d69328a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1b21842c857) (leaf 0x20238460881))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1161bf)) (.fork (leaf 0x1d21a433865) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239c64869)) (.fork (leaf 0x1762744d81b) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x168eca29a)) (leaf 0x1ea2d459835)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x14a8e4)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21742d81d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13224444809) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca1d436865) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21d42a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10f1f5)) (.fork (leaf 0x1622a453889) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 44 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1546a128e)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xf61742d84b) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x10a131) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc3783f) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x19a31461845)) (.fork (leaf 0xf61bc3582b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x172ede2a0)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac31843) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d6394718a3)) (.fork (leaf 0x14224446889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x19e32c6388f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x161ebc296)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1be17c2d857) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44688b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19e334658c3)) (.fork (leaf 0xde19c2782f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844f89d) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x18bf102ae)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1a433847) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e234466851)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x112a23)) (.fork (leaf 0x1762bc558a3) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 46 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [45, 43, 111] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14c69128a)) (leaf 0x17a2c4568a5)) (.fork (leaf 0xb215c2a819) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x1021e434859) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe21a433865) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23a473869)) (.fork (leaf 0x17627c4e89b) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x165ec4586)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1021842e859) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021c436851) (leaf 0x122814))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1822844e821) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x159eac556)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee35c63857)) (.fork (leaf 0x18622c41803) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21b435865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4781f) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17aeee2a4)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xea1b434865) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13a2644a893) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d439865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 44 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 48 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x15269d28e)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x1b21e42c855) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021f42e83d) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61b43584b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17a2744a88d) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x16fed829e)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xd619c31843) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ce394718c3)) (.fork (leaf 0x12223c46889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3446788f)) (.fork (leaf 0x1e61cc31833) (leaf 0x124818))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x160eba296)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xc217c2b81f) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2444688b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac2782f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1887092ac)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xde1a433827) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de39c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc39837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762b45588b) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 46 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 50 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14ee9628c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1b21e42c857) (leaf 0x87))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3544a855)) (.fork (leaf 0xf61cc3585b) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023045c8b1)) (.fork (leaf 0xf21a432849) (leaf 0x11a804))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1422744d88d) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x14e86c)) (leaf 0x1ea2d452895)) (.fork (leaf 0xce19431823) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1101df)) (.fork (leaf 0x19e2bc4780f) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3346288d)) (.fork (leaf 0xf61dc39833) (leaf 0x123816))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1e638c698b3)) (.fork (leaf 0x15629c51883) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x15deb4294)) (leaf 0x1822c457831)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1b235c6a859)) (.fork (leaf 0x19226444809) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe21bc3582f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e27c4781f) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x181efc2a8)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a233c66891)) (.fork (leaf 0xea1942a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d22c454889) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 45 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 49 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 59 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1566a5290)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xf616c2984b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be35c69857)) (.fork (leaf 0x2022043e879) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19a32462845)) (.fork (leaf 0xf61ac3182b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1518f2)) (leaf 0x1722dc4c839)) (.fork (leaf 0xea1a432863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21d439865) (leaf 0x12589a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14c868)) (leaf 0x1e62d459893)) (.fork (leaf 0xfe17c2b84f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d6334658c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x114a27)) (.fork (leaf 0x1822844f891) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2b5)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644b889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ae35469893)) (.fork (leaf 0xee19c2b837) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 47 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x149e8c516)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e635469853)) (.fork (leaf 0x106a0b) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2bb)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xce18c23827) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22644a889) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x164ec2298)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ba3546689d)) (.fork (leaf 0x13e2444788b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d633c658c3)) (.fork (leaf 0x10a16f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844e899) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x157ea8290)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xf616c2581b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee35c69857)) (.fork (leaf 0x2022043c841) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11d80a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14227c4d897) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1776e72a2)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1ca1a432863) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a625449883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1d439865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 43 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(start h 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 51 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 47 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14fe9828c)) (leaf 0x17e2c4578a7)) (.fork (leaf 0xc21642a819) (leaf 0x5702e))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021f43d875) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c631461883)) (.fork (leaf 0x1d21a432849) (leaf 0xb5563234))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x16c6d129c)) (leaf 0x16e2cc53837)) (.fork (leaf 0xd619431823) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023846f8a1)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61cc31853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1e634c59873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x15e6b5568)) (leaf 0x1e22c457831)) (.fork (leaf 0x10815d) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1c23646b859)) (.fork (leaf 0x13623445883) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0x11f88e))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x184f022aa)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c638a7)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21dc39857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc568ab) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 45 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(prev h 49 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14ce92522)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xc21642b819) (leaf 0x2023c470881))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1141bf)) (.fork (leaf 0xd219c32829) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23a473869)) (.fork (leaf 0x1762744d88b) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1686c9590)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1021842c821) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e23c4580f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1da344668c5)) (.fork (leaf 0xf61dc3a873) (leaf 0xd159b244))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1151a1) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15b6af292)) (leaf 0x1622bc56831)) (.fork (leaf 0xc21742d855) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18628c41803) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be2844f81f) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17def42a6)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1a432845) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21d432835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x15229c52889) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 44 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(prev h 52 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 48 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x153ea028e)) (leaf 0x17e2bc5388f)) (.fork (leaf 0xf617c2e85b) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x104131) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1508f0)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619c31823) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a224447889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233c4784f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1616bb574)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xda19416825))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3382f) (leaf 0x120890))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f89d) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1578fe)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc2b837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d62b45588b) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 46 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14be9051e)) (leaf 0x1da2b4558a5)) (.fork (leaf 0xf21642b855) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0x1021e43a859) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x107145) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x165ec4298)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1021842f85d) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a23346588d)) (.fork (leaf 0x1021c437831) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227448821) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x159eac292)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be35c4b857)) (.fork (leaf 0x14622c41803) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ce324638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ca19431845) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1da39471865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1cc32835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 44 4 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 48 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1478de)) (leaf 0x1622bc4782f)) (.fork (leaf 0xf21642a819) (leaf 0x79072))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f43683d) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11b806))) (.fork (.fork (leaf 0x109147) (leaf 0x1de3ac658ab)) (.fork (leaf 0x17a2844e88d) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x16f6d729e)) (leaf 0x16e29c4b837)) (.fork (leaf 0xe61ac33863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e639c728e3)) (.fork (leaf 0x11318f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61ec39833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1606b9296)) (leaf 0x1622b448831)) (.fork (leaf 0xc217c2b84f) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23646b859)) (.fork (leaf 0x13a2444688b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1568fc)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xde1a433847) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae2644b893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1dc39857) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 54 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 50 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1468dc)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xf21642b819) (leaf 0x7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1ec3585b) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d21c434865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1422744d895) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1696cb594)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xce19431843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x19e27c4780f) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da374668c5)) (.fork (leaf 0xf61dc39863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c629451883) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15d6b3564)) (leaf 0x1822c457891)) (.fork (leaf 0xfa1742d81d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b235c6a899)) (.fork (leaf 0x15226444809) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ce33c63847)) (.fork (leaf 0xe21bc3584f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1816fb2a8)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1aa2744c895) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1d42a835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22a452889) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 49 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 59 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x155ea4290)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xf617c2d81b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be35c698c7)) (.fork (leaf 0x2022043f841) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x151872)) (leaf 0x1722dc54839)) (.fork (leaf 0xda1a432863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1a228448889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1626bd578)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2b44888d) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844f899) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2b3)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde19c31847) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422644b889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x128820))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d62ec578ab) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 47 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 50 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(start h 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14b68f28a)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xc21642b855) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43b869) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2bf)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x102145) (leaf 0x1d239c728a9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x117e2844e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1656c3298)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xfe17c2781f) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3746689d)) (.fork (leaf 0x19e2444788b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d633c6584b)) (.fork (leaf 0x1021c437869) (leaf 0xce595242))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844e891) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1498e2)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x19222424809))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c63857)) (.fork (leaf 0x20220430841) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1151c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17e2844f897) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x152874)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xea19431845) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1d439835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 44 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(start h 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 51 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 48 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x150e9a28c)) (leaf 0x1de2fc588af)) (.fork (leaf 0xf21642a849) (leaf 0x6704e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021f43d85d) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61bc3686b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3ac718cb)) (.fork (leaf 0x17a2844e895) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x14f86e)) (leaf 0x17e2dc53837)) (.fork (leaf 0xe619431843) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11018f) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61ec39863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x15eeb656a)) (leaf 0x1622b454831)) (.fork (leaf 0xc217c2d84f) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235c64859)) (.fork (leaf 0x19626c45883) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3382f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1de3ac738af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x185703604)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xde1a433863) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1a233c48851)) (.fork (leaf 0xf21dc2b837) (leaf 0x12789e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 45 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(prev h 49 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14d693524)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xf21642b849) (leaf 0x5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023045f8b1)) (.fork (leaf 0xe21a433829) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1d239c54869)) (.fork (leaf 0x17627c4d893) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x168eca592)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xd619c32863) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da374688cd)) (.fork (leaf 0xf61d439863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x15629451883) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15ceb2294)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xfa1742d855) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15224444809) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b43282d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x154878)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca1b432845) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea39452865)) (.fork (leaf 0x1aa25449815) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1161f5)) (.fork (leaf 0x1d22a453889) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 44 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 49 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x148860)) (leaf 0x15e29c4782f)) (.fork (leaf 0xf61742d81b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3646b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1d632c5586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1736df2a0)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac31823) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e6394718c3)) (.fork (leaf 0x16224446889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e32c6384f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x161ebc576)) (leaf 0x1762d459893)) (.fork (leaf 0xfe17c2d84f) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744888d) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d633c668cb)) (.fork (leaf 0x1de1bc3384f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c4e821) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x18c7112ae)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1a433827) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc33857) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14c691520)) (leaf 0x17a2b45288d)) (.fork (leaf 0x1b21642b855) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1111d3)) (.fork (leaf 0x1021e434839) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf21a433865) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d81b) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14d86a)) (leaf 0x1722d459835)) (.fork (leaf 0x1021842e821) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1c237c6789f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c434851) (leaf 0x122894))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1c22844e821) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15a6ad292)) (leaf 0x1622bc56891)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ae31c4b857)) (.fork (leaf 0x14624c41803) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21b43582d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x153876)) (leaf 0x1762cc5589b)) (.fork (leaf 0xda1a432845) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1aa2644a893) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xea1cc2a835) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1111a7) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 44 5 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 48 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x152e9e28e)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x1b21642a819) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235c698c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17a2744a81d) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1706d929e)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c31823) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ce394718a3)) (.fork (leaf 0x14224447889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de3446788f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x160eba572)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2444688b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d234464889)) (.fork (leaf 0x1de1bc3584f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1de3ac678af)) (.fork (leaf 0x14227c4e899) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x188f0a2ac)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1c234466891)) (.fork (leaf 0xee1cc33857) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 46 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 54 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 50 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14f69728c)) (leaf 0x1622bc558a7)) (.fork (leaf 0x1b21642b819) (leaf 0x4f01e))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x102a03) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432829) (leaf 0xb4561234))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de3b47586b)) (.fork (leaf 0x17a2744d895) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x14e8ec)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xe61ac32863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1141df)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0x123896))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1e638c69873)) (.fork (leaf 0x16629c51883) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x15deb4566)) (leaf 0x1e22c457891)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1922a444809) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1111c7)) (.fork (leaf 0xe21bc3382f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x15587a)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1a233c66851)) (.fork (leaf 0x1ea1d432855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 45 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 49 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x156ea6290)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xb614c2581b) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ae34c63897)) (.fork (leaf 0x2022043e841) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ec35863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x176ee62a2)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd219431845) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1d639c718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21d439855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14c8e8)) (leaf 0x1762dc598a3)) (.fork (leaf 0xbe15c2781f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2744680d) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d63346588b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x121812))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c4778ed)) (.fork (leaf 0x1c22844f891) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2b7)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee19c31827) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422644a889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x110a1f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 47 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x309a1e5c2330c210f2623c8c26878b30843f743bd92ea0ed649889a0876710342048210873f07f4611439d939a33dc4e8438f95862b140fb437b93ba275c109436b893216ea1adca5706b50d9e1d783b103e10cf619e8a2506b7296c1094359827604f410843538be616ba1a2c9f913fa07da1a0c3ad075607c219fc9cf184d0cf66148a21039e289219dc3a1073e07c219cd0f922110a1e1438f34866f0a1c7994335850e3cc2199c2871e5d0cc61438f2c84930924724432f8492391a196c2491c890ca61248e42864f0924720424d849a38ea192c24d1c710c8e1268e36863b093471a4317849a38ca128c2511c390c461288e1a8613094470c430784a2385a17bc2511c290bd60058e0c85e709d46db42f184ea36d2177c2751b650bb613a8db085d709546ca426984d23612173c2691b0509ae1358d76850709ac6ba424f9ace0a0c1278d5885cb0a0c6aa42e3983a257216ecc1d0d450b6e60d8324814b305c05242d597ce0b3e4ac8af2859b307c05d847f02590b2e1d381f0856f0c841b742b18efa1dfc61b407d80fa07c2157c131183d0ab67a48f4b0513256c1918c26850f3ca40008f2a84f707e4611402b983e04b4015813284df2d9c5b28c2300b6309a12ccac7159207da12bcd8d1b1e028e37080a318510946708821b1c2509367178e3103231f2c0c88c228497387c63a8e20849338f41148e3e84831c5461241219bfa37ec6368dd0823b379408e8de68017002c6fb8de51bce0674005827104ea37dc0908da71b6e3724005827504aa37dc0908df91bba377c6e88dc51b6a0a1c6d2419d9b7631ac6de41219bce37946ce8c5f1b3d002e144812104ea36e41388dab04de366c1348d8b033a0924125824d04a209040059107220a346a005c00b1a5109061208d3684a3095c6a0424d84a2353a125c24d1abd09261248d6e833b09646be412184ea09c412a826904d637346e78dbb1b7a36dc6d38da91b3a367c6cb8d851aee0484127824b1aae35646a98d47033a3512090cd671ac2358c090827a851309d413882551bc2378c6e882851b9236dc6d482879b2a363462b8d8e850b37446dd8c671b790a0e1418d43042e3512141c24b1a8d09ee3aa8c1e84eb36b410f8dae84e309541378d9884ab09c413a8255049e092c6b48d6b1ac6355c6ac8d531a8e066c6a2427584d635e2138c2691b0d09be137826b04b235ea137c2691b1109ae6b880031ae509a66bf82191b01096612482551ad9092612682491ab90936128824d1a99094612b82511a7d095e12b8259220a440c68c42598016349a12bc2411a690956124824f1ab5092612682491a950936128824d1a79094612882552206440468b425580163492128c2411a65093e124824b1a91092612682491a750936126824f220243fc68a424f8016348a126c2411a61092e1248d390496093487e90fb1a2109360058d1e8497090469642498492092c87f90fd1a25092e0058d20849334bc120cc1b1a55002e60b8d1c80130024660800a846b002465f800a8467002465e800a8463002465d800a845f0024658800a800f0024649800a800b00146238006845300146228006843f001462180068007001462080068003000461f80028437000461e80028433000461d8002842f000461c80028427307460c8c328423306c60b8c3083ef306460e8c2e83e3305c60d8c2c83db301400541eb97ee002a0f4cb850015078e4b8800683c325bc00341df92da001a0e7c96b000d07264b18006838f24ac00141c5924a000a0e1c919001507063eb8006837f1f4c00341bd8e06001a0ddc701000d06de37f8006836b1bec00341a98df2001a0d3c6b9000d0696359800683471abc00341a18d5a001a0cfc665000506763318002833719840014199800e197c0024197800e19740024195800e196c0024193800e19640024181800e195c002416d800e195400241678006194c00041658006194400041638006193c000416180061934000415f80061924000415d80121904005415b801218f40054155801218ec0054151801218e400541458c660022095c631001104a63168008824b189c004411f8c1e002208ac60d0011044e2c580088223162400441098b0e0022081c585001103fe249800881f7124400440f9891e0022079c33f000903be19e800481cb0cec00240d786720012068c3370009033e19a8004819b0ccc00240cb86620012064c32f0009031e1968004818b0bdc00040c385ea0002060c2f3000102fe177800081570bac00040a785ce0022049c1a90009022e0d3800481130694002408783420012042c19d0009020e0cd800480ff0664002407d82ce000203dc163000101e60b0800080ef057c000407581a20012039c0cf000901c6066800480df032c002406d81920012035c0c7000901a6062800480cf030c002406581820012031c0bf000901460448000808f0214000404581060002021c07f0009010603e8004807f01ec002403d80f2001201bc077000900ce03a8004805f01cc002402d80e20012015c06f000900a60368004804f00bc000402580560002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0xc20ffc1ff1845193e11481aa83f707ec61141dd83ba3082326c1d718410206001808083a7074c610464b83b230820edc1db18410ba600382e886e30dc46134649846a300a1bcc379184d0dbe1b78c268c8f0024606412f825e307a096c12d183d19163b38c1e8c87086436546378ed6307a318c761183d0c263b48c1e85df1d8c60f426b8eca307a0cec0090c6d036e18480db1c0a04846fd8dfd1c0e1ddc6f38deb1baa09ac6dd82411b79036e31882ef1bce37940ce82ef1bca18c406d826b1bae36fc17685d704ae0b9c141860b05ca35446258d52833b37446ea819d04d5036e6dd80db1b7919066128ce511ad07560ea8c208c7f038c07081f08c7b239436f873a8c77308c0c182070405029605180a48c73307c16b8055025918d674088531d050f6e1c683b307b504ce0998c1e86e7309c1b7837306260104108460b8c163592177c2ef1bdd17362e690cc8c671734865463185de37c212bc2571b21175e2eb8da08c5b02ec315c2d7052918a68538b692151189e0bc809304c507e610c839b03f1189610f86dd14f61c1a311ced111723b4a310cfef14ba3fc230fc02b0421184678782551e19183e76f8ee11da23b4c7628c911d7918367ce89df1f3d171e2228c65089d0e2e02e869b183d0dd61bd85c7042508061008c2285eb2ef45db8c3685e30e3422542eb94b2295461b42e185460a72142c45308ce113a13ac56d0362152a138c7eb0fe607da12acc2504aa0b844838c2284ab242c60f425180720752126c375184d092e401880503ed092628783e2826f307c1578c5d026d047620584071869046e7ce838b1f3d002e125860d049209341348e2d04a20bc4175800b04aa09c413a8e0d1bf6383c6dd8285023636f46fe871b1b1d046e6ca8da9023a36f46dd8dfd1bf636746cf811b0e86307a08ecdb71b4a36d46e58ddd023a37ca175c2eb1b8a0bd40908dd885e30bd409082f11bba37d40058e0e8c1b17dc72b424b9cd639a43068e590496396a306c2691c520c9419783118bee3952134c3110c1a0bbc6fa826905e2377a306ce0b05de37bc6f28de71c1237f46378dfa85df09a46ed8dd9050a09ae1278dc084d3093c1758dc6849f0bbc306860f04d209ac305824e8c1f095c6c9460d8bae368a305c60d0c16307c6b0869b1ac51836613860d0c16307c6b186991ac118366118d6300c23582305cd6100ba358a304cf1b000e3c72303cf57000a3d62302cf650c0a3d941a58f668c0b309c4bd8f668c07180c60f902b090a40a2301d029090240aa2ffd09d16a6427a2e6d0c90b9a431a2fcd0e9046a43aa179d0f1001243ca178c2eb1b960bcc2eb82711b4d0bae17885f904ae0baa2fcc5d71b4917de7258c25100d177e611820b009e0e7a2ebcd9d017a367a2eacdfb1bfa1e2c3c2821283fb3e5c7d58fad1f3a3e7c7c88ca31f0d07e604c808c80ff308c0fc807f03f9174610f82108b8f24e44d4451ba0fa146c83f45c194021b4c36545938e8e1cea2c8c191017a22ac14a458f985216346818a268b1b287c61441878bfa061c2c5c0830a7702cc1084187830e14ea165c3a305951626031806704bd161e03a806f04bd16166738b428aef0fe406583fe8ae32acc55a81f68adf1fc46124545983e1d942a285698ee2084a2b2c237047207c22b1c8ed059230822afcc5904c515766108175040e076a2adc2a502ea09922a8c5d5055209822a7c2390119017e06c8c1e80bb017c02e8c228a9b144428982108a9312dc25a81f08a8f27b44fb82128a8b307c3b281b50ec1150e5108c288a7b172424f85ba8a770a9414e4083852a0a6c0418535854e0842299c7870f1230da298cb0716062c0458282130f021e0c61b452fa0fa2c2483f452d94ea29ec1094111800608ac08880808a57097c62982628a4f05dc1f1443f872210fa02fc05f0d3a309a214c5f30851148636987368a33308c61384910ada10bc1b781f9019201fc1084035806a308461287ee8a2f433c30090d08a2b0dec109892f134d140e61288ff1106235a27fcc7903fd13ee38688d688bf253c22f8b0b161e30da27ccabf157a07da27ac373184d13ce7438e9c89e33b441558ed289d71dcc3ba848a89cf332c3b54135826a307a1eec49f07b911de24c847689cb174c13144d38a4230d2267cc23040631ec1cf44cd95ee33dc57d4231a16208c485944c9893e16e2263cfef081e3fc225ed07d20fe2c5458b82128973084c49c8a28895f0e442d944ad872216d2098cc1f18b604c2224c449194e1112255cfc11fad129681b822f2071123e869848e8947172c2d944a1874a1112249c49f0b611246613856d06e50fc61f890dc891f0fc486d41cf839e30a2246cb03160230da240ca990902309a245cbe117b230da23bc5c90b7111d62dc8c8b0b5d11ae61087ee88c72fa43e18af288c32f844848c0c88bf2bd46878af888bb11bc61344418e121b2a21fc5c90b6510f62e78431847616d20e7c3d5192a0f5a0dec1bd039d10be611856d073d10ae83e851520fd10a611d85ba87e7268467d899e87e3435c11990d887df223444581f687d7281c1f543ed8fde309216acabb05a90fae50281f68407080c61143e993b2276c61b43e792ea254c4e443e389be325427043dd84760f720e7c1cf04250f8661389cb19f627221efc38d08990cf619e8c2887bb172c2db437786ee) (ReplayFast.packedGroup 6 0x118203bc3a70aca07c403b825c8ac7158c32f476b854a060c3a14769817a02ec31847678fda1fa40fb4765893a126c0f8476383e215943b0453382de062c0b443a7874e0374299476182de06b40b4475f854e02cc14c47558db61dbc39d474b960a2c1c109456f836230842b7474584aa197a3a1c29d18c20a7a27fcc2309fe0e7a397c2d305b230d2396cc290e3e1c2404e81ce8e5700e406f81af00611ca60bb81da8e4f091c12281f08e4b172c11f85b08e470bfc17c472191f6237c32f471f840e082c1d9471d83e205c425482450e3706240b44715896612c40f8470b83a631fc0ea4709840e082c108470789521c162e485ba8a6702e404a85328e070b2428147018e2e190a1a7c34f06a207c20e3cab712a619920e2c1c7038a2bca191cffd1ffe131c7f18fc51f9d0bb634686af1dba1a541438eef05da181435a8ec906463df434b86bb1dbe18247d486a309563bcc7de8fd1060e0ca47bf8f951f563efc7e986c11fd21b1c7fe86c920221b3c19a860320a20fc4830832520ea0bcc843848f0bae1a6a37fd05920e51bf682c906c8667412c80f83328df73fd480446f986623f92373cfcb1fc91b967e58fde8d473e8c7dc42ad855a3e3234bcf771f1918267bb8f928647182419146058c12181234aced71dd51a4e76b8ef08d1f17e4760468d9d5a3b02344cead1d8d17de2fb8e9c85ef0bdc73c46879cbe39e2342c2f71ce51a0e72f8e728d0319ec34b900a8cf719dc34a8ff68cef0cc43498fe086630cc43478fcc86630c743468fba863b0b9c3448fa485cf0ab43438f8e855b0ab4173831d06623cfa156c2ad1ef10b9e33b82e70d0a3c0a33bc60b0d063bb2305c5ff0d023b622ffc5f90cf63b0a2fcc5f90cee3aba2fcc5f70c163a7a2fbc3270bee3a22193c2f7064e39d217bc31705ee3982220ca070da2086443e86f3088117365fa8a0e8b032fd44af448997ea1f3a195c48906550c2e2c0830a849f093c3514283849e37ac14185ff1c050c5e12783170bf237b2118c2310b991a76118869c8c07180c34e46e3a0f64232370d07921191b5e83d908a8d9f41e484546cba0a6419a364d05320c91b1e80a83368d8b3fb480146c39fd6400a360cfed20011afe7f590008d7b3f047ec46bb9f323eba35ccf9b1f5d1ade7cd8fb08d6b0cb47c142879dee0a1a359cef9050d1ac67678ee28d5f3b3477146ad9d9e3b92355cea51d711a9e7538eba8017002c74a46a580163a4a351cdeb062d093e351824f1b851a8e6df8dd685e74384179432fa1be0bca192d0e121c90c4686f90e481b7036c73e42e581b639ea005c0db001639fa134c2e51cc5036e3518311065e0c9406d82691c551a8e1728e668d430b9473242f3a1c60bca1f8d0d507e1173686285cc8d3b430c2e64633a18218ca34dd0bf0c6508c684d82308c07426411845d7a12a175a242d09109090cde8138336866b409419a44a5a04612943019030894b129481f46979fe61a567ee86939f921a3e7db868d9f421a267c58687855a3dd2196cf4706590ca67a2832886473d0c19146079e820c8a302cf3d06390ab619886050c0e3cec1568f4c8c0f181c7ad46058c0a3da2143cf0b050d0c1e784830685db3c1c17646119e0a0bb2304cf0105cd0cc634283310c123bfc3088f108c13182478f46859dd21a0e76a86819d7e19ee75586779d36182e74285f79ce20c9e17b8e5c862f380414142f78bfe17dc19383171c4637fc17b45f78bee393a2ffcde90bf336fc6e942579aa6095a19ccd5104ad0bce19c82f30bf243ba179c2f321ed0ce619c85ff0bf243b22ffc2f321e908c611890af0bfe4292118c2312171175e2eb90ad0bfe428a2ebc231216d121624290ab0bfe4282242c23121690cde19b860320690cde2529042866b0cd43019032866b129482043338666180c8174333894a40f2196c32d06660ab47aa43338c0e3d8a196c6051ee10ca6194832d055a3d4a196c6071ec10ca63028f6e86470c8c19482ad1ea10ca63038f5e864718147b6431d863a0c8c1568f4e8647181c7ae431d8c0a3daa143c287063a184478c431d8c123c9a183c337060e184478b43078c123c92176c33505da184478a42ed8c123c8a173c33305ce184478942e78c123c82172c2e5065a036c713832285cb17dc729428385060ca418e83071c490a0e2fb8e5084af0bb42eb825705ce0a0c172860a890312042428c1e879326044bb83c9088913ee12a84fa8a9f086405a854e8ceb086436786ca846b086436b86ca81ab08d4601408d8432035405a808c8b8308642e0455f84321c242e0455b854a05d42af855a899317242644671843202e404645338432153a293c5130a4d14c65808b030a6614c2337c219012e0e4c04645218e221482230c2190881002600484608cdb0954487466b87fe326c2004669880631741fe41d98e72334439f41ab8452144c0c2820702ee06aa0ebcc2103ae31c40ec46678b6e32b42d94131826204d2069c21f01a5001e003891e87a30f446144665800224b2331c23317f919864e48c268c5f08d4317465f91ae309232ec21f0e0d196e5138c288cb3064460e87cc85f3000417c465780061afa32ac22f154d0e761ce8c268ca7274c6134651939a309a0b4c21b02d10f4e1e98c2887ab0f5461443d987b230a224ac22f09290f5e1eb8c28842f08640464031842e))) (q (ReplayFast.packedGroup 6 0x8341cf48f193163e7a476cc250cbe190412a88ff1846307c02d812e91d701c412f45b78b6232ac2db48e7984a23dc470865e91c725dc5a98b42859f2d9416746dd868a1b721a5c34b12f6309a46ec0e50421236e12e806d04c523667628eda8f53175c42b87a891af421c2eb41fd83fa20b229ac2a50a6923562f8823b0ccd14f61c885f30a79234e3a58afa90d3309c1268c9709e9134e83e907f0a36134a115c38f10d1089e113822b1869234605b821690fb148c1088b1510f9233e7fe9087202241d419a88cb90ae4182460c0bb113922f62b6827a9177239c5ab86489173045c087825c916f028c12f48b398520c0444c48b1825a318c09748af9106227e5f58bb08cd30a24334489d87fe325c1fe489b88060c4c108489998520f6462a83d28f97255c3e5451981760ffa021cc230a32309c61180530ada13d4021842e912f239436f8736911f21e45e18bb09117220c5f48bb0910f000c20c821082d705ac152852a90fb000c109487b92ae199214cc29d18b60a620ffcc2303fe31341004871858a097228cc05b0a3100de01b802903fd21be16b827a90d72aac434cbe71761218e5558862807f00fc019864a90cf190432f8255040505f60be864a90cb02ec09742af855e0194096413b827600ac2bb821090c72f9c1f58bb090c31fec611413b983e04ec0588132845b2a0c5448c29071a113a112ce811d060894116821090bf11fc42ec0bb07f115a63b78568828309740438260827f04fc0a08c348cdf03cc1084493817219ba1c5c5c909250186030838b184d02b62e580ac903b173c1e848198452084a3fbca7f150e30da3dacc2917861fda363c303103a1992134c3391cde308c6108e5b0fae09a473b8e8a8c53206436343338f6a206419944858c521212252c81909491a8619c86a08c0b1e9430246078f4a181a194c7a506511ad63d286b485cb0ce4172485b867209a217bc25706720bda06dc33901b50cc612b87a506720cc47ef42e786721e9412b82e6855b095c19c87a505591a3e19c82570d1d17fe19c82570bfd19de12b87a5067219da18ec25706721e9418e8fb88d0b095c19c86848c17095c19c860b1dd517de19c82570bed0c9e19c8257064d0c5e19c8257062d048619c825702410bb63da87a50c52206417645f98672095c2fc8ec68d57002c35546a780161a9a37cc3390f4a095c37c46038c52180a118c62904611a76314869c8baf18a42eb46cb8f6a1b2a364c7b50d910cd640c8334866f206480b833690b31ed482748578f6a414242ac7110e2607da429ca870c910c0e4a0830318512146388871304b106360c68168909f08442a6830109b921360ea803703b5212e0c7829c909330a40fb88431262150a423c4f11dbd21164aa87b8908727fc50081f69083307c06c8132883730a41c683b3039d104e209841b18690bc622c82f0886317cc218483d985211640e748399bfa1ddc6fd470f9b761c3c6de424f98523f1c263824e906f17f40c782969067095c19c832709e617dc31a8e6e905f026c1538264905b3e247d688299f22209e7b98f7a87bf11641ef48259f523dcc34b48238c5241dc14186e30d3a175c410c3f10d36123c40b481f96ca2bcc4aa824a903b25d44bc81f6902b11bc1c683f88d4b2d2c5a1400b86721a9440e8e6d10362054005481d85ca002a40dc7d71cb11ed68228ac1208d0ce670f817d1c41095e12b867f06711e963d287b51851206680d8a892031205e87382f2902b09a406d465b8cb630a2409c17b03a901360268035006111de2f7847690233e247c84729840e1ca2407c7d90ef20842406cbe915762ec22bcc5790ace2d0a405c32108de100a404c645034618c2403c0a30dbe0f5a3ffcccf0e711fe63b98775186d1fde61489410dbe150a3f9c0a30dbe073a3f8cc1f04261a2c2a247ed983e1dbc3768644809700d402580308a97159c2a547cf96961f3a3f5c6f108c103565a780d48fd30bfc3f3c31b05f1171e23785c68fcb09ec03c834e8fc3022c10847df87020842056c5f10b75023e056808e8fbb02f414a4283a10e4224215906920e10876740821d1d05093e7e78fe31ff10486127812105051f6e7bd8f908fb330a404e840d039d1f5e740820f1d051f567f7841f1fe11f4e61082110e1200ec3bd47a78f4e309a3e8cc1f017604b2182cc291282305c18247cf96a22d4c3dd8c208f9b3aa475847cb8512100a3e2c17b04b91f062e585ba8f7f2b1c3dc452d9fde14b47f847bd9326150a3ddc17b09c11ee649886648f6f0d241a181f08ca3309c3288cf5067d1ed679b83031e711e9679b89411e71143e28787a48f630d6409c47af9fa61eb67f38ffc811f023c10b47ab80b21caa3d4d06120ea421a3d3c95916ca194a3d2c50d18691e8e4d18cf113491b7636a864289731b44321426b8c6e334c135435b969624fc0d3c9a1034e26a219ecc29067a0d6c36e84b88f4319e43b8873c8cb70d6c10989390cb51e7e60f876f0dde191213ac55304e91e76614893f17a2150a3cdc67d16b226823ccc6f30c851e5e541867d0dbe23c439b47958c5a1e343c7c19115e51e362fe818f0c591e263b786d90e75037e06e80df03e11e1e14c8c7905351e0e1238245069d1e065af877f96922d0a3bec1eb186d1dee610864d18e607723bccc29060210241ec476d8be610f22c9c6d30b26) (q (ReplayFast.packedGroup 6 0x292450a88570df10fc628b83f0891f145c2474a9d87523ef254dca491d452a665248ea0950b0ea47df4a81857e08240ed4a7d950619fc39b479d95061e7253cc7490e9e1982273c4e70c8929de27c87c715e529d66138a930d221982024c95915f900c602480308b7316e464685b094e71c342b48740888f111c634844e94e302bc09747c997e21f22537c2410cbd29b64e08c1e94d305ec2e584da904311cc250479f983e1c34549879f0fe10c7652483a9142a0b9c351890506391a7628b869d1041299e01e8033092919365a9864c94cb1a4c3034a618a9a142a52fc1850a1526be0b989ae91bb01cc02088dc88fb11f40ce4a5d95621a9252cc17b135d24167c389051f111a9e5248ea30d4d183e765860e94af095432f42bd8e76331439f42b9857a0ae41084a558696090422284730e1a307a400c8010366308a526c1710e35292674b823d1d31211e75e8ec9108d22161d285f30b5d16de44285b693d70e9c49045af93d616ba51fc14f025d28ee7fc89d093db17cc4f64a3988e6307a51ac8cb20e928c624f87438be610fa132c55b04c9024e34a8604810b0214049874284cb14d4108809f04c928be2008c610805236675484f11d622362516c5cb04c528a60bd882e944f127c2e587ba905f0b144174a25889a32842254a2382ee192a510c47901b2113250fc5f30c592876613856d068e0dba50cca15183e379441c8326942f14d414f4317862e28566dd82411b7926ae7598ec5135512b62f984ac94231fa47ca4a0f98522a0c36f858c8f5324a43d447bb8aa61eea504c4591407036422549f792fa25fc0fb496782f6259a4fac0a304b910f62f983910b9e16cc65b843c93e707c44f7c0b907f127b624f861d074a1f024f5ccb50b6927a643a887703ed22164428c24862f0c5c09088391bcd279e57c8cf915f5206620c8a75103121762fe885c93cb0c842fe885e8c833094472864093c7309443c864093c3181c76d8eee93a7022410849d1922e41724e7c3f9194a0fea4e6c24f122d01be1e8806f07b1181e42b8606865b215c196460590ae1812183c857060d1ace42b86b2850f215c14342e790ae0b9a156c85705590c7642b831c85db215c17649cb8bba05ec26c8cb309b52726238811c90332064108430f861e0be24e1cabb16ca2d0a4e0c0e300aa00c22dfc5bf0b8a257a4ddc5c50c5d26de0c7850a80d3100c03483f883fb3e5c0fe49b582f2144c27048179f9e3fa436286290d9e180c1f88817091e1a6c2eb908720ea232c49489b39ffa0c8c3108fda8f9b3b7c30786230f9926be2ee825c935b2d4c5658ac109b517d62fa85f115e926ae2788eda933f13bc83446fda106421429790550df925e683e907f162e25e23efcf9d1f3e046c3ef486b977e21aa4c8c2a504c5263e131825f0592028c39b498d85520a8c61a498b8dd619d24c3cf9d0a8e3e7a439cc270aea016c1b7480d90e620324c2c575184d260605d847307f1215e77e82c91df5036e42b80db12f639da06dc0db1d1d25ee7408e831cde321c73643a99f6a0ea47d94979a0fa21f483f457d8afa25ce5b28c2692e3309c189840301ca0dda4b7c30109b125b63868c1e92d7277c1c08c2692d330943fd496781420b1412e89659912096a4b1c02903b91c6606380cb07ad1c5e38b871903ed2586613805b08f20dba4afc20d041230d24aecab107de2ec24adc6d30c8525361088535013e243e48789111236034a4a5cb4319c500ae60f84730055252672d868718423a2c74687d71cda1a0a224c4790f6e11224a3cbef0c8d01867fc8ffb0c423f6c372405d80c2017460f494581461cfa3e4c7c916ce2bca4a1c26f04f52506050825c91eb1b6c3b7873c90b3098c62c82648d6330a41eb8c5907b116de2e585b68d5b1ac43568ed11da63b246488ebc8efb1ce40db873683db07b43be470f801e0054165831908de0fe2365cc1f1bca1c3c09046c99f3a27d47cf461f983e0b2c23985770c3d0cde19b86ca8c230cdc36446078c22181a172c2e51d1d215e06d8e908d97215c365468190ae418a252c4a51fea403a196c3330f4a095c19c868086530ca43d2832d1f0921161948f808fd30ca47bf44a5894a216219ad013066915f65b3857d18450b2616488f518411b760b186dc8d8f059c56386c6872f0d0c1cb87e88e531ca461043b792ea211205fc0bf01560edc20147bf92fa1efa2f0c30315a605ec2f084da8e431c8461241c7940a071a36ac8770daa1c02299c1ad0a6521f6292887c8d0f1a84343493d871a202a49dc93f1696268249cc2f903e124de2a485b0926b01641b7492d8cf2269a495c25b02f63082494d0110669249e5608abb0b61249602c8030913f27ec44f4923960a254457b489f84b22f0c439889e9243129c25481f08e0f1c14383891f894e07c2228c47908a11e6e49f879a826b307c0998c4d026918a631486c8923b0e141c48c348d330c9c2fb84f30fae39b2030c0610d32308a48dc06300ce098248ccff9122f216480684a49227007c00b8535015e1e1a0a4c1490eee307a488c06f00ea0982487c06b00e20982486c73b19861cf243fc88110fe07da485cdfd1bf6052441c8c1e91d701ac47543899f3a0e247cf43859f3e3e741c289078c1a309a482cf9d19463e7a1c4c9df0712309a37dc6fb0665240e60f847f00b604d247ccc350ac2) (ReplayFast.packedGroup 6 0x12a42538c1f0e1a15f42f98c27075215ec2b08c5108de172c1d28c2102f612842c18c25167200d4613846f09423b9c1d2844f0be63144610857d0af615842e5817b200a08ec5a4880101fe156409480228b072d0c5a984d9047610c44008a8100460b1c3a380fb15c61efa222c46f074a129c254863f088a0d843db80b707f10ea62e583a5085211bc572834b09420e9452a897d0b9630840bd84a70952131411d843110021d1c011437595060dd2011c24103aa0ea412e8023008a24822bfc8811491147e16482bc887725dc56a432b846e0b6e0c4862c84c32b7483f410984be31c4130408589e63aca01ac12b16723094610857d074a184c11d85f309462004337897715a6238c572824b14d208643f58597094e05ec4908a8109b2042401a843b08721194025898d0a3e30d201ac1090afa0e942f9823b09462b4c12587eb0da6200c42a8c211002021408486d3043217cc1d28c2118a20da401a8069080602f4079895b0e12231453e81d6810b15fc2c1832b05b602f4059895b118a29f40eb820b03ce1c2406680848cdf396c42d80db0d4e2a6c6e8831712922a6475b86ad1dce0a1c6108b390fae30941d2823b0be6128c3fd8e6f0d0613cc759860f1de60c1c194857d100213c4309812b200a41a47ed908f184e3e242378c510ac205ec2e58b491d7a26ac7778607108a3e5435b882d150a1af407f8ae5168a2d0c82a85a716a63dcc85e8a8109b23dec07d8f911f3a3e9c54e8fd515e23f9c83f86c506462c5c29286291252221c465882320ba245c34c8ff90d463f8c34b8fcf0c0a3f1434a811d11822bfa16dc57707f20a2416d40ff9cb6216c06d86a71536374418b894915323adc356828718421f5c1d2823b0be61fec737868309e63acc3078ef3060e0ca475e89ab1dde181c4228f891f2a1adc4168a850d7a172c613846f100a200c40084f1150641a4847834b12fa27dc4b8885504321b4c01a80bd016602ec4ad8709183e2bfc46283ef0f421a5453e8755217a16cc30281d7097a1fc42628a9d0cdd00d623785f304760e943c38b4107fe1c3c4c6820b070603fc04080350e392d26402880310021fec3f589f703ee2b945a189310cca2d4c14487cb09b20fe403480f305160a3c384820295d3307c23984a7095218fc5744b458d4a2d0c5a984da96831e1c59fc5770a691fae38886d311021fac4ad8c1f115a22ac4c08b3d85122bca59dcc1f1bca20e42fc4b39984a308c3fd4b3789e61a324f8c38d121b0ecc29d46c99f3a3e7c36489f1186d20667f78ff10faa2062376c6ed12192cce2428b318c66123a3e0c5f30f8119be82a8af0810b0214337481994f62062596c68d01252ca6081811303b50e067ce83811f3d2c9e3f88a9c942b2efc50a408b811619ba591cc250ff52bbe46590bd15dd2bc67ed8fd515e1024605c80910aee14d402282668a77100c1ff83130a752c865df8bb0963f3bbc303466f880601a43374091817219c42bb809104212c3e18c83f8961714d41334aff9ba2307c6f288390d1d2bc67f386c5064618a449486cf11962bbe83a8aeda10e2bae2eb869c95d3307c4908115817618e207dc3570806045407d4ae7847e090c2d28a6d03e1128e5608abb094500f6610820b007a075a28fc7870a3a147c29d4a6d86320be207dc0fb18691d1e164880504960fbc10c86d30b82158c0f88a7d057a1d1c53641158bc6045420143a991ca0ea2572caa90d492b8e14483768f8324843e04ae181c202dc0964adf96a629a256ec5230a4a084256dcc2102f615f4560824b11c60864440895b124202f402a812d04aa079c2b181da86eb0dec1ba4ad78cf2268a56acaa916ca1a9234ccfd11fc6018434c8ff895a72af41db4abf927e2d2c55f4a4d848a2932406cbc310192b3e05d88b0959b2ae43724acb979e2f2461b42c185820ba2563c1f7158b1bcc36a488f95762f9c4474abf8f662b6255cc6970d452ade498887a956b30943f7458b8ed6162a559c0af04212abe0b9816886a70e941a94aa7927e1632551c88115452a960f9812c810715dc04147c992b21f22551c6f512b51e7636f879c953f19fc4d0ca83127e2682380c6d30de61c0254ac7d5042221ae7f784191fe1205e11f8816904b27ec43547f19f123df47c888248c8f2a54323419383261fc253bc21f0e11221e7f78ff10faa221c2964a498da61faa50ac93f0a8524360cb81950ad218dc66587ec85733b4415c8ed290af334c31b48498e962bf4266894f0f86084a40bc16f02d11e8e5f882ce86eb1e8c33c83748f4b2a0c4244797921a1cf433f81d4806300d401846fd94ee07da329cc27067e332c32942578df6095c34cc4c71f8919ee83490710df916f634d848e8a2f16f42e18c3487531b7c3cb8a7d03a90ab65248a151ba2307c6f2883905590ce628b88168667292450a8698865b0ea450a8a490659095e1d48a151492215c19987a504ae0ce433d90089047145c41148339492285441946a387521a8a35ec3a90d7912ae1d484aa85ef285417b433187522854524885706610b9e50a8a4905cd1a3e50a8a490d1d17fe50a8a490bfd19de1d48a49142a215c33b4685942a1a12305ca151492182a2fbca15149217da193ca15064d048650a812085db145c1d482ec89e7292427945f9949228542fc46ab94921aaa005ca4900163a9475d46f98752)))) (q (q (ReplayFast.packedGroup 6 0x27a410c84b9158a02f460f89f316f90a767fc89170d0241d441186e320ba0a7482a430d9ba21b9c7e285f3087e24844e08c1f1bca20e437c42f98b9630840bd823b0da608644ad8701017a307c23c82d7025a18ec09780e316be248438d88eb03e20be418682110e1200cc0a7851f0ef52e067b98ab896ff2a0c47286df0c7a29f44bf897d13d223941a587fb1002092c10c84b9158a02f460f8b7d8e8a11e44e0863b025e29c45af8921029e249c10881f116f70c3417c47a78ca21e9c02e848102592b9e7fe8ff912522b9a5bcc7fb1002092c31d870114e20842552cc1f08e602ec55286390e4d153e04c854e954b307c2398aa48f8f1f1c3d14b7784c2421a552cc1f05ae02ec5528a1e96eb2f7c5294b7193ce2bf45f9859095d72fc45754b6f835e06b40f8460b8c16181234acee70d292db67ca8faa81a7027c069426184c241f25b5cb0d20fd29c660f814914e12bae55186fc853b14bc4049087217a2baa129c23b04a60a725b4d0e705e52d7e1d88b5e96c30a54033829c96bf0d9c490892694073b6c53249ab940626aa4a8c0b503f122de2dc84a70c7d209642b82c918e222dc39b480987de20922d8c5cb124216c23f6cc1f0dee2fc43f6864510121d2c4f38afd0f8625442b448578ab6173c4a646ef8be6162a32ec6ef0cb9151660f856910ae15123e2c5cb0f892d6e4fb8ab703ed2d664908a6896ab13cc3444ae7922e2b9a5a6c68f09e21a525a4c8cb20ba41d4838908721062ce62eb86328f5f2a143d789288f7b265c3de4b0583b631243254af184d22a62576cfa915392b9e82e8681104515c65a58803100a27dc2b84ae38e1a23fc2224a0394063b6a56fcc231cde1f5c18e48f3969e23cc4294adb88e6049c1fc4ad59bfa053c6fd4acf9ffe24a2319c231090a0fc43198325091e0bca271c4e318e61372113c2270421170e60f80bb13de01742e14a9591f6197a52ac7b701fd170e61383f902760a24114837b067d116e2ac85c308b60b443174a4d895224843db872a93e70d244f987b68f73200c12589f70f7119660e0865888bb25dc1a5845c947708a43ef4a2d8ff20af203bc077183d280e3118ebc8e4b1c9430245d1a0fa41fc25e85250a4617420a6d07d20fe134c2918525029a08424f9c921149921f643e8c1e93df2b3c60f4985960a253c57e4927835a2932458c2d7025921f605d82d7116120b629184e28fd7245c34087dda0ea208c371905d20aa14bc576476388e6280a3a3c68120e91c9659b86948e3b0ce47e7832320fa41fc7f189290a4a2c5c46588871476208a26fc4df196a136238bc289139d1bc658b887c8cdf308c73787d70bfd024672d8c21184639bc3eb8090804719bc55d80228dab3e440f940239842008c61286d50ff6308c2ba8c2712ee15f42af46d589fa008a337c0230932172c46a45c792ee0d2c2e38c268bb305ec2ac85d909b516762788eda875b15f455886a50ff625dc1d645938e121dea2b8c5711685160e7f78ff10aff105420e8c348abf1a9456f8b4285c30b4c170455d8c7e2082257cef3060d117622e84a0888b21b4472865e87b705ec51643ad930a308a1d4ce8b15310d8e16589f285d3126453442cd82de0632158c5cf095d08d61d689ee83e73e9c54e407785ae0b32011cc2500ee172c610817b15a6008c162857d049608641d2816b03df30844bb8801168a238c128892082d708ec2f984a282570ac43a540918d0613ca045c0a107b501de0b58c27004615f403b80910afa008c61082c5184e01dc1a58ae502f60d242e5836306c20e941a185f301162d4c5a180fb094502461a585cb06920e941a18091025505ae610880081232b0455d89270e4a0242095cc2102f6172c5a283a7124103ee11f8091848607c2045c84d0116076a03bcc27004603fc2be8c2500ee172c610817b184e008c0f78c510e560e94573846f058a17cc2518b43168a2d4c490855d109a024203bcc2102f6309c2378023184a07bc62883a518421cac4be824b0be625c410c88030ff625fc57386130ac204ac1628077184e1584628812b058a07941038209041607cc4b88211013601a4209831907fe07c4033823f0ec2165c133407783ba00ec29a82e9030618ec32782d705a6307c07d871702d60b5c60f8219058a21fc145870f0de21d8c11a86d50b2e01da0b5c37716820c6405e81f10ec61b542cb816a85d3084429d841300e60b4c17441f38b3a166c536876103e107be61187fa81ff0e942e3408b89b613642cd808a806b3fbc7f88a95083a10541134023806a0e942f9802315822aec23a40238be6309459c83a5184205ec2be802312ee2b4c21d8b4316a629a425384a9075211cc31f81ef01fe2b4c61088031002215456d41ef84760b5c05d8a1f010607bc0f9812887533094011843b184215f44bb8b4316a629a456980350b960e940bd8a83183e1c341d484311002201412583ef0432248401281d50592164c2b143a998422ce46128c1f0e1a00d4011843b0afa25dc5a18b5314d212a4253817b0b962b4c2f983a5047610c4400880504961d1c0ed83ef0fd6157c0f381e50fb904a601f813881ff15fc12540238be600d42e583a5184205ec2be8c27004611142dd823f04862d143db83c914da18fa011c0350b960e942148c2708de17cc1d284a900460d843db80b907f1008e6128b39006a) (q (ReplayFast.packedGroup 6 0xbcc59884850856420a351cf730c651a7e1c8811d07fd16767548eb10d1216720f7c95303dd1a6e7f48ffc8d3302ec09a46958c7e18e2336c81103e518ce30481f315da18347c486968c57420c31944ed8932172c46a44e980be19b424c8c250afa008c61082e90b96138c27484ed0c56017c612857518461fea315cc2711c620143fd8c230c56181c12c88d48c5708ec46a825910a22e844ad8701017a18ac60f466d80be30943fd8c230aea10ec61346279d5217fc27880928c0f1c4455144a188de12821d7c3af0fcd18163768c1e86531acc1944287850e0ca22fac6b30d690fc614386b4864b0fc4192431187e20c422ecca850d79157e5428fd4891f2a147e942e585ca2a6a06dc0db15350c1e77a830688d33a3454c408b88b2022a22dc23b0f8111162228c24859b08dc1664455942a30a21cbcae1183d0dd62228c2486db2a046104365847627b2176c15f0db90b9e0b286c685c72b8c61242dd8952249a156c61308b50a7e3ce8c28853b090452b426989360e5a0f7c9ff0f7d079e02e82dc83cb017460e869e82a70a2417141458d32093a08fc03b027a082c027808080bf017c6128713023d04fe5a68604823f008c612811f184a1c4402f411f89f2054a081c4f916b503fe10585d080bf07947c3805f184a03fc21d857d0046172c72d885b01b62a6c7548eb5184205ec08182c520aa2b4c30690690c421a9c84787fb200a20041258c2304d22ca410c8a991ee607bc7588ac11576138c2ec90bd09e208ec4b38a2907b6199c3138fc51dce047c151814504f21f4c61a8ebd003603bc07984551d8a098417680910d9604fc234849483cb309407f8ad30496086407f897706da0da41b28c251842040c2be81e70ff62b04611872b16be249c49c405f80be008c61280ff020615f4402897712b22b4c40181e5053e07dc4f486dd183e2564239829c853f308c3fd429d817a307c16b80d9025a017452583e083cb29d4563405f81fe0db40118c2502062b4c12587fb00be308a07fc0ff15762b042e5823b0be6199a02fc877158a017c0af81e4845f000c13041fd812a02320f3c7fb03fa308a0f2c6dd158a02f40f28c1e81ff079c11e8023184a040c6138c210ff6308c40081530af6158410c887713e603fc6108c270c2632b41178c21058a03b43e2422f858a0f6c0bd85cb131a22e4233844c83fb29342af41e7804630940818c270ff6308c0a98c5112b61c0405e8c1f01b2079623c88b082a7200c4028b5a8207309401181030e221c4c27c8b5b1005040e081823d0b96054c5608abb0be6199a0a9c103053a2b4c61281e7217a309414e843b18422b4c08186930afa25dc5a18b5314d205ec4628e5b10b6036c3538a9b1ba20c5c4a48a991d6e1ab47548eb10c1e1acc01184f1047a401482a860d150641a4310908f0ff6092c4008c231cde024410c8aa30da6148477387d70d12167475e8a7d0cf23bcc777868d0c963dcc18386070d2a082c0f286b50fd23dec30285d10d7207f43048a851f4e1af454e8fd50d8218a4367860307e22da4247869b0bae421c83a88cb12523ff47f48fd1143e2ba40a986a283cf223412541539bca20e41734103855a2aec612829d0876172c560857d1842008c11d8667028a29a408184e302f626b42ec81e715a625644bb8a830ff620141258aeb0da6256c38085210e8a0af405e86eb183e19e41ba8b170cbe17d40e18191053e2634117815308d21e44097866d15421e4a336c05d06da24543308a910cd90ab62be829d184a079c610802312ee2d0c5a9843b14d212a4253897716862b4c541824b12b61c042908745017a307c15689990c7e1e9a0f3c1e715822aec2e5823b0be6199a0f3cc2511ca0a7421d85cb059230840bd857d004608ec46d897716862d4c26c857d12ee2d0c5a98c2102f60b2456989590ff6092c4008c2312b6076c42681e715ba2dc2349ca83112e19cc4f4451f8c7e254422442ad8432256c05e82ac861b08ec5af85b085f314c43a586db05790ab660f8479094e12a4490863f00ae04b412a865e853b309c6129069004615f438d8c51055a0a745608abb0b9608ec2f98666853b396c42d80db0d4e2a6c6e8831712922a6475b86ad1842309c5bf8ea91d62183c359900512fe25f41a587d71f122a0c310908f0ff639bc048880104961a2410c8aa30da6167475e8ef509e208ec34683070d261a5419486070c0a21147be87f11f2a07f454e86b7150a3f5435e86c1053a3e247f48fd10be60be4462852111e22e0217ccaa312b61c045278a510f2a307a14ecffd12520cdc17c888d118a42f47738a7d0a4223c47b986970d463f44186829c855b172c1568ac1157608ec2f98666855b396c42d80db0d4e2a6c6e8831712922a6475b86ad1842309c28f8ea91d62183c3598ae50ff60244344859d1dea0c1c1948e6f100a200482a88030fae3e245418621211e2d0c5ad855f04322a8c36984a912423af43db84f104761a3417c86930d2a22344628ee70c0e181485e8a7d0a4221147be87f1138226647ca81fd153a0ab47b98f9f0d6e2a147ea86a30d7a1b048028fd10c523fa41868ae68e37309461187fa8a3f2a0c47286df112e18f453e86730a3e2b0455e84f913d2086425c8ac5017a307c3a2892708f21edc097812d029e038c31f8b7916be2dea28fc8e510061fec55b8b5b1002) (ReplayFast.packedGroup 6 0x7f2258cbbd11e50ebe25883ae8c0f27f430347e193fa2b123cbc01b002e085236ec7730db91dfe5ae877e8e771cec1648796822b045460f46998d32307a028cc1f05ae0142150cb3f05411b361d98a2e818702e40fc407d89c21f840ed40278186009c03e437986f200bc1b74051983e02ec0154045808a014408442258d9a0892385c70b18412e9618a890e8283050461449d3840200b44e9490f984e0ddc62883788283173c11d8c2901420f441ea814101a2243a320cc2510f219025d1c61d04eb127c13a4ba181320f4a5cfc09904720972138cc2104e1195e4ee8656973b115c229895e852f01b403182968a1f115c229850e972f0c042714b9593320dec4cb877c97230a94103864e92df2b744b7821083570a940d5496582f617744b28a5884b70a9c12d47e1909a1f825c7c053073d18be60f847900b60aba1f1c4970a1e0f8a30ac6150c5d025e6148459012e0f425c6c09f04bd096e04f825a95af33144d249638e1208444b1839e94eb0bfc26e41c98392077c4d445478426151c56b485190a23092170c23b05c129b623c8a6c8f4f13fc100805314e900b6100802d04f5074e61082c502f61e9c63f81d297171f9c5c4cc7f03f52e1e04f8b85881a0f525c1c4591441023604b808c9703307c23f812e96ff027c0844b7d9fd21b1431486cf0c060bcc2de85d7210e41d4465892916f3131c7fe4a6b802a003c1a085f307f107660ec873f0e72028c54483d094c7298c5358c3696e324cc43d4a578bf22c7a37fcb31165a1bfc52b84848e470a243914a51854a29425b5c033005204ba5b4c0c708090df61be898c92830b144a04b5b98461c24108818503fd2d360c782d70541089e20e82269693081c0c182008ffb06c43fe8c2291bf309446f88f70cbd2ce661181b10ada288a15fc2bf04c52cb6834905f20e219ec8448b3883c317cc42f41c98392078457b47eb891e3f9c7fe86bf12520cdc7e78fe31ff21faa032c07300ca0ffa3e6ceb1108e3b2c3e64b29803a005c05883b307fd2c1603a806d07a52bae610855302f61c240d886ea95d31b7c5418a2a95cf2d4c5a881da95c7309c190846f10e602dc3db4ad5864201a2335cc1f016219ac039812e9357242c56a82108bf30c5c3508e7707523acc2fc89ab09e5217618f885c95c325e419c492da10e1a762eb869c8d8f421c3f486c720e922c64ee892c8ec70e343b1460b9d7a182a05acc1f016a22c2375cb051841025604a88708ceb02f4097463586021c221e4ca830a4106d60da867486773dcc1e442258dd6190a10ec00d0676085e04c8216842b3a047418225184218d4611821d04291d6605e8759025924ae47285dd013e0b24474892a8c5b060c31641d598420b240bd81d4958f08f443c81088b3b309c4bb8b650b391e9e3d38c209447082c02984fe8cc730841d9871f144503564778bb901a9167661389591526198217ac97716a6154c4e141bb85ea198a0dbcea91d7a13c45964007836e06ec00344f3862e1a8473b83a90d0613cc2ce8ea90bfe13c45324ac38be216ca557c5d30795254e4a9890e90e305ec4384103868a040a551c4f501920dba41ac3150a151f9e12a883487470e8c3f34aa1816204ba54ec23b0f0d2a6e0c4863e95330a2457b4a8584761794154829a95030b7c0ce4a75830608421c0c53507062632197c2d908f9046e0f9832f0702046c15c8092867b2f0c19e479b95061e6a09cc46f00b602ec16b863f0271243e29a890f0421235660f8a7111a926de2fe89b685df0c2466c82ee936f0c844db41598a6a05644c64215842a0842536c63f0899295e21590828cc7198c61b4835832220d413d4a5183060a82299c2d7142908fe11f853293db307c02d82d713d908160c28204949f277c4d4490f8136243a525c0d10a6928ee2f58c34945308ec2f985b282572c04581812a88fb17ac23e4a158be2063c14a484b8be2212a507c38f10f506e60dc823f03162aba4f9c0c7019e0dc24a9c2a512a527b660f847f13dd27467ed81450646245c19a8b48935b2dac83e4967983e016c2f9807701761c3c31f495382f214aa457cab1115d0ede56183b68277307c06c8c1f05ae02ec239813a92a33b6c1834949871207ca49cc12105c6379a493cafd19ba2be220fc7e9083d1b1e4658f950d8d24565a5897716851f06237825511fe307c1cb87c08e2719e43b887388d671c4c35948d5829e0842428c70d06e909460d782509023006440848139a02283a408c01700361f4a3f8cfab0bb10cc604986230c4d095e19882568fcf0d0c53643c9984e3e1c3068ab886bb3e744c3835704520d7210dc9f70792086c31f47c18f6e15723dfc7df043e261a1aecf9d0fbe0d7403447af828a27421d7c343075d1e9e16288128f3b2154320432580060ae2179c32505e51e4e2f983410b751c6e1d2871a8f230a244ac89808e3711cc16d42278832089a380cff906691bb60a283348dbb238439d46cb908a3e52363cfab0f5d1af651d8986811b091c0464519896e15241a088d088a318fc22844298b9e0e44214432f9efa3dcc31942db8be61462122c5f3048a0b6a024cbe700910c46188832e8d6b0b5c05d8473010508d62f982348a871b4c2a146b3950619cc44b453782421a0a20fcf95082b3eac2474227883e105411344e98a6e13a2353d05f20e242242eb8231064a))) (q (q (ReplayFast.packedGroup 6 0x7a43fc8c3714fe276432a473192ee2d0a0c6c7b9118a0632355cc2511d20b2411d86ab0a8318745fc84b5096f12dc2a0855c8d570e942f9823b09462d9429586b511c620044c8452b8ff6308a1bfc8cb125904662b089a2821f172c51440c98afa2d9c5b2826f09fe0dbc61184f501921c2202ac93b184a036411d8cad03fa01540878c25195a23942788ebd1d521aac3578c0311d2396c42d80db1d6e211c77384af0652236458f88450d6e04640fe823b0b9605ec45c837f144104667c38f950c1a3eac2ec85cb12ee1834472823b02f625047e2882f1f0e401430e908f01b2239416481190e621ccc29582ab0cba21c202ac473017617cc2bb87fb0b96308c02a8a2917ae247a49dc23b110921c624790bd1ee624ec7bd90551f2213b40f9906915c1043e1d28c2511ca172c11d8c2703fa0dfc510810f10e10dfe1a485cb124228a208ccc2908b20e6408c42b786fe0df20a0cc2708de0ada08ccc290282028409e803b023125864b080c909e9300e6018af112d1300e4748c248637309c23c831a93f325f44fc43098eea2a3c1844c018b6a32dc2d948bd836222f2043cc2102ea021c131494d802e007c4a64089811224362f9890c88fb15ec23e429b8166019c14d490d872224324dcc0891845031618c80c5145d1ae647088ef186d12ce4dc89c2847f12cc11f46b78d6e1ae44828f948dfb25dc4ac8bcf0df92c3e3038102868307c41a08b0e94d711fc05d831914d51a0e18b868297ff063c5bd4107820e04da4d1c6130c3230d24c0c3a5130121be611818f10dd1ec645889dd0cf2268a02acc2300aa2ecc16b80bb0f612ff606380d108052fee73b83a8897f12fc83e4bf98c3a0d4a58dc7b7170525ce189897295ef007c010801b0b922e1a3b4c3a50f210cbe30c832e87fb100c1fe84810ed12abe5f389fb176105760ae898d155d2bd657b8d0d15e92c6661288ff0cbd1b567648ede88ef2c6458d8c3687ff309c7c3860d0da901d61c8847680cf019c03a83fe97e70d1c5f945498a9210a2366c38d0d99064e0b6819297ef05fc10147418dbe1d020c9c181032513ce7378c231842396c2794be58ad221ca116c347045913f6560857d09fa2bf24e9c74b124d212e3fb87128113060c1038bca805b063c016884b142a019c4e94087810e02240ed487391ca2f9218dcc27063621ca5bdcb7b184526165558984960f1f0c5838aa915ed2dee2ba827a8ec306243b042fb85f62dea5fac74b13cd10967f784251fe11bf65f886070df9197636d865c97e70d2c5724bef8af606725f6cc271f121f7c35d4b6d984e3e243ef8b6c96c7307c3ba8a8d0c8920fe02e857d107e09ea532c74b15ed1a3e34784f114c909ae1358c1e8c8f2fb44848b630c8d250e2be894289e71f5c279499182f621320bcc179132127c623789f097d72a0c25884eb0c790ed654183b4871f0e3c0fb89550cca264c3294be58db20af25f1c6d9042528fe60f804f147d281e611820b0ef600a42674799940e1e62564cac904b20fac3cc4b8f8b920e442f985ba94b7308c1058b8e87470bfc1d1422d88de08b23b3cc29071a1de217ec2fd16f519763b78a5b0cb90f261d2845a877b3084474867d07922a0c1de876697bb25fc339893a861f0bf4187418d8de6256a0b9c17303192f6e2be8b6510d120b6180882c970b30943f7480f98521724407409d985202745c249a399e6268a4e8cfe713a11b8e37186a697af062450f4939984a1fba048c939012124b683a86d7125906de04881b697ab308c38f8bca97a70e441d9840486d717bc1b5470587321c12021c043184d2f3e55e888e9797308c1008c51040514ae11d852a93a7274c0c282109793143c2254bc5809e04da250c34709412ef624981f0977737f446a8dfa977320042be8ce714452ece61181af05ae015431d4baf8b9212645614bad96ca01225d5cc29071a2ab20afc16102be092a5d4c1c104252e9e48b8b97898e3fe2069c0b301a52e3656b86d906f52c864fd8ab116412e1e24c8b73842215345cb40f196ca309a074c0e901e20f425abcc1f0be602ec16b8577025e0194108464995062f2c5ab88ef0c911bbe11d86ee96e3064450f4b4990f223943a2461b8bfa0d8a079c0d101e61362004cb730011149e2a9852688e3186c2384b3f8da20af2004ca9700112b5e56b89a894730a244ac8a2e944b09043868a3914490f2e15483ca88e311c40ce43cb8a3a0f2a3eccc29071a1f643f787fb18463084400855315d630a42ee8b3e9477178c51d4b3f88b2203a596c5f30a751f663ec8c2895d730840bb82070dd51f663f787fb18460e3422c87d900362baa025c04b03e1152e0d8854a906717745c6433390660ccc6104a0b8cfa23a43a042e585ca3a0406d885b1cb639646428e82872b30a41ca8a0a941b30a41ca8a0c92c7258c61047a78f4e308a46ac77711a917e63fd8c24815b08ec05645f78bee17e252bc5f714ad2b161258c248237046c6134a0f82ca283a3cec79d18492afe5e88abe818708e4061427182ce09c255bc15f04952ab65c38c289447288c611421d84860872543cb491845075647481d493f32ab45b840d5950e03524dbc575136d06e625981b88d4f1a9c59648f38ff63092447c9f9156d0e864fd888e811b0e84046475984aa1d62177c2ef183d1eae1a487aa876f27fc1db41fd8472) (ReplayFast.packedGroup 6 0x1a22346c3330d191a1e1998eb2862f0c5c34345f7862e1a82090c1210d0d05764b18c2282a305440ae402d805a308a29fc5f70d1d062e63d8c270282062c3db44b78a7e12da36ac5f30ed11aae5038c2086a32af41a841fb96ce07ea34cc6ab18510c261848c1e8d2f22f461145d3803a2532197c57b065d08de5b3894282e708dc0b943cb8ba60f2a331cbcd117502b624c80ac8c6f27f44c543b981c20ee2273c4e7183d05860b086968673280419c45ff84aa02f409386368b5b08dc3b0454f92fa2f3a143c161156d09c60b18270812339bc1728af10a9e3b9c14384af0bfe02442d6460b895e0a1a2ffceb7108d16ee09086a08b5b3adc759860e8ad73af427886d48a9f002c75b86ac84473094110c8ff10a100d601a82210446160a28cc0d700f91456164870a80cb307c0588065025d00be0178210890f06b40c4820289072a3c35c4463984a28044ff824a8897138c1ddcb6515c902d62ff80b487730e6c2a74095983e11e404a4351930621ea137cc290e120c044b08307086a0f620fdc26f0afa308c0fd8c7f12850cc6611825503222e2a16fc2dd0f6d087610f826082d30b7c2438bee816b0cc43054095983e016c05a400d8026003407d8094802300443868c1e80230904008870d02d201dc61341698ff6308a0b3d05520ba0a0c2eb82310dfe0bca012c483185100460088c29076e009208ac8eb0b1204d2012c80310a900460b3885512aa0d9421d85c915762d944bb894b18421fec61189c316a6057c1c883b908e6004424c85a1124e00944ce81150d2e082c1038b2902f625ba08ac36512ee2aec5b2894b184220044e18b530cfe075a012c241072211cc00885a702d20d945b2895507722aec24c8463095216b41db89771296308440087fb1846270c5a988c7022a000c4ee89a7060600945758732804b000c25482410e1a208401280a30e6a1e2c0d18135067e02dc22440258b920e4446883d3124200943314115848211cc0b4800112ee14541dd870d022a1a640f8878511a2028c39a41699512112a008c70d12aa0d9455d8b6506a20ee4008824112ee1fec4a58c2108762004611815f043a0044000816506ca09044bb8abb16ca252c61088010ff6308c1a885ab02d216ea10ec519072211cc225882115762d944bb89c316a6252c61089550ad6000440081f1004a1cf410e85e30bd62e740eb473d929629a461045bb83e211cc3fd81151845004612080108ad7172457b882d124d05a60b781690322062c40f421d98420c0c34b855b0e12075a008c011016e08720b3c16302ce092a28cc23f0f1e205a241c409116506762b58483033901863738060877711643b143b98ff6308c1dc8c2716ca2aec2f983510ed208ec3ca43b98e1a0ee208cc02102310ee6120807718461fea1a8c2410e1a0d44613807718461fea03bcc1f00b601da1a8cbe917ce1c3460f871b0e22343c30082410e7a0d4439e8be90e1a307c3008241077218744108783076e18b442a8c230fe90ee639e801d17ce1c3460f860113020a2405d84730e222e64687824116ca1dac12587fb12960b9c6118c2100460b7408a81b3184617cc16b8a870c3d0d46614835116ca1dac4a5824b0ff630840008c230e3e20040c18aa503fd0d461d2870d183e090430e8a2510420eec1dc83510f0614642dd476b9306092a39ecbe70e1a307c38d82410e7a0ecc0288c230ff51cf63888c29076e092a09dc3a502751cce22c880e8e6311bc1ef84930f6d0d4e5608abb06a510f66118575031e10f416b805b17111aae5e88aa68d2f059c1f58a0e8c2b3f6c12745db874a0daa2d1cfc718521b9c5cb40d3854e1034069453d8c3a14f223bc47715b1165e54f864a805f00bc02081308ab7307c0588065026915062e5849904762b0a299c1f315da241434b452b85b211f221ecc2300b615d4437433991122922194c3d507a62a2418189a6860f109c210895e836f176c16384570c2906363ff873c8267307c239813280af2e2413d4055984a239411d82c900aa0a941ed405580aa374418b8c2511ca23a475e8c0311b21a8406d8eb7108e0c1c00586ad065240140c68057087a3f1461482c9036e08ec2a041b79ba20c5c0db85f30476172c33341e98d6e3dcc3f441b78a56423c7ed8c2708fe17cc05d823b217a165c2d1889d13ca15dc488906904222fb400184ab1dce2c7c0f48845036e3fc45b6855f14f612f419c905502f6131442688008a5708ec442443d984e3f6c2f980bb047642f416483910b9e156c4a6843d113a27945f690691dce131c2ad8b1f108a2db42ec81e91f8e0f0c52c41e9a11e2c7c42281b716da1faa08cc01b06262f4a02bcc25031a17cc472823b059207a429586130c3208ec6138ac10b2e129c02b811906961fec611888f17ae1edc10c824a823314cc1d28c2708fe17cc05d823b05ae1dac5eb89130f0e016c09c8a8514da0a8c07c811906e514ce61187fa80af129c61483a5184e11fc02b452b8b96199a0f4c23b1109015e11d83db02f612a45cf863f0f6e07c4226805708a61fec4c68c23041a15840d784fe836f2c9c3fd81b6831b08ec2a08c250a5607a46148c250d560e942f980bb047614cc50f8191094625641678a4319ae06320f4cc25047617cc1588ac10d5614ac54980bb047614cc50f819116ca191c16789e717be28dc39888ef11c2)) (q (ReplayFast.packedGroup 6 0x175c118831116621214841907120ba245c30a85a307d62ae41158bb70d91062e11d888480eb01d4021868b11fe3af441d8e6f0eba379402e825501e233643a487ef1cb614dc2dd8e770fba30843eb80851d8a1da441c8fc71dce02443b184af0d6e12ac5b28abb0b7639bc73b87dd0ed212bc61081b30c7625dc3eb8e5b20aa3af461484c71f8e40140c58c210fb2071c44488610495062e847806520d200946e8887310c204fc25e824b1efa20bc35186c11f9e18a47f48b790d9e24a44659075210e175c118831116621214841907120ba245c30a82d5009205840ef8ba880eb08ec442402598521724610838d08b20ab4012880f0e5a204401d839f021a03d408282c3107a0bc408889c880cb18ec0c784cf04f615cc1058c290e3e063c1c68af7042202cc14b8837039e0acc5ce404381e230a41c6883b04aa017460f8473141201941e2818b00ea010c0d988cd04350b9e48587de8437307c02e825508e60e5c61383c5071a20ec05d87d10ed618ec2f9811901c62354430819d03e2086c0c4883f15c9067661383190686101446e890e8087309c60f8473072e0e340d88043143a10bc2508697033a0c6407188c7126d01d60c58065078a20ec0788c2900ba095421d8b65036201d20c5c18b00ca2f041e280f1107601740cf880310c606cc6148c27078a095460f8473071a02ec3e885f311821c3c54d8bd4831701941b2843a80f3307c05d863b147e2d5a032c0f1185201942e4838d00ba09540c582e680eb01d460f8473072e0e3459a80788317307c23987d105ba22da03cc4c90716127c0c586010bd6178c2238821173a080c0c8807915e61c8c31f42e798421fba0c5c5390fc901960788b851842017412a8c2900ca309c08983c905ba1f02089c4a7074501ae60f8473072e062c0098b6e80cb017412a883b170a30840d9863b12ee017412a883b01e230a41c68c1f08e628245c28c2105ce06cc0358abb16ca01940898be9114e112e36a8af28227172460f8473079202ec3b585f3094e0bfc2258a3f17a6033446a40658366004461485c9183e11cc1c6825511ca0af443080a3049600041e48be9103e0644198820302261c7c104820b07a61fcc181830108a6115c0b08211147601921e4cc1f08e6091431f87d085cf03c4614849f085102c618788d480d730a42e485ef15ee133c60f847318520e34384871f0416081c058866b02920abc097888b048201ac144886107a62b1450282e681e3239436f83c919b21d245418401057a282c33f8c2103a62d4c2a983a7074a0b740b58a550b8e03c45a1480d88c620321e4c05d04aa307c23983970fa2038c1e44149983e02c40a4812e905f1c2c417440195061002425d07d20fe26b425e8b1310951d8e77388b2807f00fc3b148cf840e2fda45dc763154121f636788ba834302ec2f98a9c8317309c0c58b7a820f068c0d0840081ef03dc08341ed8efe2d0c5798af9169e07b239fc1190e11185e0d0873e8b8b18ec147887d042228fc15e419d8b8a08241068c1f08da16fc51d8617033911b660f80b1028e11b409742978be60a5a40ec6151039231e03c81f0885f06c421745098a0e142402b48bd849623244ad40d1818e03441fd4133983e02bc38d80730265071e1a38ba2806725d40e34029805200cc098438795560e1a414c463176100be157802e8e4b3af427887248fff1ffc612448f9052123a45dc8cf0d3922e676288b389e2278244cc62912520dfa447cc1f08e627ba40ec3350c220dfa39bc0a110390f661ec889907a6028c54488e50e6d0cf619e8c2891170ecc1c6840485832634160486191ca2cfa3a0c57510c11cd610580530101010e6138347008510064728740851b0a34149812c87f70fec65584008943187425046d98f0a1b6439a4889984e127c30e83b7185208ec5c7487183422692437c55314d11b8e34090750dc5018603085a2838f24cc0e348659566285a22aca8308a91ff67ed81448fc717bc56a47df8fbe241a2ecc7f1072617622b7c56f18461f8c3fe8c2090a31c344708a94884730a44af8b9d08460f52422c2a716fd20be20a848f072724147c8424d849a32741b8406d80da1e1a10bc0b90726085a2a1cc291402150a18dc3a703e1005602780568027309c00a80130f6e0c6a09ecc1f027a2f120eac8e91842154c0ea482d937a26c44d4478d81761e34644883688d315f45b3807f06e50c5e18b83a908d225ec34148138afa13fa02bc05718450a3e145828f04051ffe00889e28feb1fbc61247eb96aa13c44f047e992d626a2342cc1f1bca20e434247dd8752206c09047b98d021f723d2c46f00360c4c366478f81721eda3c5cb3710361a323b5cc1f05ae219220bc319121d1046105820713e10e1e5df846311150e063848411082e257a158c5ef05610df61be83870a690df61be83808ed31a3c4234185984608041cf8185009e0eca272cc35131a13923b1cc29071a106c3bc806b04211d8675e84f11d8a254239ec7a51851048609083a908d225ec29b429f985224fc5e88813053d182e344868f0d5a211c305438f871e309a044c08918450bde2dd82f6891f3eb4247455f9f5a157a2eccfad0bb11cce7d5855e8d6f211435b470b908a3e5a37fc7e90d6d1a8676e8b1e85cb0b9475b400b85ca002a06dc0db1d691a3e06d8eb68d13036c00543338666) (ReplayFast.packedGroup 6 0x67c3f78803184e11bc021808b08221c7c078887310c215c44fb81f70afa24cc3e5866506622b5c52181a514c9022e21d8c2708de30a41c6839f0afa15845f9857110c211641ef80ed01ce173c1ea8407023a0554160406b80ca33643a484010cfe066c36f8a831416018447282bd004a20ec12a805d074a0f1431d85f315061b7c30e86130c3210ec4018c2705e211bc035841104161a641138b2c80d70e7c3bd857d022e03d45f9844c80cb307c2398061004a20ec12a805d074a187430c87ef100630840d980650876309c03586d1049615c44fb89330afa296c03f839f01622a2421b82af011502c661483b301460f5440385bf13e604f2035c05d04aa20ec03083a50fde30840d98065004a187421d80b100f2240447b819f03ca1aa42e6858100d62aa446688e5057a033c103807f040615f40c8857102ca04444f38afb17d222a407b40cf84aa307c23988cd11ca1fbc61081b3087602c415e8149120201ac55480cf151210dc21a8663026e1d64298814f08d2249c1088571000a059425c8a4102a5033e12a8c1f08e6233447281b3087602c415e8149184e30a40c5820b0e3e1c2406786b117e615f44f9418b84aa307c23988cd11ca06cc21d80b1057a0524613839f0afa2fcc067801b0b8904f6236821082232c0458180fd8a621fdc33140f7941a12e2067cc27185208441d983130d62033c48740b1984e30a460f8473072e03dc06c813d07be2c6c09b8bf3119e03f41ac857d076627cc1eb4079874a307c23983c901761dac2f9863b033901963f78c210366200c0cf88cd004a017412a80611076239436f8065161e0e9460f8473111e01e415e408b9696309c572857d14b601fc10889730fd20dc2032cc210c3a0e9460f84731076095402e83c901761dac2f9863b08760672030c08b1852131c7e380b10eba37942dd88ff107639bc73b87dd0ed23af43ab875b0e9220e466c88fb12124154012900504aa239402e861d0c261864847819f0fde200c77380911842396c25787d7036614dc31d8065010a41a476287630d6e12ac0788dd110c20af4439813f09f207dc4258f7d0d4620bc7b98fcf0d823fa45bc8b7d0c5224a485e86cf119641d484385d704620bcc5988485210641c482e89170c2a01841f5822b02222f9c4bb868b16ca255416a804902c2294c0e081bc822312c45db8f890d922ae2078cc2908b230a42e4838d0ef23084407872d102200ec1cf8105021a0b0c088811d1079022e02e883b004a02c43a487570eba37942dd88ff1cde39dc3ee876919b210040cd86df1506282c72d85371d7a30843eb80851d8a19fc31e905504aa0e9430e86130c3217cc16e908f100606cc77380910ec618ec25786b7031602c447f883b004a1d2466c86df1506282c610825500ba06cc31d85f30c32184c200867f0c7a1194078808b020a1f4c3bd895f07020f2a045c05d04aa20ec05888ff0e92336436f8a83141630841d280250c3206cc23284390c7a1cac80287570eba37942dd8e6f1cee1f743b484010336396c29b8ebd0fae0214762846f184e071c23190550c3a423c7738763095e3e1c3658803068a183404886b70fe203c40458499099e083410487090a2e0c3c10d408ba0d23f6c85e863b0cfe0a5c7e285c914260b9400d83010115062e123825519b21b7c5418a0b184223fc0d9863b100617cc1d284010cfe18f40e38463068a42f40c58017003e1bba0c5c18b1f8a1724509829b00362ff4045429b8fa60414172418b874a30840c590691fb64014255829b003621ac13086bf0c521b3c34e908720ea232c4948ffd1fce20bc7b98f7a85371834610863b0e1208443e9839f020a02041af8f870d960a5a123cc270f560bc4123829b12e21e3c2bb429b98421c2410887d3073e045c08280f501020d5422642478be602cc14d824706810bc63f0810285cb25dc61087090422075c0408b53149d0a5e20a8fe70d8a18a4172801b10d60a5a172cc210c760b143e9429784c221f210dc727158503c600b801f0ddd02c6012883b04aa01741d280f1016230a42e488cd043610dc3bc8c1f01b206cc239876b0c760b7446a863f10c20004125421b80ba095460f84730fa102c601280f1074a20ec02e8255183e11cc1cb8a83119a067c40181b30436038c06c8443124218f40588b0f00f1086e12a8c1f08e61f420efcf891efa2c9c2ec8f910abe3f9c36289b3113102c61d28c1f08e60f243b5863b0161071e4668ad31179062e28484cf0bde0e0420140f198421fba03acc29071a1de460f84730bbe01fc45d8210804b03c4614838d004a1db2021c18f0aea015a012c04300ea2f042f983c50e9233640788c29071a20ec12a805d0316017412a883b01e2010c66c87490fde01d41e288fb121206cc31d83c5036625dc2588ab117822d2c4728025057a21841258933171a2b5c3d989d908ed062e61381b3033e200c431863b082227c42178bb914ba15c42e3886080eb062c258883b1cde002c021875d1bca16ec73b87dd05ca1ab447f876901e230a403a8c271ee617d47c48ebd00ba095466c87490fde396c29b8c210fae02147629055107223ec48484c71f8e401447281c7211e06cc0cf88030c762ffc7738763004a41a425786b70d963dec6e8887310c212ac2478f91027e212c36085330c523f3c3678fe916f224a44659075210e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d3c1f48c37151e0e7203acc29073e2e7403a404b8f6e012a0f5d06906fd062e2e589b4804b21e40c5802511ca1c3432f41e78f4a08420f2c209041a11bc1d282ad065e077e59684130701062e60f847300ba21e401288e514de062a0e2ced305563b420ccc021003e1f7a0cbc1970332261a0d2c01700321f7a075c0eb0ef5068e3068414833f3dcc35186090abd05963fe891682ab0e441d9889c8223037c5de410d937e271c5a1410b834a21c2083c46712bd01b61b380ac80c3018402e870d048201b2030c365021a18340308a83020e41a408b88e500ba423c21d8b6512ee41540a781550fde200c6108e5b0fae06cc42d8cad1dce197c1ba819f106221e443b89e909f2040c7378af1012242f4000895516863f6c347884703064014257883902ca042c7c386530d7626647b9840114221dbc3a687f1097a379429b80651ef63e440f9811082cb216c3478847095e3af48478dd10c7a039c341874d00ca37947b986b71ef604fc38585d90d461824088415591ca045c0a7888510f2197a088c55f1fce1b141918898821b055430e810d184e045c0aa88e50fde30840d98061029e32b432f8803033e21dc4f481030002042a086c8e5022e1fbc72d885b1ba20c5c3478061150618f43598c2718421f5c8478f89020e41a40a78ee70cbe0dd4401883110f221dc3498ebd108e182c73790bd09f2040c49884af0d063f6c08881e900ca20e43aa80e70e9a1b2c6f2813f200a077c82a8bd116961d2c4488ad8821717cc2378c210f560b7406f836303e20c4c338808f021a042c2c94155822e23940a7865f10f22212078ca230d99002e00586af0bea1aec25586bf0c5237443898683097a02143678ec50d3a254436340e7a0fa41fc07384bc80c3017403082410e1a01b2031cb55116501860308c29022e23940a7853c80c301843068fc7185241a408b88e500ba423c21d8b6512ee41540318f8702aa184c30c8ee70cbe0dd40cf88310fde21e443b89e91cde308472d8af1012242f427c800112aa1f5c0d9885b0d1e211c35d8b430306194c25784ab0d16275c7b98999132e284410d8415032a08a425e900516fa3f3c0f98f911ef6019429b86831bca374416b80f082ab30a42e488e5022e053c25688790cbd01b660f84730315018e030843b20aa239408b814f12ee2d9484785f318520e447e3906900ba0554309861902263b9c32f8375033e20c43f7887910ee3af40c189e909f239bc6108e5b15e2024485e843f10721a2c5a187810fae06cc16e829710b61a3c4238dd1095e3dcc34186ff00ca12ac7bd806b200a018c2b0836902ca11bc05d81390f0e01b420241659bca04fc3198fcf16fa41f483f80e70979018e5a78c290226060c2e4814f0be60e4451180ed09fe018c3238a89173a08cc3fc8739133a0a6a0aacc290b92239408b814f095a21e432f40e7962a2c5c5f2406d814e0472030cc2702aa0794614806110f208f45184061844e079443a887713ee21b411e805d0fde1fec61081b300c22b940b24061848e20e411381e510ea21dc4fb887910da17cc614823d087e2b043f78e5b10b61fec578868f108e045c61081b30fae39bc3bf908f217a3e246138391098e3f1c83488e500ba415430986191dce02440cf824b095e07a4255816516862d4c5a78f73142201b40f58c270ac211bc8028c2103662bc472d85f3185210fc5608391098e3f1c02e8a89132e266c7cf84150d8218a40308c2708de40143eb8e6f158242f475e8c290722131c83484890b9a07147ed83951fce19947fe82891252078411a87b91bca293448b85371ba2185403280e680c31aa40f3800303460a6c486808915d60b4c030811d0fe507ae14b8dd10e261a0c032806b0d8209d43238957184e15840f2887910da17cc614823d087e2b042e488750722239402e81e70d5212240e28303125e26741ec821b080e102c1f282290e5e0a54078819103b22be457981eb0ff101b630c8c2708de30a42e485f3072213fc511806c8307060c60f4297894e12a406f82968537255c43d8a3d148a290c3ca8644838b2b044ab887b148613f432c81c482cb1864613846f185217242f983910afa2ee427f806d81da018c21a8b9d15460dbc38483f702c9018e103877908361c24031806c852f124c526427590b61a3c42384af14223f6c7e38dd10f121a0c25e835d00ca10547bd8fe71f223ff40f9881c848f079443c85f3185208f421f84a70952309c60f863f00ed089e0f285f310f208f461483910b5d086e4728be314e5079661381e504821c3403b41e5822e239432f40ed8be6104427f402f984e307c23c82d701da00ba0e3c08d163506f673b87dc833b065c5f2419b80ba20ac10784fe8317307c16b87d083070b5c1e4416585661e1a0aac2410e1a01da032cebd00c9054e4ac8b6515fa0704167413d9bca048460f8839143216ec3b4813d0fae39643438760829f08f432f4149827a188c4a8413d810a1d8209bc3470c3a09d208bc0251191044660f8bd712cd025660f863f012a07c207bcc2913f60cf2076c09505bd039e09f8b26805f307c2be81fb154613d40c1802e819f235433a40b18bd211ec540408b8d96123a035cf7b105d019604288b880c3068c30b402580c22aa40128065078a06cc0358c29071a20ec12a805d0c762d2c3a48cd90c3a184c30c85f30876) (q (ReplayFast.packedGroup 6 0x245a012cc270876415400c800b0722131c3068f731cb6216c3448c211dce17cc7c390bd211e3f6c60f8de70202044405d84730242374483485770d1e1ab41f886bb200a0094613806116ca25dc2f98391183e02ec23988e50dbe00d40b8816b168500967e384ab0d7e18a43fd8fc71cb6216c090868f0176309c3068f7318421f5c77385f31f0e3f6c73781330a6e3dec0428f910c1e07cc257824f1f9e009448b8fe31fce2b3c3dc40ed983e02ec239869481131d340764051984e10ec82a8019217a423c7ed900512520714465809310460cec3d74035983e11cc05d82d700a228fc12082bc8017309c21d905516ca30a454186df11ca00641d28fc50c1a3dcc72d885b18421f5c2f98f87217a423c7ed808904421c343fd8ebd1cde2bc4802868f108e0714276823b094605ec07a9069100222144718a7d0eaa1864309864b006a002a044cc270876415400c83a51f8a18347b98e5b10b61a246108ee70be63e1c85e908f183e379c05d8473024215dc34786ad07e21aec255811120d2041400c85f3184e0e9460f8c21022241a47e28f870c1a3b9c7b98e5b10b61a246f381210d1e1ab41f886bb095602ec23985770876415461487d7217a423c5918e6f0a6e021430784af142210540448c1f0e3611cc2f98c27074a02ec16b8b6512ee036442085c3028603c2044cdd102663dec7c881f3200a0222082c847095e284420a81011ba204147bd8f9103e6401404441059cb6048405d82d718421f5c77385f300ca08ec0998327052a18b40fa8bba8203307c23980bb05ae30842f9813b1082041408082070ef606ca099ce5b1cde0b5c61087d71dce08ec52b8a51135504462f983a5183e02ec239857713020b5c16e885d0a0e18fc591805102662d6c0d940f596ca0e9461085f3021e08ec1d384a302f60b1449088e304a103c645a8625115a22ac374881f157a092a076cc270f221d4c33040d395d6084204ecb170a4a221a044cfdb1fce1b0c3148fc50e3a30a203cc04f099d00967c38c270d96068a00cc01918421fba011c0b3081a227200cc1b30032027401180d308de1fec044401981a6008c00c87fb00ea01e4012809d0416014c101818901e21c348478dd108de006c5dd8bb90fde396c73785f70d122bc434786ad0fae1a0c042860f0006039c802819120d2288c2b0857b034a131c7c48fdb0be603b43868abb10f215c436888610ede1d2c4698af917320a2407a846081db41540898f730bea1aec0888349068611bc2f980ed05ba0d841b14111822217cc1c68139118215740a58613023904466f28b3b029228443f886bf0c521b3c7b98f8915e217dc3478e6f1cb61a0c042860f029228447ed8ee705c61d8c75e8f7b027e2c9c0cf8ab913a103d605e881481e3014c2378c1f00ee1dac1cb863f00821edc20b409d85ae25b45a4407981a6008c015407588de15d419080f080571eac08982dd0e4e0442011c0d3004a00ac6148a830dbe0a1c43c81b30e1a1fec1d2846f101a2f0c2f988030fde1cf442185c10f6a02f411d802314462d02015cc29101a307c03b805b05ae090432081b300f1009601580250be500ae49c8c20804b01d401580d310f206cc3fd821b0e1a2d244dc8025082227c45e580530322063c12380bd01760c2442884b112ee2aec3c0870d00122d9422f8c3709162bec40f8b110ad2218203ac7ef00561c345a480d30ff606cc10d81e500ea2f2c0c4845913720e3401281570b2a0a0404e873103ce03d4408415793720e3423789f100a6288c01d82470af615841af8369017a02ec39a8a2f0eee055c08e82ef05a21934259407588b20e34208820b040e165404e81e68057086c0698c1f13da01dc0e0805b08fe0b5c05d8241156a190461081b31372091c2f385fb0b2a01d41b4802b0d99091e40a8411044f0da41cf421b81a630a40e0870d03ca2aec43c8bc3105225dc3c08bea83cb21e406981c10e1a23943a287fb043630840d989b905ea05ec375820b03c9086e5b28abb12ee252a0e0c5f3101a307c02d80bb0e1e060a0dfc5fd06420e9442f40d38fde30840d98c2712ee034a0ddcc27067e2bf457981c1172905c660f8c27044e2ca42bb8997133208441148b9506f6090436c81348057307c61082f504162dac0158a3f0c96090407080e302e221840f880010495034e613815f16ca200c4e1821b11ca2aec00882970012034c5db8b9304ea1b441c740d3984e0a5c00480111692091c2e485f3074a057c5b2880313862aec3fd821b11ca3084012887908761e045a7829b17320acc144894f12aa092c3688861145a1dd43b987770ad22c440698229117e06ec450840f037e0ff426688ff031e094c5c342b3867e265c4cc873914f2197a14dc87917620e3c275886084a7094c355429780222d2412385f3184e2d944e1821b11ca009460f80bb044e307c05d8011132e26645ca84730e361ce41148a3f0765091e6138977157621e46148bc310522f645f08c270dbe086c47289c30022091c13ac781169e28b2123cc2718520e940af8b651006210c4e18bc30be61b7c0128c1f0f221ef419f421b984e25dc61389c3048e086c5a9838d08b22bac610880f041600ec0eb4247984e25dc614821b984e270c5a98aeb0435089e1ce833f09021c5a10dcabb10f22f0c4148bd917c217cc61380251386004409d87210f02) (ReplayFast.packedGroup 6 0x7b63848205042107160e282830bae05cc0f682f2842f206c5fd41bf8d360882090c1bf1fc618a40e0821681d3048440d80e8844318a410b421b8d7e105431487ad042f1b3c4948aee8407235c0b941fda10e0bcc2eb817283eb0bcc3d4817283db08c437081c7085641a20f5cff90949079e34086d683cb1a0483b41c791961b5a0e2c8cb20ed07067f48ffe837f3f9c36141b78d121aba0d1c6890d5905de85e860282e742f42de415b8146190a017cb65005d055e47c8c2282a3056c0a8414590ee0512088c5fb022103b60ab8c24801f003c0764171890e308a058c6190161053e48089468087010c611413588aa30a2099c2b706f9047e01087a481eb12d425b40eb8472085a06fc851184903663fd8c24812f025c19940d38aaa06da050c49d02e5025e18b868680a3045c328402b8056014400287e10a9e092a028c9ed00a1023e11d85cb161502363f7877b10010146002802b00a2187461387ef074203d2028cc1f005600141d080d900a2307c046802b000a0e843f7808f16a6074c01c8b5f03fa0c32047cc2716ca25dc5a1823b06a5023661083ec80a3014441040798aa60d3c2a5402b80f230a43f7802b184101e603c813300f2309c5b2897718520e6422c8005183e1fbc61080610ca2277c08f8c211852172411d82c50e6e02840bd80df04cd01e66148399000a239403c870d0b3a045c32f814f01d501e604784991852172460f80d901a62bdc16e82d7011a06cc3fd809706b20374057870900f22dca075c879175d037660f84730269034e61083ec812f05dc5d9851314ea07c2047c00506ca05c4047854f08760a7c61381a3183e1f84125408f811e03ac0b887ef03660372047c08f069630a41cc80eb08b211bc226408f82e206cc3f780eb01ba03ac614839908b206fc0b880eb06ca2b945dc81b30fde1eac1a1872718520e6416e85c90f6e025c04784d70602034a0dfc46f089903ae1b2843b184d03a617b83a881bf0c0429a40dd81ba1eac614839908b20b742e4892101be1edc17d82ff01d201bc1e8870901d5068e16b8399038e2e0c0d68189046e2fca0cecaa9168e2d745a1417d915e200c40283ea82e330843f740759ee601d20b4ca630ca9055e484865e8297309c54983e08293013c10141458e220bb20a1c3430692025209dc059008504ce00280610b3904ae30c85ed02d1044616c8470813b41a47ed81450dca245c82e90710506175c118831116621214841867b20fa41fc04e86fa82033dcc6138f870c1a107a073c12b15b101d67bd83fe80a31e0c442403585ae1e3200cc76f0bfd00161b287ef0009002e60f824512cd001600c800b000a30a40158c2080331fec0028c29098e3f6c7e38ee71cb6216c6e88317020208843b484af0c1630843eb8e6f0d06019435b84ab0d7e002c00c800518520e442f98023020a308485e80e7036630a480283910be6008c2638fc7211e3f6c028843b1f121b2c2478fe71ffa24a419b8035093226dc2898074806b41a4367869d210e41d408880351ee63dea088c9cd0d01014680283910be6008c2638fdb20aa18a402889291ffa3f9c7b9806a820b1c340ca819c81cf1c3411780e680a341540f5857514460142080c005185230841c8800b183e11fc16d871f00ee090453582d700b6259c0c18189035a0dd447e820281673f6c0804005800a002c1d2846f0be60414110823b00cd0016610800b000a1eac00c8110812313542628666800b30840d981050e1a2a0c47287550dbe1e8415e877714fa1fec00c83a5001611bc2f98c2101222aa45e88b4b127e1d2c55f8ad90ad20014384817d09aa1314333823d0e8a26e45e587a7042209fc39a835707f102467738e5b10b604cc6e883170ed212bc08287fb012230843eb8e6f0d06019435b80190e1a2a0c47287550dbe1e8425e88391d7a40142f9800b217a423c7ed905501660b5c63c8de5027e3df438585d91ee61a8c0cf80f11fce18a4191892911961b5c34e908720ea41a42ba83210932288c53040b3a0aa3b9c72d885b0266374418b8769095e04143fd809118421f5c737868300ca1adc3868a8311ca1d5436f87a1097a002c35e88391d7a00641d29005217a423c7b98f7b0e161764078862902763e240b5897716ca04143fd800b184226e43868a8311ca1b7c15e87750dba225c53e8019065e0e9423785f30f02238c5a18999133a050c11e8693110a255430980b3179606440c7806103da27520a1cb65020a1dd436f870d11ca0e94005846f0be6308432f89090e9e045c56589d503ae28e438484110832163209dd0051fb63e440f980891fce0c8c49488cb10461b5c82e869d122e421c0a29075157241a409f81bf1bc904ce110810482230e944f5810e8167082c08840678166019c3c34111870214ea082cc2100160b744b34101864602247f340f19fb61b0c35f8fe7098e3f1403540898e660e4c2af40518b9215d419085ef09322dcc2a68a5e806b10ec35e866c804b186423e400b8fde00640058391098e309c3068f731cb6216c61087d71dce3e1c85e908f1fb610ec82a802504421fec75e8e6f15e2024434788470d7612bc50887f10d7e00d4613801901e900d66e8868300ca3dec7c881f30abe3f9c7fe8611006a1c346138b6512ee30843eb8e5b0be62a0c31e805101122bfa01ac24f066a232c411905d200a))) (q (ReplayFast.packedGroup 6 0x1d847b982e70bea07a47c48a111d7a3b142788ee713c20b047bd87d70e1a1fbc72d8683166e046c0598725033e2a0c8478fdb20d21d5417686bd15723f443768fe3200a079a117c46f0ff61c3414d870303660e941ed827904da09cc13b8bcb04160a820e7cf731ba217dc75482e701b60a6c612821d0ff639bc10b87cd0bea3ac484782150fae05ec0778f8918523f1c3f78e5b0d06017c5aa81e9095608bc75e82750ec62cdc773808b023640140e7422f984a1fec61380ef18520a6c10a817b009a1c3438181b310b209e4136827308222f2a112c11b039d087614d8215184e04da10dcc2700a600f42484215984a30843f741cfa0aa41a461484c71fb61eb47e38fcf1fc61c0451a86bf0c22079c4e6897904c2091c0b681a50df6094456640ef910a01340778c250a9e0736386880504960fbc14b41cb85ba05340bd83990bba1c0c0d983db173e0aa413c826d04e61edc3838bcb050a01644af857b04f506f675481f30d46066410a872481df01346148fc71ee620e48348f89184e0a6c82a8dd10bee3aa417380db098e11bc0899005184a1c3427883650852423c3fd84a91cde147c10b8de505a63ac43e685f50fde308472d84f30fae025c3378f7b00be3b9c385882f03d2046c16086c11f9e18a434d8929146a06f475e831d0dce24640f38247043a03bc37d41bd82f609d42f9870303660f6c0bfc26d04ee09cc39f8bca82bb2a0c14d907d05da12ec47a87550cfe14520a6c2c70ab2115c4dd413192fa0ed208dcf890d421f6c08d412f95062a245d540ef834a19da026cc27053601dc02685cb183e0e9407080e3124228a2066c7df123a0ad415f40a998523f1c263821a814b307c16b812d0476172c14682770cce0f6c25387fb12422dbc14781cb1381017e7548b550549013614d80a903663e247b9805f1ba217dc75480db0ad60a6c6f38c27015230942e5823b019a1fec73781bd1d621d845088ebd1d8a423c60f805b02f60b5c008847f025e0b743eb82e70bea13c483490550c761f7c5f687f10016050c77389e10fde396c40288030d060294044872515723f44802804d0a9e040c31083ef0c6e170434d8979017a24a409681e70c7e1be425383ab014d013655d85cb0476033460f805b02f60b5c008847f025e0b740a180c9100a200c1f587ef02561fec847906920aa30a47e3804d0dce2d4c2ac855703822d0c494897d13ee0fbc112897903ce3fbc7f88425085a263415f8156814f0bf45dd404d82f60db416e8143183e04ac16b805b0c760e641dc802914d2137c5ac84a701c6013409882110a3a029c22b80f902ad00a660f830105fe1c24108863f0052075a068cc1f05aa01da066c2dd1746187424f834d0f2502a66108c250fdd029e2d3845080bf309c14d805f00ed02967c48f731ef63e447378dd10c760b6203fd0550b06073c0a681e680bf307c613847f05e205ec14d805b0b96017c16b823b025d017e178829b0366307c07180e11242172c61288830482239c5c280d915760bc40bd8be90536309c02d83090536307c16b82f1184a03644418241170a309c14d822f061a118c5f48abb183e11fc02f83a5184e0a6c1208c1f00b60b240e6829d10ce0e7c0c8857d15e60a240f0405f8aae15645a980e301c2248409b85cb02f6016c012807f01c603844908c27026e172c0bd805b022618fc07d881702fe26bc1e7805f09c6057406680ee80ff01fc54184630b96307c23f8abb02f60a6c02d857d00be2d0c4018303047627dc3e2826302b61b4c05280bd0b1e02a45c080d10616029c182857f06320fea03fc07f02ba27cc18980ef09c50c36613829b183e30a408982dd0c7d0c265ac84e101ae1c2403e82e503ae158c14e88670cfe24041cf81910afa2bec3788b0d16261fdc3be412f8b1223ac09740ef81de0932117cc25045e181c2a7824a845f0bc46148c270536307c08982dd0c7d073e82a84c7023a079c117826080df30a4037809f05fe073c07d858685ef2f6c59e890e85e330845c242818a4a0a02173c0db0345080e834905501161eb44948a350dc2172c1738177043e0bcc176820285df30943fd42ed92f212f446d82c90e250b9616488e903b508be2698453045d02266f38ea91ee63dec7c8819f0112189c17281f31bfa37ec1148785130d065e31981f305ca065c31342e7a0aa022c7bd87ad1f2224a40e28a3520ba1b8448c81771fc60bcc7e7817303e6175c0d28b7685cb3dcc7bd8f9105b109fe3df827f15710b7e18180a314360f4a13fc093064a094210ec21d04fd0b6616c86a285b70b244fa42d983e60b9c05a41978452065c2ea42b9882a123c0cc81a505722782133cdd1183e379413342d5874a038c070845a85a7374434242d1865a1b8a161c4f70a0a1382128cea90ba21e5c12842c1904e176215bcc250ff50ace2f9823b0b960e9460042a589e2254214fcbb510510a6e61180d8852f1b4c3cc4281854a193a13fd07d12f2130413ac2a71065099e41c831c84a32cdc2788092849f0e6405642478dc21a9a020c041049908f624e85750eca1edc49a4239984e307c0098094841309843ef86cf03e607d60bb80b303e9077e1058207041a08240ef41e7946a421c2eb86c1123218a482e81e720e218aa117c3830929085e10b8316844310842138c34838b41540e242058c221b9c367870115dd) (q (ReplayFast.packedGroup 6 0x18743098619195a11bc333908f04421fec0bd87d71cde099410b8eb10f9a12bc0f48a11037e396c0ae868300c63dec16080f11f22007412881dd1f123dcc14d8023184e013404e807f01de187411087d71d5237442fb8c250b9617cc11d86670ff639bc10b8eb11dce2a0c65681bf1cb61a0c03180db0f9a12bc17383f103d2284416080f102f6057413284a9094e1864237861303be423c7ed80991f8a40140458f7b1f2241a482a86290242080c7e789490b0507760f9872501662ae430881dc803b08ec00b801d0b0e2cb2128ca83070a0e2435e84e5044b0b243aa41bf984a1fba077c07f047613c40118a830b9602747b9804d1f120a6c6e885f71d520b9c06d86210c3a3094773908f0e1a0fc4802822102f61f5c1128ebd0ad60bbc2578e6f03d2284410b8eb11d8a278416081bf054e09d44c78fc50cfa0ae472d868301dd06fe7c48f7309e201fc04e8023009a3b9c14d861d195a30943868221044a3af47548dd10bee0b9c1f882ef1cde085c7588ec513c23dec7c880db0ad612bc0f48a1105821f5c0bd9005211e188411d85cb20d2415451485f304a2396c0ae86830e4a06f40cf82630d823f440df4251984a1fba112c54f184a181c125422198422e120eec6cf0dda2bba011c07f0b9602747b98f89184e0a6c6e885f71d520b9c06d8c291f8e08ec30e83990c261864773908f07e2094408f846f02261d0c2f981c50952008c73781dd0e12085c0bd8eb10f9a12bc0f48a110956026475e82211d8a396c3418224813308ec13285f3036605fc12f809903e2016414784ff0ac21a7a128cdd10bee3aa41738f7300fe027477383f1009a18748478c2904763f1c7c48c270536036c2638743038a39bc10b8eb10f9a12bc0f48a11095607743eb81c91d7a3b1415c82211cb61a0c80280ee844330943f741c9847630a4612870d073205ac0ee817b04ea11bc2e5829b11fe2fc40d9817f03920f6c12f8a890ac602643b38805114621fc490870912ae01644098af283932fc461288ff047630a4386839902d607740bd8275095211bc2e5829b02fe0f6c4c7825f0592158c339867f014602644018881114621fc15e89210f6e27dc4ab876f00b224945798af517b610dc58e8bb90392151c114821482ff17cc0bf40ef9d522cdc08d8fcf01dd07766128c210fdd071661287fa81df41a47c48c2720aa1b04314869b125228d40e286e120ba05dc48c82f30dce05cc2eb81dd210d01fe14d804d01de02743fa8c21184a13c47b98dd10bee3aa417380db1cb60c5c3e685f51d621f5c0bd883920d23e2461390550b9616ac30e859f0b52184c30c908f0ff63b9c73784af0d0607a450887eb1ef60b047c8826504423f6c078846f03be094475e80670e4a06f4131819f01663f4437686111fc628d4370900502ca417412390710506175c11882f31666420c28d82610b06069437d82570dca379403f8fc484a31c34610817b06721c0c0d9877b15ce092c33f8130844301340778c250a9e0732077c09d01de05ec61485dd0b5609947e38f73184a09443fd829b01de1f5c7548dd1013a1fd472d83171d6239bc3418b550ec63dec7c48f911dce30a40bd85ab04ea309c02686130c3208840de8fcf0e4a167c2fb80db0f9a017c50882b909e20b9c2fa81e90956423c41c9069200a3af47c48c2720aa3744263846f0d821a6c3148929146a098c373891903ce091c28d82610df601fc0d28de50ced099615182be844b0a6c3eb8ea9166e30a40bd82751ee6401411242639d7a2ae4133862d0fbd0886614817b04ea1c3438181b307b609b415482a3185209cc1cc8bcb041a1c245ce822106021ac2112cfc71f120ae41124251813a1872117c5d104c204bc389421d985205ec2ee84db06021c34381850303b601f404f8423057624aa10acc29071a177455687670421077683e907f0a46149458b827e839f309c1a3846f0ada287443483f707ea04cc3c340ef8fea308204ec09d0475031604f840d0651027644285cb042a07740628fc520aa03bc754829b1ba217dc612821d0ff639bc10b8eb101b61f34613804d039e08bc3b08f7305ce17d40f48f8914223af476284f11dce278416080f11ef61f5c3f78e5b0d062cdc08d80b30c221c94847817b1fb641a446d81790fbe2ae43768a350dc2401404e41dd818a3f1482a80ef1d520a6c6e885f7184a08743fd8e6f042e3ac406d87cd184e013410a81cf045e1d847b982e70bea07a47c48a111d7a3b142788ee713c20b040788f7b0fae1c343f78e5b0d062cdc08d80b30c221c942378a83211e3f6c83482c90e261d5425e86cf074a17cc03386bd15721bb451a90050139031661380ef042a073c237817b053617740ee80c5043a0a6c10a8c27009a03bc61281cf045e05ec13a84c70bba41547548dd10bee1fec73782171d62036c3e687611ee60b9c2fa81e91f12284475e8ec509e23b9c4f082c11ef61f5c38687ef1cb61a0c59b811b01661c940cf8a83211e3f6c83482c90eaa0bb435e8ab91fa21bb47f1900503cd031652c8b9f07862dbc06283a283bb0a6c61380ef184a08540e7817b04ea047c38487ef08de1fec12882c905ca296442c826503ba15642ab83cd0786288c533857b1319094614d8c27009a03bc6128215043a073c117817b04ea131c2ee90551d5237442fb87fb1cde085c75880db0f9a) (ReplayFast.packedGroup 6 0xa7a001c0130c1a3dcc6e885f71d520b9c06d829b005220e40318de501d21f342fa8eb106ca2d9461287ef18421f5c72d8a1900be1bfc55d87fb09e63dec38587f11f8e20bc80281b302f639bc471800918521774847906920aa131c2788ee70c4e18cc7e7869b125201240418ebd063a1b9c0f3907d20fe0084291800314ee0b92024cc25002600a41b290051852131c41c8b650fde018c6f28dd115761fec2798ea9053603a475885f701b61f3461087d71cb6286402f8fc71ee63dec4178e6f11c606cc77386270c663f3c34d892909e2183417385f50dfe1c2c3f880090bba423c834905500fa079c7f186e71fb62b7c0248ebc81071c34041404997d22aec4bb8b651526256402481530dee1f1c1bd89d50d221a2c1f5821303c6294a03ec17b0042000c25e82e5041e1dc403e408391fe1812001d07d20fe2c5c58a8569162626b4386822f0e720af400187f711f6139c0d484bc80fb1a2c32b40638536004c0318c250b9611cc1d28b65015600a4009829b00c630944028b65074a11cc38685cb20d23dcc82a8dd10bee3aa417380db00fa423c041817b0fae3b9c1f887ef1cb60c5c75887cd095e1bfc05086190c2617e473786830fd63dec38585d901521bf407890050c5202dc40085a50b360574367817705e605cc2eb9087146a24a405983ff00b60b5c4c081df044d02de03183a5021d02ae0d0824514520b5c159823b017617cc36a816b054e129c14a87ef11c618fc0c88c2115f205ec40080ab0dde2b740798b6909b102ae027812881530a6c009802900c630945b2807d010602842fc897702f61c342e580ab158220042d28b4311c602a4549895917e2054c05b81c9005102de1f086530e9a265c5ca82db0e7502a61d280ab0142184c30c829b002600a40318c2516ca01f4041817b0fde2b04471880106da01046e885f71d520b9c7b98ee707e2036c72d83170f9a12bc37f8eb10fae17e473786830fd63dec38585d9211e41a430690551fb6401405440ab80c60e9408740a180c60e942e58430813b2d9454b814e81071fbc610407d8e1a187424f85b716320b24474846b0362154c0ea867f00f9018e0148013053611cc1d28c250012018c041806300520a6c0098c250e1a0e945f48b6515761fbc61082f503661c0c0bd836d109a076c394820d0116085404e81250c32169c10e409d82f60e9423985cb185208540a683b308a628ec594866912de2bf2041c2d704760d9405d85f30daa260450f84a3010606445b289770fde1fec5a18af318422d3c5cd8bd90366177c06f83e906d2194a045c3b70672092a03ecc2102f6172c24f8a27164a21bc18180d707e604bc03e4063874a004c14d895917ce022c14d8013184a018a045c23b0be6128c5b2879480c72aec40287ef0f8e1f245878c2105ea06cc0318c2880530a6c60f8c250142022c40288030b36169425384a90c7e00a404e817b0b9611cc08a80ab183e0b5c05d800f14a2187a055c4a90206086404c408b8116172c1d284308143022c1d2810e8133003c4904029853602740098c2501322d943f780a11582238c4008029185102860458c290732043a04ecc2518421fba04cc08b0c3a17cc1ee408b983e004c14d836516ca2aec61287ef02be308447181b3100605ec04c8a83076e210c12583ef10aa172c10c86d30b821cec05e81b5011625dc0af83b707de200c42a824b0b821b4c4218a8316ca1fbc61081b31576238c5a187fb05ae2f9c1678153155e018c11d85910cb616842f088b0811711cc2f9808b17d222ac225408b8656003c16581f107f20304045409986ca004c5b2829b157630943f78c210366238c6148028811702ac26d40638bba05ec16b8abb17ce0b3c5d68191047609d4031896f04160522031c17b040e0a02014cc1f017611cc1dc8c2102f60b5c11d82dd0be609d40078a5100522d62020cc290a36134c25f811d08a61ac2010c67f0cfa19e407f864a803b17f43af4013803a13b414d8c27003a15d40318013064211bc026818f035601fc2fe82cb0c3601a424d834306f2008a009c02100263094020407f835a0282020c54f0399004e14d8c27003a018c2ba8c1f00b6004c03f808b0c7e0c845718041120501fe14d801d00fe018a045c1ad014101fe03f81af035a08e203fcc1f002601fc05082d7184e307c23c805b0aea18bc09681ed154602dc3db407f8c7e06b40504063984a11aa023c2fd0421008614d8021003a30940238c250fdd011e6108801184e308400b801b0e12014c2ba84ff0ff50086614801d184e0a6c010849904d20ac402680fa80430084612870d1852177400e8c27053609a4023809f00fe05ec153827512562b1c2b287fb00c501fe6128c210fdd018e3a2813a808f0a6c61485dd003a309c2a6806302f606ac108884f062a30a4613850108de01fc4458047047901fe613832108de26dc061823c80c7309461087ee809b309c2ba805906920502010c29b183e0b5c6138c1f08f2309414d805b003a01341578063004206ac108406398421fba010cc290bba309c2ba8021062a0c045b9824d047a03941cd8ba0809b307c00980e10c7e12740268c210fdd01365b782cc8047153441a8210803b013400e870d1849007614d8c27013a01fc01180ef0be63f6c11d85cb1ee601348348f8920aa37442fb8ea905ce036c6128ee707e2)))) (q (q (ReplayFast.packedGroup 6 0x29ac2f982d70a3e10440b840258ff6308c402880300221c0c4418387185211bc21d83990b9e1bdc1f589f9049608640ad810904ba05bc3db8449089e1574091845706320094099890e80b330943fd80d1184500765f4800315523094116801d00b2017c4bb8b650f62020c424405f8006007c61280d918460e1c00e87ef1852016402f856f00221c0c2378347073210a42e785290b42086c04381550766246c44d405f91fe220c00880d51552191c37b8b6301be12345978927148e1fb202cc003184a0e1c61480f5085100766128003070e30a406c801d1845011654181a50d7a089442b403f8b9e014c02c854901d602e402281190a6900f66148463026900de7e78fe303821c0419b86e503d60b4201ac0e103f1007660f83b9017611cc2a480e30c71005e00b801c804304cc487401f984230943f7401d803e1d7c63c858a8027307c3a18245013100266e88de505a61e2a001c00309da0a6c0098021000600f40318b531ee637442fb8ea905ce036c01f856b0bea3094004805f0fde396c18b8eb10ec21bfc75e8ec5211e06ac3eb818f09e2401421590550b9612642f8823b05c21f3c77382b70a1a14444f08e6f1ef61a0c38585d90e4a18cc0cf801d03de073200ecfdb016600d42ed801d1252099c30986190e1208447e885831fc6079c4cf81b3006e075a031c01312ee270c02fc29b000600f4020c49700fe187405683b100f100fe612801300420024045403d802630940048c2116a20ef2004c003093241546148041098e3f6c7e38f731ba217dc75482e701b60a6c00980030042309401e80090fde396c18b87cd0bea3ac401f87610dfe12ac35f8ebd1d8a13c441c80351bca1a34501806b0f5a18447bd8a190bfa063c84787d702f61774215860d00c62d4c3e782490a1a3b9c15b872515be39bc3198fd10dce1b9437681eb038e41740f28167049e0b844d1832d080e017a031c9771385017e49e8f86807f000c14d803d0356004c0108c25185200243f7817b0e1a1c0c0d9896500921fec3558215078e272c5a9803e809309b413e88588083000c24c80030536004c010803d009230a42ee87cf0a1a2d4c0bd82490bfa272c1808c25008206ac0c787ef049e08ec17086130c32007408e89a30a1e2dcc384846514ce06cc3254049802600244bb89c2808306ac0c787ef100a25dc0bd85dd0e1a220c38181b304b625940518ac90ff601245a9804115cd01262bc8af7170e1c2401b877a808318d44e5403f92ee270a004cc250536000c01e817b1852177424b85670362154c06987bb0a4e1fbc1b6811107c61194004403d984230943f74021800600841d285408053153c12540218026008460f803d08e60a6c00180290b96126411f85ef074a036401f801305ea00a201fc2e917fa0104384803e8083307c239855b00d20c7c31f403f82f625dc4e182f5058606cc3e784ef03fd00f614d8c1f000600d4612803d002607bc303824a807b309401e801300420a6c01480030c3203643f78c1f093230a42ee817b12ee270c17a82c303661f3c0c5836d09de143c0ff820b042900f60018499185230940098021053600a460f800307221fbc11f8c290bba05ec4bb847316ca2aec4e182f503662d143e7836d05fe13bc31f80b1179100a66128c210fdd0086001829b0042125c2e581b90c3a0e941b5824300f100866128c210fdd00262868c290bba0db4287811d07c600fc10a803d0929000e7b98013053641546e885f71d520b9c06d9069005220e40318de501d23ac43e685f506ca423c00185cb00122a0c612870d08d61f5c80287ef1dce396c2578a190dfe1fac7bd870b0bb200840ca816d043e020c47a87550a5a1c9433f82c9047618240cf808d07b605e4360820b055618a432e82088043002454180290536004c1b28003184a1c342e5897708d605ec010823b05da3dcc7548dd11072018c6f280e91d621f5c0208ee716ca1fbc72d8a190fd63dec2fb80db0f9a12bc3858725033e18cc2788ebd05ce17d437f85d9100632b44029005211e41a482a816b0ff620045a1877f11c62b7c5a78fd102423f6c54989590c8e0d1408186d30de61b7439d82eb16ea1fe2010cf731ba217dc75482e701b60a6c014883900c6379407487cd0bea000c77384af0dfe3ac40048a8300260d94612846b0fae2d943f78e5b14321fac7bd870b0bb22014802908f20d2415447f809d0dfa17e401080f11cde18a431386cf0c6607d2020c0030b960e9421840218e1a41f483f89ad097a2c4c0c984830e2500267e38f73005220e46e88ea900c637940098365000630a461287ef1cb6025c00484f101063af43468a031ef6286414d8c210fae172c1cc84311dce1c943198fcf0c32184c0748eb10bee036c3e6805f00d605ec11d826505ce17d437f84ab211e41a482a84c7038a28a402086c10d362b7c10240099f8e3aa414d8dd1005220e40318de501d23ac42fb80db0f9a004c1b28003185230943f78e5b143230843eb805f1ee63b9c3f5806b1ef625dc17385f50dfe12ac1cc85cb211e41a482a84c7001207143608e6f0c4e18cc7e7869b0c221b3c0bb82f302e6175c8438a35200a24a2004cc29097a25e44ee86790189000e009836512ee2d94014829b1576000c54183b7184a1c340048805168611ac1f7877f11c6092c0d98b4f02f61b4c39d87f909d6) (q (ReplayFast.packedGroup 6 0x1a0c3f580891bce00947e7806305ce0fc437f87f1008a24a419b86cf183e016c16b83b908f218748478c25195a05dc17981730bae421c3a3803d05ba029455c80e30c7e02d449080a68043004c2cf8be707de218c56889e715fa06441448021053101263fd8c23183e0b5c5a181fb100206240a1803588f20322003cdd10bee3aa41738f7300123b9c1f880db0006187461280230ff6308c73782170f9a12bc37f843b1f1228442788eb1000e3af476289e105823dec80286470e1a007c3eb852f20d2423c30986190b9e20043f78803100a396c34187250d46067c0228035069625f402c8b2b13ee2ae43798fd100c624a419b86cf00923dcc7738ea91ba217dc10b8eb11d7a3b144f08f7b003e1f5c34187250d462ae47e886f3184a1c3441c8003007a3f1c54186490c420d14369895b0f42246446286f905f237945b889e680931d1c84385d704620bcc0b98be707d60fbc4ae815b02120aa40998ad10f8a279c57e82c903220a2427d890f020e2f2a01acf730006002430e8c25004610ec7c48ee71ba217dc75480db16961fec6118e6f042e1f342578a1109e23ac40038ebd1d8a27847bd801f0fae1fbc72d86830e4a067c35188051006200480286470e1a41a43098619195a173c5a18bb9005200d42d383eb0b5a27e41f7824b04321bcc0ad87b70212002c09985350866243c06380cb07a500d66e885f71d520b9c77383f101b6308c73782170f9a12bc37f8f89142213c47588ec513c20b0402287d7000614bc30e908f1f8e3f3c0318929066e1b3c0bb82f302e6175c8438747006a099c01e4029833a1c3449f8a830c9200a41a286d30de6256c36e88c505d628b45e38a2a807b1b9c5d3403598460b740bd82750afa11e401a80c8800f0024612870d00061fec6118619195a173c00f86f7000e220c1c387030366200c40283eb13f2092c0ad81090aa209cc1368bcb04162e7400540078006002461287fb1846007c38688ff0c26186465685cf000e25f44bf887f049620042b186070ba605ec1ed804904f20aa41398bcb0b662e74384830709961ac2003c00900062d2c30e8c2500461fec611801f0e1a1bdc47f86470c26186465685cf1686200c0ce857d100220145dc8b0f00ae2d8c0bd806f11fe1c3437b8b63100a20045f8864700062d2c451887f118a248c4998957007a2c1c57a82130ad2151456882bd0336214c003848c80df2c642b186b907b6215c024823304e60c041008b9d060e1ac202bc57d184611e41dc82d700b6015c0c482730f6e042404f80c8806b308c02d847902f6184c30c8cad0b9e10d41a487b700de00d41378127073d01a661287fa80c7131c34d4023804613b202fc607049501662e78f9d1f3e06640d288f1026626244124045898e1b0201fc1751721008e0118009184a000c00f803f184a18744be86130c3232b42e780450e1a25a40e6897f12fa0fbc1d68977069620044018b2b0ae2288c1f586f302b6042400581330a6a10cc5d24045983e10f406c403f8ff6308a011c4ed003e000c5a580090c3a16146118c2516862ee43a085f10b4e008a01ecc1f0e1a19e43b881a702162a24135800b11862512011c18f02f606ac13a8022801300241d280ac803b30a401e86d3003a25f4125401d985200f43698b4b134219cc4018102801704241ea8a4b07a100260018009184e0d9421d4009910a3dcc00f801d00c6308c77384f11d7a3aa46e885f71cde085c7588ec513c23dec02c80db0ad612bc385800b107230940018b4b155201a400480930d4602cc6f282e70bea1bfc2ec80f10be611bc1d280670fae3f6c834807b184a3dcc00f801d00c6308c77384f11d7a3aa46e885f71cde085c7588ec513c23dec02c80db0ad612bc385800b1072000c5a58aa900d2002404986a30166379417385f50dfe1764078870d0be611bc1d280670fae3f6c83484c7023e104401f908f08763e2402f8fc7008a2ae47e886ed1fc60cdc802891900f1017e001801f003a016423780630be6308c208803f0876423c7738b4b155201a4802805e80f730a401e86db0d7a04dc847843b1f122ae43768337200a059403cc747048e095c3f78e5a807f308c2f981b10ada00fc27f4069984617cc1d28a6b048a1ad431f8b3908ba2d0c5dc4063984a1fea02cc0591109009e5f987b7004e01ec11b4059984a000c02c8c291506153c5ee880880b32f9c612801d00062aa400f846f0ff6308c02c80630be62f9c554843b16ca26140a982cf036615b401f87e70f3d018e0318fc71642153c446824a80c7007c00e8003184a1fec6118ee715520164802852b0be611bc02f908f01a600fc0e7405f9f12007475e8ea9184a1fec6118dd10bee39bc10b8eb11d8a0b4c60f88391bca1e2c7b9811b1f9e131c00e8ebd1d52000c61287fb184637442fb8e6f042e3ac476284f105a6307c41c8de50f16280c7b980db0ad61d84035869b05ce17d437f8f7b0e1617643608929066e14ac00f87d7085217cc2e790690fde05ec0a684c31cb6099413386e712321d1c12386fb0cee0e141c4891d023a054202cc52b08de0e645f38a1f048a0ee40d0805b03221edc16782f70266115c223401d803a2212012cf731ef63e447548dd1032d007661287fb1846007c00183871852004400e81cb183d0076612801d0ff6308c00f8003070e30a402d8059004a) (ReplayFast.packedGroup 6 0x21b41cc88e5088a237c48088a7003a007c22288a7120221b446f8803044611e44728c29086e110c003809f015e0f5403988ec803f0a343178667004e001a00ec2d70256016c1cc85b90b6a009c2f28291088e2e74433401982f60b74479805b05ae010c1438bf104460ee443685cf11ca200440189b9003209043888855005e18bc4fb84f90002255c5a1804b124e2d4c4b7401985ae23cc4dc822305ba050c0bd805b00860ee423c85cf07321114453801907720e6407185b11242110c309812b00b611e42e783990cce16b42f28291052618fc43388ed05f6257c0a38708803300bc146862f025a199c251828f12422bec10589c103a225ba005c2e3183d002612087110c5e27dc024400795522d2c4728049006a27dc57d86d116062c0407e82bc800700240018007184e187421d4007984a001c60f800b003e01a4611807714d60b7431f4007807e1c346e885f71d520b9c7b980091dce0fc430e908f001611bc3098619195a001c6148a83000624fc7e28b4b01b6007c3eb8aa900463e2400e90690a5e1fec73782171d621f3425786ff142212ac00c80071f8a37442fb8ea905ce3dcc0048ee707e2036c30e8003169630a40058cad155200743fd8e6f042e1f3425786ff095624fc54180231f122844758852f20d2007c3eb870d1072423c23786130c321fbc1c38e5b0d061fac7bd80f1006225f4802824b036608643698b2b0f42077c01085f314d6078402d80bb05ae0a241898a5102e2274c31f821f005100866f280b5004a02cc7e780208063000c004800718520e1c3f78b4b001632b423786130c32007c4d0867f100217cc0ef809103ad006675e84f10be6077c762806713c23dec0788f9100320d2c4be900500620b4c39281bd01663f3c0108bbf0a86092a00ccf7309e23aa46e885f71cde085c7588ebd1d8a27847bd8f9101b61f3425782e707e21bfc25580f114220ae423780670fae20e48478fdb1506000c3cd835b0d4a396c2be8bb910021a0c27f86b510322d040de805d1bca099c01b81990d7a00642c5403f98461fea018c46f0be6019c535805b0c5a0cac0d0813914da03e41b98561131900a6025821080433f6c7f18929066e1b3c2e5817705e605cc2eb90870e8e24647f78ff10faa1074010401d80062d2c0038c29127e2a0c004861d001632b4554802308de007c11f85750bde0c843f1804d031e08d43db871506f21534285400b984a001c614800300122aa430c86130c3a00fc02b800718520024802870d1ba217dc75482e71ee63b9c1f88003169624fc541861d1552008c7c4908f100a184c30c86211f8a036c00f87d7006239bc10b8eb10f9a12bc37f8a110956002c0038003003a13b2005d0690a5e191c2a7880909e217cc0058ebd002e3b144f082b91ef61b047c8802906960164541805b0342287c02a813303221d543898bdb17e901661698725037a3f3c34d8929066e1b3c0bb82f302e6175c84387471232172c0bd86e704ca094455c4029900600a202bc7fb184500fe02b8c1f169624fc541802308de016c01f8183048a06840a1831902660dda02bc7fb184500fe2a78607049500c661287fa804720b448a400b80be3092003c003001218740118c250062002c60f8007003e016c03480770be6104453582d701c605c404a40318ff6308a011c43b184d002e00480030c3a015c612806f1ee6000c004861d184a002c21d8f891dce37442fb8ea901b6001c3fd8e6f042e1f342578a1105ce0fc437f8eb120d2007c3eb870d1072423c309861907223f6c2e788010fde200c72d86830fd63dec1608f9101e213c442285f300463af439281bd04c602cc3768337007e0d2c4fb8059200a08640b28747048e095c16e81131bca07c435a863f006100fe7b9800300121874612800b08763e247738dd10bee3aa406d800715522d2c3fd8e6f042e1f342578a111d62007c3eb87ef1cb61a0c3f58f7b0c32184c17383f10dfe0b040118725033e13c42e788450be6098c7c881bd1d7a11bc1c881df023e03c440090690e1a20e484784c71fb62d0c2be8bb90f4e13fc48686b5168231e402e8175007e37942ff876f0d7a00dc7e384d10b2d01be3fd8c2280af10ec613402388de0e440ef811f0b9e211400188010ff61c3447f817f004617cc2e7884510022aa41c8857d17721e9c486885718f20a2c01f856307f22c2445288a31531008e2b888810ac60f6a010c929066e1b3c0bb82f302e6175c843874702ca05ec0668ab8801730943fd8007072217bc405840908de1f8c00486190c26007c1c08575184a1c3430e80031552002c010880104aa23fc52d8186804311bc19089cf017a202c5a58915021a2714400863115b60612005c007072217bc40583210aea007c11f846f0b9e013430d8343075e0de41e080bf077e002a003c00300121874003843b184d001e0018aa9003e00240018b4b0c3a309401185cf108a001c024897f12fa0d2c3fd8c23183e0ee423c843b0c2618644018b2b0042007c2e788450012000c5a5861d184a008c3fd8c23000e307c16b880113721f7c024897d100621543f78e5b049640144bf834b00b611e4737843b1f1214bc83486130c3232b4587887f0dea3f1c02b83eb02b6042415482a3026609cc0ab890f1796114c38c870880af37443eb8ee71ee617dc75480db042e1f342578a111d62))) (q (q (ReplayFast.packedGroup 5 0x1c613860d1f0e3dcc6e885f7184639bc10b868f03460fc435d9005001e06040ca846b0fae00646148fc7095612f45d79069087641543f78e5b0d06021430784af0202011431486cf02ee0bcc0b985d7210e28d449480631f9e01d403287c302d61e8a00cc003184a22146118805000e309c4bb8cad002e2394541854100c225644018b650a9e040c1f08651068a27a442a8521028a2a4454589db0c7a197c4ca8a3303862b2c574400f8006001c6138c25002e221430e8c2312ee32b40078003184a308c4028017000e00644428cad0a81003e6148baf00c225645b2814b07c219443f78c2105ba1d0c51e800f158224845a182190496264c1a84019984e25dc030880316ca153c081865113d2215431b837a802f3094001800518461fea005c9770775001e61280030016001c1d08005184623943ff400b800e000c61286b311ca2a0c00c8003184a001c359800b11ca2a0c36f854f13d2004c60f8479110a32b400b816304321c440a2879d0c7a29f432f80bd1002308c12a82dd147e050c02d89c1137229c4490804701290066610867d0a42308433e827116a204c40fb40178a9e092a009c7e10495002e0028c230ff5001e003853d185100264bb89c2800f30940018009000e1fec6114009800a308c3fd40078006001c43c8c290fde200c4028c2107d60b740048c1f0286016c16b801100ee1fbc61087fb100218ec60f84790732239407080e30c7e248400082fb04961b4425c80cf05790026402880307d621e4472870d0882092c4fb844104b21724258839901be03b40b0822b0efe0c0c5db87f7186e1fe451681d9151a0b7c4ca8168800f006400e8ee71ee613c46e885f70006001c75e81b70016379460f883901d21da42fa81050fae423c7e38c290fde1fec72d8e6f027a14fc80286ff1ef601ac2558045027e1a8c0098b4b18523f1c7b984f11ba217dc00180071d7a06dc0058de5183e20e407487690bea1fbc72d813d0dfe12ac3fd8e6f0fae14fc03580451ef62014802870d11ca423c3518fcf00c624a419b86470a5e2aa421d80091f121d1427690690d9e05dc17981730bae421c3a3803d157206640d286ee80273f3c82a806309da18a44949069146a1b842f9801702ee004a00ecc230ff5006661087ee802725e40fe400b8006001c0058c290772004a005cc2907720e6416e870d050e2394400880300161ddc3a8865f13d2000409c400b8f6e0af436881f7000207c453689c1151219fc0c64009820a1c344728891112622544f482bd10a624cc0734007801630a45f8801905ae088c5a588031552002440088f300b60b5c021880318520ee42e7822308f2) (ReplayFast.packedGroup 4 0x36610803b03a500260f887b705f900160028002800f172c006400580563092001c23b184a000c61087ee800700140078003184a23943ff4005800630940078007184e308c002801117ce005c0018c25001e308c0088005000e309c030800916ca25dc32889dd0a7a0062008cc23008200266118003184a00140078007184e00242f8818f00220b7400f8229004a16642d4801315ee008460f82d7004602bc5b08b4d003a2c1403882ff0c7e0372009c0031846003c2cc80070012309c0088499031e00146148a8308c61fbc0f7801d02f61ed400984dd09d2307c28882d7002a2192012c01f0452000c003800f184a308c0048c270022126416e818f0be200143828c291506118c3f781ef003a05ec3da85cb00da137400981af0a22307c16b825310c9008e61182d715ee2e1c384804f099e06ca010cc23000a21e44728c2705c61c3427d81b308822a4c32f802d0496045c2be83e6803f000c003800f184a308c6138977000a21e44728020801300145f380088023001443c8033003e2014401824b10aa0fac25c8b49017a2852004cc2712ee00144728061002225640048b65157606ea010c01100122d9432f8b9500a1007e5e0817c803b1acc303889e803330a454180f6802f2aec0a9400f984a1fec442861d211e3b9c6568017184a)) (q (ReplayFast.packedGroup 3 0xe94006800b02d6186449080090072309c0e98b6511c50026002823b18420b14004400d874a0042004c3db001204cc610801b00a60034105803b0aae056404040178ff6309200ac00316a6074a007c61d074a17cc24f800e8013000c002800880270ab4001400b8016043a008c00b0861003e23a800b86ca003c4bb8c250006270c00587fb0fde2d4c6118c2110022bac00280070b960b140bd800d03a600e44908b590f9e035c108809b011d003e0078c27184a000c3fd8c230fea308400880098f560b1411d85cb12a6001c16e8b5f12420022008c7f5184a1fec6108c2300060b144088800801f309400287fb1845) (ReplayFast.packedGroup 2 0xc25001e00244be8abd0002005c61180050006001c0068c210fdd001e6138b6516862d4400a85cb184200e4624817b000e03ec46d8b6f1242002a006c01718460b7400b8c230012000400187ab0635002e6108b5316961f3c28c8b588013092c0048c210fdd00263f782190026005c61185cb0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880040020000000080020000000000800200880100004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880040020000000080020000000000800200880100004a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880040020000000080020000000000800200880100004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 76, 87, 91, 101, 115, 157, 171, 205, 218, 231, 235, 250] 0x4000880040020000000080020000000000800200880100004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j11.mp hpred)
