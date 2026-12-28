import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1358ba)) (leaf 0x3705e0a013a2684601c)) (.fork (leaf 0x3303605c0a013425044) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x1622bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x146685508)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1b235469895)) (.fork (leaf 0x13623445883) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x12fe5827a)) (leaf 0x16e2bc548a7)) (.fork (leaf 0x1aa1642a815) (leaf 0x1e23bc758cf))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21d432855) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x165ec4298)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1ca19422825) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfc5f13e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x139842)) (leaf 0x1822844f89d)) (.fork (leaf 0x1a21842884d) (leaf 0x1de3b4758cb))) (.fork (.fork (leaf 0x102131) (leaf 0x1ce35c648c7)) (.fork (leaf 0xea1cc29833) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1488e0)) (leaf 0x16a2cc51833)) (.fork (leaf 0x1021842f851) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13b66f280)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f23d4798d5))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1ec3985b) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1538f6)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d21e434865) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d639c728e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x1328b4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 28 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(prev h 42 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 36 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 51 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 39 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11862926c)) (leaf 0x13e25c4781f)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x19a324628c3)) (.fork (leaf 0x10616f) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x14ce92522)) (leaf 0x1622bc48831)) (.fork (leaf 0xc217c2b84f) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1b235c63857)) (.fork (leaf 0x19a2744680d) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x13666527e)) (leaf 0x15e2b4558a3)) (.fork (leaf 0xee1642b817) (leaf 0x2023c4768e9))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1dc33857) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1706d929e)) (leaf 0x1722dc54839)) (.fork (leaf 0x1ce19c31827) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x110197) (leaf 0x1025fd3f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x13b8c6)) (leaf 0x1c62cc51883)) (.fork (leaf 0xb615c29813) (leaf 0x1e23b4758e5))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1a232462889)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x15e6b5568)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xd619c31823) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16625449883) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x14167b4f4)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ae35469853)) (.fork (leaf 0x2022043f861) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x15787e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe21b43584d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10d613424)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 29 6 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(prev h 44 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 38 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 49 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 41 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x11562326a)) (leaf 0x1be2844f88f)) (.fork (leaf 0xde1442780f) (leaf 0x1ce38c53867))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x19631461883)) (.fork (leaf 0xde1ac2782f) (leaf 0x1de39c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x14968b514)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ba1742a84d) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15a2444688b) (leaf 0xe3dc037e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x133e6027c)) (leaf 0x1622a453889)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3bc738cf))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d636c6584b)) (.fork (leaf 0xf21dc2b837) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x14e8ec)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xee1bc34867) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xff5f73ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x13a8c4)) (leaf 0x14227448821)) (.fork (leaf 0x1a615c2a853) (leaf 0x1d632c5586b))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x10d1c7)) (.fork (leaf 0xf61cc31853) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x15a6ad292)) (leaf 0x1e62ec59893)) (.fork (leaf 0xce19431823) (leaf 0x19222424809))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f23646a899)) (.fork (leaf 0x14224446889) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x13de744e6)) (leaf 0x1622b44682d)) (.fork (leaf 0x1b21842c857) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e234467891)) (.fork (leaf 0x1021f42e83d) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1558fa)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62744d81b) (leaf 0x10ae0e264)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 28 7 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨(up h 39 [40, 55, 7] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(prev h 43 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 37 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(inc h 48 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 40 4 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x11c63126e)) (leaf 0x3785f0a013e2584701e)) (.fork (leaf 0xa213c26811) (leaf 0x1e23a473869))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1021c434831) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x150e9a28c)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xbe15c2781f) (leaf 0x5b036))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be35c63857)) (.fork (leaf 0x19e27c4888f) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1386694d0)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee3cc71873))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021e434839) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x176ee65ca)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd219c32849) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1101df)) (.fork (leaf 0x1722644a889) (leaf 0x1318b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x12be50278)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1da3ac668ad))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21d439835) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1626bd296)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xda19431825) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x13a2644a893) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x144681286)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x18628c41803) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2b9)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21b43282d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2844e81d) (leaf 0x110619268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 30 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 45 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 38 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 35 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 50 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 42 3 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x11462126a)) (leaf 0x3705e0a013a2684a08c)) (.fork (leaf 0xde14427847) (leaf 0x1de3a4738c7))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023045f8a1)) (.fork (leaf 0xde1ac3384f) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x148689510)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xc21742a81d) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba35462895)) (.fork (leaf 0x19623c45883) (leaf 0xe2dbe37a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x13e8cc)) (leaf 0x1ce2bc538a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de3ac738af))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d633c6588b)) (.fork (leaf 0xea1942a835) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x168eca29a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x390360680ca18822024) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16e2644b893) (leaf 0xfe5f525e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x12263d272)) (leaf 0x1c22844e899)) (.fork (leaf 0xb615c2a853) (leaf 0x1de3ac718cb))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x157ea8290)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1c23646a899)) (.fork (leaf 0x12223c46889) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x141852)) (leaf 0x1622b45288d)) (.fork (leaf 0xb215c2a819) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1548f8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d61b435863) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b62744d893) (leaf 0x109e0c264)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 28 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨(up h 39 [40, 35, 55] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(prev h 43 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 52 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 32 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x11a62d26e)) (leaf 0x1be2fc4f88f)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1d239c728a9))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021c43786d) (leaf 0x1de3ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1468dc)) (leaf 0x1622b448831)) (.fork (leaf 0xbe16c2b81f) (leaf 0x85))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ae34c63857)) (.fork (leaf 0x11518d) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1376674cc)) (leaf 0x1762b4558a3)) (.fork (leaf 0xee17c2b817) (leaf 0x2023c4688b1))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021e43b875) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1736df2a0)) (leaf 0x1822e45a839)) (.fork (leaf 0x1ce19c23827) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x1035ff3fc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x129e4c276)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0xe616c29843) (leaf 0x1da3ac728cd))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d234464889)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x160eba296)) (leaf 0x17a2d44a835)) (.fork (leaf 0xe61ac31823) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1b634c6589b)) (.fork (leaf 0x16626c49883) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x14267d4f8)) (leaf 0x1622bc5582f)) (.fork (leaf 0x1b61742d81b) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1b635469853)) (.fork (leaf 0x14622c41803) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x18ff1862e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfa1b43584d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17a2744d81d) (leaf 0x10e615428)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 30 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 38 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 34 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 50 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 41 6 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x116e2626c)) (leaf 0x1be2844f81f)) (.fork (leaf 0xde13c2380f) (leaf 0x3d8740e71c431853066))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1a631c61883)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1da3ac668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x14be9028a)) (leaf 0x1622bc54831)) (.fork (leaf 0x10915d) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1b235c698c7)) (.fork (leaf 0x15a2744888d) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x134e6227c)) (leaf 0x1722c454889)) (.fork (leaf 0xb215c29817) (leaf 0x1de39c5786f))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da3346284d)) (.fork (leaf 0xee1cc33857) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x14f86e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ce1a433827) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x130830)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x125e44274)) (leaf 0x16629451883)) (.fork (leaf 0xe615429843) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x19231c62889)) (.fork (leaf 0x1e61ec39833) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x15d6b3294)) (leaf 0x17a2d459835)) (.fork (leaf 0xe619431843) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1101d9)) (.fork (leaf 0x1a228448889) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x142854)) (leaf 0x1da2b45288d)) (.fork (leaf 0x1b21e42c857) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3783f) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x15687c)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d61ac3182b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1d639c71863)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10c611266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 29 3 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨(up h 39 [35, 55, 7] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 44 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 37 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 33 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 49 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x11e635270)) (leaf 0x2f85009f1342584701e)) (.fork (leaf 0xc214426849) (leaf 0x1d239c64869))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1181c5)) (.fork (leaf 0xf61d439863) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x15369f28e)) (leaf 0x1762d459893)) (.fork (leaf 0xfe17c2781f) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x19e2bc4788b) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x13a66d280)) (leaf 0x1d62ec578ab)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1e638c59873))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1ec3985b) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1528f4)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe21a432829) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b22e44c889) (leaf 0x106605262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x12de54278)) (leaf 0x1171a5)) (.fork (leaf 0x1aa1742c855) (leaf 0x10f1ed))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d6334658c3)) (.fork (leaf 0xea1cc32855) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x164ec2298)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1ca19431825) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1aa2744a893) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x145683504)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e635c69893)) (.fork (leaf 0x15226444809) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x63e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1da1b43284d) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1da394628a5)) (.fork (leaf 0x17a2744681d) (leaf 0x11161b268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 31 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 46 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 39 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 35 7 (by decide))⟩,(bitC h 17 1 5 (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(bitC h 53 1 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 51 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 42 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(finish h)⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x113e2026a)) (leaf 0x3705009d1342504601c)) (.fork (leaf 0xde1442784b) (leaf 0x1d239c718a7))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe21bc2782f) (leaf 0x1de3ac578ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1448d8)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xba16c2681d) (leaf 0x112a23))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19623445883) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x130e5a27a)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xea15422815) (leaf 0x1fe3bc758e7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d636c678cb)) (.fork (leaf 0xfa1d432855) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x14d86a)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2744a815) (leaf 0xfcdf23e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x12163b272)) (leaf 0x14227c4e821)) (.fork (leaf 0x1a21c42884d) (leaf 0x1da3ac658ab))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf61dc39863) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x156ea6290)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1021842e851) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1b235c6a859)) (.fork (leaf 0x11318f) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13be70280)) (leaf 0x17a2b45582d)) (.fork (leaf 0xb215c2a849) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x17e6f52a6)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d21a432829) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10960b264)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 28 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨(up h 39 [40, 37, 55] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 36 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 32 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 39 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x13783e)) (leaf 0x17e27c4b81f)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23a4738e5))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1aa334628c3)) (.fork (leaf 0x10a16f) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x14d693524)) (leaf 0x1822c4568a9)) (.fork (leaf 0xbe16c2b84f) (leaf 0x2023fc7c881))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1b235c4b857)) (.fork (leaf 0x10f18d) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x136e664ca)) (leaf 0x15e2b45588b)) (.fork (leaf 0xbe15c29817) (leaf 0x2023c4768b1))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1508f0)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x117197) (leaf 0x102dfe3fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x128e4a276)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xe615c29813) (leaf 0x1e23b4758ad))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d232462889)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x15eeb656a)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xe619c31823) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1be36c6985b)) (.fork (leaf 0x16625c49883) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x141e7c4f6)) (leaf 0x1622bc558a7)) (.fork (leaf 0x1b61742d84b) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x20220438861) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x18bf102ae)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xda1ac3284d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1da39471865)) (.fork (leaf 0x1422744d895) (leaf 0x10de14426)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(prev h 44 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 38 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 34 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 49 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(prev h 41 5 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13683c)) (leaf 0x1be2fc5089f)) (.fork (leaf 0x19e17c2784b) (leaf 0x3d8770e71c431853066))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c631461883)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1a233c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x149e8c516)) (leaf 0x1822c4578a9)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744688b) (leaf 0xe45c1380))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x13466127c)) (leaf 0x1622a452889)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de39c678af))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1dc39857) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x16c6d129c)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0xffdf83ee)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x125643274)) (leaf 0x1c22844e821)) (.fork (leaf 0xe616c2a853) (leaf 0x3e8760eb1c43285506a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1111c7)) (.fork (leaf 0xf61cc29833) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x15b6af292)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xd619431843) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1b23544c859)) (.fork (leaf 0x1a224446889) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x13ee76282)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x1b21642b849) (leaf 0x1f23d4728b5))) (.fork (.fork (leaf 0x102139) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1021fc3d86f) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1857032aa)) (leaf 0x1822f45689d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x133836)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨(up h 39 [37, 47, 103] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 43 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 37 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 33 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 48 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 40 6 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1388c0)) (leaf 0x3785f0a013e2684b01e)) (.fork (leaf 0x1a214427849) (leaf 0x1f23a4738a9))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1111c5)) (.fork (leaf 0xf61dc3a873) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1478de)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x6a054))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1be35c4b857)) (.fork (leaf 0x15e27c4788b) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1408d0)) (leaf 0x1d62bc558a3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee3cc59873))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1776e75cc)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1d21a433865) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1181df)) (.fork (leaf 0x1722844c889) (leaf 0x105e04262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x12ce52278)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0xea1742c855) (leaf 0x3d83f0780ed1c83305606c))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1d439855) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x14c868)) (leaf 0x1ee2e45b897)) (.fork (leaf 0xca18c22825) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1aa2644a893) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x144e82502)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1b635c69853)) (.fork (leaf 0x15224444809) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2bd)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfa1b43284d) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x17a2744a81d) (leaf 0x110e1a268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 35 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(prev h 42 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(start h 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x114e2226a)) (leaf 0x14227c4b88f)) (.fork (leaf 0xde17c2884f) (leaf 0x1d239c638a7))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ba354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x148e8a512)) (leaf 0x1822c4578ad)) (.fork (leaf 0xfa1742a84d) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1962ac45883) (leaf 0xe35bf37c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x13365f27c)) (leaf 0x1ce2dc578a7)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3bc758af))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21dc39857) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1696cb594)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16e27c4c897) (leaf 0xfedf63ea)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x12363f272)) (leaf 0x1822844e891)) (.fork (leaf 0xe615c2a853) (leaf 0x1de3ac5586b))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ce33c63847)) (.fork (leaf 0x1e61dc39863) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1498e2)) (leaf 0x1e62dc59893)) (.fork (leaf 0xe619c32863) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16224447889) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x13d673282)) (leaf 0x17a2c45682d)) (.fork (leaf 0xc21642b849) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1a233c64851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x181efc2a8)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d61b43584b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62744d88b) (leaf 0x10a60d264)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 28 6 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨(up h 39 [40, 47, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(prev h 43 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 37 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 52 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 32 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 40 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11b62f26e)) (leaf 0x1be2fc4f81f)) (.fork (leaf 0xc21442784d) (leaf 0x1e23a4738c9))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021c437851) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x14fe9828c)) (leaf 0x1161b1)) (.fork (leaf 0xbe16c2781f) (leaf 0x87))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19e2444788b) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x137e684ce)) (leaf 0x1762b45588b)) (.fork (leaf 0x1ae17c2b817) (leaf 0x1ee3d479873))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021e43a859) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1518f2)) (leaf 0x1722d44c839)) (.fork (leaf 0xe21a433865) (leaf 0xba15426845))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22644b889) (leaf 0x103e003fe)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x13c848)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x1a61cc2d853) (leaf 0x1fa3b4758cd))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x161ebc296)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd219431825) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1a62cc49883) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x142e7e4fa)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e635469893)) (.fork (leaf 0x14624c41803) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2b5)) (leaf 0x1822fc5789f)) (.fork (leaf 0xda1ac2682d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1da3a472865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1348b8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 30 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 45 5 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 38 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 50 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 41 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(start h 2 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x11762744c)) (leaf 0x1be27c4d897)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c634c61883)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1de3ac678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x14c691520)) (leaf 0x1822c457831)) (.fork (leaf 0xc217c2d84f) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be3646b897)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x13f84e)) (leaf 0x1d22e454889)) (.fork (leaf 0xee1642b847) (leaf 0x114a27))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da3344684d)) (.fork (leaf 0xee1cc2b837) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x16f6d729e)) (leaf 0x1822e45b839)) (.fork (leaf 0x1ce1dc33863) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x101dfc260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x126e46274)) (leaf 0x16629c51883)) (.fork (leaf 0xb615c29843) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b232463889)) (.fork (leaf 0x1e61cc31833) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x15deb4566)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xe61ac33863) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ba36c698cb)) (.fork (leaf 0x340580a012223846010) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x140e7a284)) (leaf 0x1da2b45282d)) (.fork (leaf 0xc21642a849) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2022043f87d) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1887092ac)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0x10ce12422)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 29 4 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(prev h 44 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 5 (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 33 7 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 49 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 41 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x11f637270)) (leaf 0x14227c4e899)) (.fork (leaf 0x1a214426849) (leaf 0x3d03e0780e91c832054068))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1546a128e)) (leaf 0x1762d459833)) (.fork (leaf 0x10aa13) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13ae6e280)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x17aeee2a4)) (leaf 0x1762cc5583b)) (.fork (leaf 0xf21a432849) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023846c8a1)) (.fork (leaf 0x13e2744d893) (leaf 0x107607262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x13d8ca)) (leaf 0x16e2a4538a3)) (.fork (leaf 0xb215422815) (leaf 0x1181ed))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b63346588b)) (.fork (leaf 0x1ea1d439865) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1656c3298)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1ca1d432845) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16a2744c895) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x145e84506)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xc21742d84d) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1e636c69893)) (.fork (leaf 0x1922a444809) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1da1b42682d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da39452865)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x111e1c268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 31 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 46 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(conC h 4 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 39 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(bitC h 53 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 51 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(prev h 42 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x11361f26a)) (leaf 0x3705e0a013a2684a01c)) (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1d239c718c7))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21bc3384f) (leaf 0x1da3ac568ab)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x144858)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xfa1742d84d) (leaf 0x3ec3f87c0f71e43585b076))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea35469895)) (.fork (leaf 0x15623445883) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x13065927a)) (leaf 0x1ce2bc548a7)) (.fork (leaf 0x1aa1742a815) (leaf 0x1e23bc758af))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21d432835) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x165ec4586)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xda19416825))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfcdf225c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1398c2)) (leaf 0x1c22844f89d)) (.fork (leaf 0xe214426811) (leaf 0x1da3ac718cb))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e61d439853) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1566a5290)) (leaf 0x1e62d459893)) (.fork (leaf 0x1021842e859) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1b235c6a899)) (.fork (leaf 0x11218f) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x13b66f4dc)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xc21642b855) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x17def42a6)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1d21a432849) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x108e0a264)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 28 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 36 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 51 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 47 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 39 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x118e2a26c)) (leaf 0x1be2fc4f897)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1e23a4738e5))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1aa324628c3)) (.fork (leaf 0x108a0f) (leaf 0x1be36c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x14d69328a)) (leaf 0x1e22c457831)) (.fork (leaf 0xc217c2b81f) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3646b857)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x136e6627e)) (leaf 0x1762bc568ab)) (.fork (leaf 0x1ae1642b817) (leaf 0x2023c4768d1))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x19e32c6384f)) (.fork (leaf 0xee19c2b837) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x150870)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1be36c6789f)) (.fork (leaf 0x114197) (leaf 0x102dfe260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x128649276)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0xe615c29843) (leaf 0x1e23b4758cd))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b232462889)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x15eeb6294)) (leaf 0x1722d452835)) (.fork (leaf 0xe619c31843) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1be36c698cb)) (.fork (leaf 0x13625c49883) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x141e7c284)) (leaf 0x1da2b44682d)) (.fork (leaf 0xf61742d853) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043f841) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1578fe)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe21b43582d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10de14266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 29 7 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 44 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 38 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(inc h 34 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 49 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 41 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x115623444)) (leaf 0x14227c4781f)) (.fork (leaf 0x19e13c25847) (leaf 0x1ee39c53867))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a631461883)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1ee39c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x149e8c288)) (leaf 0x1622bc56831)) (.fork (leaf 0xfa1742681d) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15a2744688b) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x133e604be)) (leaf 0x1d22a453889)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3bc738af))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1dc39867) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x16bed029c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16e27c4b893) (leaf 0xffdf825e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x124e42274)) (leaf 0x1822844e821)) (.fork (leaf 0xb615429843) (leaf 0x3e8770eb1c43285506a))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1101c7)) (.fork (leaf 0x1e61ec39863) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x15aeae292)) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0xe61ac32863) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23646a859)) (.fork (leaf 0x16224446889) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13e675282)) (leaf 0x1da2c45682d)) (.fork (leaf 0xf21642b849) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1a233c48851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x184f022aa)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1d239434865))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17627c4d893) (leaf 0x10ae0e41a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 28 7 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨(up h 39 [37, 35, 103] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 43 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 37 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 33 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(inc h 48 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 40 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x138840)) (leaf 0x3785f0a013e2684701e)) (.fork (leaf 0x1a21442784d) (leaf 0x1f23a4738c9))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x10f1c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x14785e)) (leaf 0x16e2d459893)) (.fork (leaf 0x1be17c2b84f) (leaf 0x6704e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x140850)) (leaf 0x1762bc558a3)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee3cc69873))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021e42c839) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1776e72a2)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd219c32829) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x116a2b)) (.fork (leaf 0x1b22644a889) (leaf 0x105603262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12c651278)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0x1aa15429815) (leaf 0x1da3ac5686d))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1d439865) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1626bd578)) (leaf 0x1722dc53897)) (.fork (leaf 0x1ca1b432863) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16a2644a893) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x144e82286)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1b635c69893)) (.fork (leaf 0x13224444809) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2bb)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21b42682d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x110619430)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 35 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 50 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 42 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(start h 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x114621440)) (leaf 0x14227c4d897)) (.fork (leaf 0xa213c2380f) (leaf 0x1ee3a4738a7))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x2023045e8b1)) (.fork (leaf 0xde1ac3382f) (leaf 0x1ee3cc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x148e8a288)) (leaf 0x1622bc568a9)) (.fork (leaf 0xc21742681d) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15626c45883) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x132e5e27c)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac7386f))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ea1d432835) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1696cb29a)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ae2644b893) (leaf 0xfedf625e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x122e3e272)) (leaf 0x1422744c821)) (.fork (leaf 0xae15429843) (leaf 0x1de3ac6586b))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ce35c678c7)) (.fork (leaf 0xee1cc31833) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x149862)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xd619c32863) (leaf 0x12222408809))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1c23646a859)) (.fork (leaf 0x14224447889) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1418d2)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x1b21642b855) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1816fb2a8)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1d6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x109e0c416)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 28 5 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨(up h 39 [40, 35, 7] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 43 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 37 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 52 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 32 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x11ae2e26e)) (leaf 0x1be27c4781f)) (.fork (leaf 0xa213c26849) (leaf 0x1d239c72869))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021c437869) (leaf 0x1ee3cc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x14f69728c)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee35c69857)) (.fork (leaf 0x11718d) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x137e6827e)) (leaf 0x1d62b4558a3)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021e43b869) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x173ee02a0)) (leaf 0x1722d454839)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x20230440841))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722644b889) (leaf 0x103e00260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x12a64d276)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xe616c29813) (leaf 0x1da3ac728ad))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d236464889)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1616bb296)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xd219431845) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a626c49883) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x142e7e284)) (leaf 0x17e2c4578a7)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e6354698c3)) (.fork (leaf 0x18622c41803) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x2b3)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfa1b43582d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ba2844e895) (leaf 0x134838)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 30 4 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(inc h 45 4 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 38 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 34 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 50 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 41 7 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(start h 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11762726c)) (leaf 0x13e26c4b88f)) (.fork (leaf 0x19e13c2380f) (leaf 0x3b8740e71c431853066))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c632c61883)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1be36c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x14c69128a)) (leaf 0x1822c457891)) (.fork (leaf 0xc217c2d857) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be3646b8c7)) (.fork (leaf 0x19a2744888d) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x134e624c2)) (leaf 0x1d22c454889)) (.fork (leaf 0xee17c2c857) (leaf 0x1de33c5786f))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3746684d)) (.fork (leaf 0xee1cc33837) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x14f8ee)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x1308b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x126645274)) (leaf 0x1c629451883)) (.fork (leaf 0xe615429813) (leaf 0x3e8770ec1d63885506a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1a232463889)) (.fork (leaf 0x1e61cc31853) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x15deb4294)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xe619431823) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1a22c448889) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1428d4)) (leaf 0x15a2944682d)) (.fork (leaf 0x1b21642b819) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ae354698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1568fc)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10ce12266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 29 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨(up h 39 [35, 7, 103] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 44 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 37 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 4 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 33 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 49 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x11ee36270)) (leaf 0x3785f0a013e2684b08e)) (.fork (leaf 0xe214426849) (leaf 0x1d239c54869))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61d439853) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x153ea028e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1be17c2781f) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x13a66d4d8)) (leaf 0x1762bc5582b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1e634c59873))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1ec3983b) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1d21c434865) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023846f8a1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x106e06262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x13d84a)) (leaf 0x15e2a4538a3)) (.fork (leaf 0xea1642a845) (leaf 0x1161ed))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d636c668cb)) (.fork (leaf 0xea1cc32835) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x164ec2582)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xda1a432825) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x145e84286)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e636c698c3)) (.fork (leaf 0x19226444809) (leaf 0xe05b9370)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x17e2dc5789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11161b434)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 31 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 46 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 39 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(bitC h 53 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 51 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 42 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x113e2043e)) (leaf 0x2f05009d1342504601c)) (.fork (leaf 0x19e1442784b) (leaf 0x1d239c71867))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x118a2f)) (.fork (leaf 0xfe1bc35867) (leaf 0x1722dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x148689288)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc21742a84d) (leaf 0x1161f7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x15623c45883) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x13165b27a)) (leaf 0x16e2bc538a3)) (.fork (leaf 0x1aa15422815) (leaf 0x1de3ac738cf))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1d42a835) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1686c929a)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2644b893) (leaf 0x12f82e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x121e3c272)) (leaf 0x1822844e899)) (.fork (leaf 0x1a214426811) (leaf 0x1da3ac6586b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x19e31c61847)) (.fork (leaf 0xf61dc39853) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1576a7290)) (leaf 0x1762dc59893)) (.fork (leaf 0x1021842c821) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x11518f) (leaf 0xee5d53a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x13be704de)) (leaf 0x1da2b45582d)) (.fork (leaf 0xf21642b855) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1a233c66851)) (.fork (leaf 0xf61cc3585b) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x154878)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1762744d893) (leaf 0x10960b414)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 28 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨(up h 39 [40, 37, 103] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 43 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(bitC h 58 1 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 36 7 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 39 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1378be)) (leaf 0x1be27c4b81f)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1d239c728c9))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ca354628c3)) (.fork (leaf 0x10c16f) (leaf 0x1da3ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x14685c)) (leaf 0x1822c456891)) (.fork (leaf 0xfe17c2d857) (leaf 0x5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1be35c69857)) (.fork (leaf 0x11218d) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13766727e)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xae14c23817) (leaf 0x2023c4748b1))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de33c6588f)) (.fork (leaf 0x106a0b) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x172ede2a0)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be36c4f85f)) (.fork (leaf 0x13225c4a889) (leaf 0x1035ff260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x12964b276)) (leaf 0x16a2a4528a3)) (.fork (leaf 0x1a61cc2b853) (leaf 0x1fa3b4758e5))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b234464889)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x14b866)) (leaf 0x17a2d452835)) (.fork (leaf 0xe61ac31843) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a625c49883) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x14267d284)) (leaf 0x1de2c4578ab)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1b635469893)) (.fork (leaf 0x12622c41803) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x18c7112ae)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ba2744d895) (leaf 0x10e615266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 38 5 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 34 5 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 41 6 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1368bc)) (leaf 0x17e2844f81f)) (.fork (leaf 0xde13c2580f) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x19631c61883)) (.fork (leaf 0xde19c2782f) (leaf 0x1ba36c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x14585a)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x10215d) (leaf 0x110a1f))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2b44688b) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1346614c0)) (leaf 0x1d22a452889)) (.fork (leaf 0xbe1642b853) (leaf 0x1de39c6786f))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1dc39837) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x16ced229c)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ce1a433847) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1005f93f0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x125643484)) (leaf 0x14e29451883)) (.fork (leaf 0xb615429813) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1151c7)) (.fork (leaf 0x1e61ec39853) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x14a8e4)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xd619431823) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x16228448889) (leaf 0xf25dd256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13f677282)) (leaf 0x17a2b45282d)) (.fork (leaf 0xf21642b819) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1151d1)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x185703604)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d61ec35863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1338b6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨(up h 39 [37, 55, 7] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 37 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 33 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 40 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x11de34270)) (leaf 0x3785009f1342584701e)) (.fork (leaf 0x1a214427811) (leaf 0x1f23a473869))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1151c5)) (.fork (leaf 0xee1d439863) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x152e9e28e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19e27c4788b) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x139e6c280)) (leaf 0x1762bc5588b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1e638c69873))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x152874)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe21a432849) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1b22844c889) (leaf 0x105e04406)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x12d653278)) (leaf 0x3483905a0ac15029442024)) (.fork (leaf 0xba1642a815) (leaf 0x10e1ed))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1d439835) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x14c8e8)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1ca19431845) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16a2744a893) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x145683286)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1b616c2581b) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x19224444809) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2bf)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xda1942682d) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x110e1a432)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 31 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 46 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 39 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 35 6 (by decide))⟩,(low h 82 [84, 86, 90, 66, 114, 18] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(bitC h 53 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 42 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(start h 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x114e22442)) (leaf 0x1be2844f897)) (.fork (leaf 0xbe1442780f) (leaf 0x1ee39c71867))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x18e31461883)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1ea3946a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x14968b288)) (leaf 0x1622bc56891)) (.fork (leaf 0xba1542681d) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13365f4bc)) (leaf 0x1ce2bc53827)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de3ac678af))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d636c6588b)) (.fork (leaf 0xf21dc39837) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x14e86c)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0xff5f725e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x13a844)) (leaf 0x1c22844e891)) (.fork (leaf 0xae15429813) (leaf 0x1d638c6586b))) (.fork (.fork (leaf 0x760d419813) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1e61dc39853) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x159eac292)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xce19431843) (leaf 0x15222414809))) (.fork (.fork (leaf 0x10613f) (leaf 0x1b235464859)) (.fork (leaf 0x1a224447889) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x13de74282)) (leaf 0x1da2c45688d)) (.fork (leaf 0xc21642b819) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c234467891)) (.fork (leaf 0x102a03) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x15587a)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d61bc35863) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10a60d418)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 28 6 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨(up h 39 [40, 47, 7] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 43 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 37 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 53 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 48 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 40 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x11be3026e)) (leaf 0x3785f09f1342584701e)) (.fork (leaf 0xe21442784d) (leaf 0x1e23a4738a9))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021c437831) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x15069928c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xfe17c2b84f) (leaf 0x4f01e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be35c63897)) (.fork (leaf 0x15e27c4888f) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x13866927e)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xee15c23817) (leaf 0x1ea3cc71873))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021e434859) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x176ee62a2)) (leaf 0x1f22e45a839)) (.fork (leaf 0xf21a433865) (leaf 0xda19426845))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1422644a889) (leaf 0x131832)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x13c8c8)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xba15429815) (leaf 0x1fa3b4758ad))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x19e334658c3)) (.fork (leaf 0xf21d439865) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x161ebc576)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1ca1a432863) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1438d6)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1b635c698c3)) (.fork (leaf 0x18624c41803) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2b7)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21b43284d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3a472865)) (.fork (leaf 0x17a2844e81d) (leaf 0x10fe18268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 30 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 45 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 38 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 50 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x117e2826c)) (leaf 0x1be27c4b88f)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x10116f) (leaf 0x1ba36c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x14ce9228a)) (leaf 0x1e22c457891)) (.fork (leaf 0xc217c2d81f) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1be3646b857)) (.fork (leaf 0x15a2744680d) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x13f8ce)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x1ae1642b847) (leaf 0x2023c4778b1))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1de3446788f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x16fed829e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ce19c31847) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1025fd260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x13b846)) (leaf 0x1662ac51883)) (.fork (leaf 0xe616c2b853) (leaf 0x3e8770ec1d6388650aa))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d232463889)) (.fork (leaf 0x1e61cc29833) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x15e6b5294)) (leaf 0x17a2e45a835)) (.fork (leaf 0xd619c31843) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ba36c6585b)) (.fork (leaf 0x12e25449883) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x14167b284)) (leaf 0x17a2b44682d)) (.fork (leaf 0xf21642a849) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043f879) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x188f0a2ac)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21b435865) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1ce38c51863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x10d613266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 29 5 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 44 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 49 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 41 4 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x11fe38270)) (leaf 0x14227c4e891)) (.fork (leaf 0xc214426811) (leaf 0x10e1e9))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e61d439863) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x148860)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1021842f85d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e2bc4780f) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13ae6e4da)) (leaf 0x1d62bc5582b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1f23d4798e5))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1ec3986b) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x153876)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xf21a432829) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d88b) (leaf 0x10760740c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x12f65727a)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0xea1642a815) (leaf 0x1e23bc758e7))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d63346588b)) (.fork (leaf 0xea1cc2a835) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1656c3584)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ca1d432825) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x146685286)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e636c69853)) (.fork (leaf 0x11e23445883) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x17e2dc5783f)) (.fork (leaf 0xe21bc3584f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ca31452865)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x111e1c436)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 31 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(bitC h 51 1 0 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 39 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 36 3 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 51 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 42 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9221b5cce1199e19a21b4c46508c609121b3cabb1a65082669a8b0d04122c421b2c45708a609121b1c45b08b209121b0c42b086209221afd1e923f10ad615a904c86bb0ad4825435b856a41221acc2b5208d0d5e15a9044851b0a347b24355851a3d8a1a8c28d1ec10d3e1468f5e869b0a347ae4297852e3d5a1a5c2971ea90d2614b8f52867f0a5c7a8433d852e3d3a14cc2991e710cee14c8f3686730a6479a433785323cca198c2991e610cbe0058f28864b0a8c76942f985463b42179c2a31d9d0bbe1518ecc85cf0a54758429b85363a82172c29b1d3d0a7614e8e92854f0a7474842919d060a9c1488e7485c30a9c73842df9a5a1d0204fcd27013d0b5e667878312d90b5667782d394963052163c53102650b065788b9b16dd0afe4838de512090af623082448577220c4824137826e34ba15cd05f20c20ade526839d1a650ad6820800120850ace6988347111a2612158cd2f026600b409c42af811e0212156cbe117c6091a025c3f900961002155cc87183d0a967548eab013b1e1404e8d34853f1e6c69842999e5a097c79742979e96223c7a642939e76361479e428f9ece071c7b4428d9eb2098c7ad42779e323c5c6be8eec82333c0408c8f028017002c7898f011e060a2c00582a105463c4c13b8ec31da63b9400582a3052a3c4c13b8f151df23bec7768ee11da20aac760428b9dae35e476c42779e063c0475c8d6d1d75002e156828d05463b541508ec7053e3adc14d8ea705320a2c1478293052e09dc00591f723ea38da005c00b1c8909de13b8e52852f0a5c72e4293852639aa147c28f1cf50a2e1458e8a85330a6474c428d85460a8414a829b053a3ba47758ed71db23b4c7618ec51d723aec7598ea11d260a94148828d1ce639d47378e6302ca3982152ce831cfa39fc09182a4855b0a8c15082951dfa3bfc77682a91dca3b4c76282ab9d623aa46b28eaa85533bb476b8d751db10a9e1538e5f04b63982153c28d1cc50a9640d8d2e85473b241308eca85430a5414f8eb4852b0a84151829505220a347428e871cfe39cc73a8e6f1cc6058c73042a3853a3a52150c29b1d450a7e14f829d05323a5a14fc29b1d490a7674680031d1d0a6e74d825d1d390a6614582951d110a2e147828b1cf10a3e149828f1cd10a4e14b82931cb50a5e14b829923ea47cc71a42998016390a14bc2771ca10a5614582911ced0a2e147828b1ccd0a3e149828f1cb10a4e149829523e647c4719429580163902149c2771c9d0a46145828d1cc90a2e147828b1cad0a3e147829123e247bc7184291801638fa147c2771c990a361458e55051a0a3c8f691eb1c590a3e0058e3a851b09dc724428b85160a348f791ed1c5d0a360058e3c8517392c13bcd2b1c8d002e6938e38801300246ed800a84eb00246ec800a84df00246eb800a84db00246ea800a84d700246e4800a800f00246d5800a800b00146a8800684c700146a7800684c300146a68006800700146a58006800300046a4800284bf00046a3800284bb00046a2800284b700046a18002849734b46948d3c849334ac6938d3a848f34a46968d38848b349c6958d3684873444005422d9a1a002a10fcca900150876652800a843732840054219976e002a109ca6b000d083e5348006841b299c003420b94ca001a104ca63000d07ee530800683d7297c00341e994ba001a0f3ca5b000d079652c800683c7287400141e19432000a0efca1500050776509800283b7283c00141d5913a001a0e9c89b000d06ce44980068363224400341af8f72001a0d6c7b5000d06ae3d8800683531eb400341a78f56001a0d2c7a9000d068e3d3800683431db4001419f8ed6000a0cdc7670005065e3b18002832b1d7c00141918eb6001a0c7c759000d062e3aa800683131d4c00341878ea2001a0c1c74d000d059e3a5800682cb1c0400141638dfe000a0b0c0070dfa00120afc0070df600120aec0070df200120adc0070dee00120a9c0070dea00120a5c0070de600120a4c0030de2000209fc0030dde0002097c0030dda0002095c0030dd60002094c0030dd20002093c0030dce0002092c0090dca002a090c0090dc6002a08ec0090dc2002a08bc0090dbe002a088c0090dba002a087c6d90011043636a800882131acc00441038d620022080c6ab001103fe354800881f718c400440f58c5e0022079c5470011037e1d8800481ab0ebc00240cb875a0012064c3ab0009031e1d48004818b0e9c00240c3874a0012060c3a3000902fe1cf8004817b0da400040bb86be002205cc35d001102de1ab800881670d5400440b183620012056c1af000902ae0d68004814f06ac002409b83520012045c1a70009020e0d280048103068c002407f8342001203ec19f000901ee065800480ef031c0024075818a0012039c0c3000901c6060800480df02fc002406d817a0012035c0b9000901a603f800080cf01f4000406580f60002031c077000901860398004809701c4002403580de0012019c06d000900c60358004805f01a4002402d80ce0012015c065000900a60198000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x248411d824b0e430014124471fa04e0d1c8124719a1662b1c85a470f930634c2386c3690c6a12d2309c613192e34ca385c4011aaa0ff2384c38109151c1e69a83ab0e0b34d422484ff09251c0e07586cb06211c064f78d308dff323c62946fd87021a242c246fb96822cf46a046f9870219e42c246f7838a0c5c18646f58c2206ec2ee46f3915622c41234347868e34c45018d2e8de30c7418346ef863a0c1c376c26704ca0912375c799105d10de44688fc88470714183432f82fe0c9c0f742f98e761cf4173c4231a650aa646088c3048d0a8e2a985e50b090a8612d870e853322f445a8246852f34c44428993130d0a565738ae3048d0a4e69781371ad604f2146c4c7098634fa08cd0b3086e42d208acb731c3e2dba005c2930dd60a3414b829b1e920a6417c82e700160a5415082a31e523c5c7958ed70552045476c8f190fca3aaa08aceb11d8a046476c8ed71e323c5c75c8ebb022a202c69741199da63b047688ee71df2046478742e785ce3b8419782771de90be6197827705f23be4788800b1e551bae1478f7285273e147c186eb05263dd2375c29b1e8a0d2c1aa833b851e3dc214dc33b0dd60bcc788829b05f23bea375cf2705e63c2c7808f031e4a3c646bf8f1685e70a6c77b8ef505520a761488edc85370a441738ee285230bcc37586ed05360a7437482908ddb0a9475746eb8da23afa374c6e91a5e39fc39e8e7c8dd339f402f8e7e8dcf40cc00390348dcb41b4002906e8dc71b8c69791350a6e44ca371d13309e244d2370d18f0bf2464233ed1b90cfa46da36fd1d904ea476a192d1e10012478a17cc2e71dce0c9436882a11d850b9e17c86df054a0b9a36fc6d11d811b7604b8b871a691b662068b6e8daf152c1eb46d59a6222344f7898a8da33ae405a8eba8d8b3c5c78c88511096092a207cd31111a27bc20746bf8122021235acd3508960dd424946b38e261ffa358c24b0d5f098412446ad87220f341b646a780020ef435346ab95a23502354cd33156a2afc39886a104962b2c6a046a195921a82353c37706d91a963be896c8d4745d42dd91768d432b3c125469f98d6316234ec7bf0e261c3a34dcd2f0c7e1ef43df8246835b34c4697878d106206b44c443b18762091a0c8c9010d22064412546979a6a1a4c7108b128d272c2c69a469191fa06c4480468f888e10f41244683847607b215ec45d0579196e035806d0501196603d80750501193e62a8e0518b9191e69983610492014c20440c1896a030425d4643838a17b40f8464197962f34123463f9a5e20cc3118639907e092a31bc401009616342c280d5014e0922318c1bb02ee088c0fa462f86e2092402181128c5b179c2aa85848b6316c42d982488c57036406d82448bd715a42b382448bc7178c2f58d3e8c5334cc21184271aba13c469746259a6a2c447078b128c4734bc41981a5105d18861b083fa8c172c3469a4607a2ea30ac8bb4605969e2d5412545fd97b2314a2f7c2811ac20a122efc5b302f2162a2e6c3410b9306dc1d645af91a607cc6c781ec81cb34bc05780e5027112b622684ac8b572e545d08d4080bf017c39f8d328b53214c42a8d408b4f1de43ff45a580fe0922206cafd0819168e698855f111a33c41d28c148b3b2bec5b845978f862dea2bfc7c915fa2dc22bdc99f133635022bcc9051bc2240a2bbc689091515d65eb8bd5048d10862108d328ae73e7c7da457191420ec22b7c80f103a20122a2c88b0a8904ee09d8d2e8ad72c5469a45618a9a13ba2afcd3113f61e4c4a684828a931dc420c45478b8234fa2a2ccf1074a150e60c8e11183915068d1826d234914fe5c584428a7b06a4214453ba206132c8824539a2ea45dc61c8c3b049514d609e8d2e8a671134332429f914e316205ac0b5053e34ba295d0d721d5149e4538c8f18ad148e89f826b2281146e6478c5e89f3470c27c45198cf6199228bc55d0cc114564c68d308a1729140ef8c1a89fb34cc3088420893f127c8e644f9893e472a27acc2518463502278cbad0a6634ca277c6790cd513b63358d9d0cc1138e271883489d70c246cd830489c7378441b44e1947e082c60b8e2b1835120e2418d3089671ef43b744ad8cf21992255c67f0ccd11fe67d847e8333188c0cc44a7921a24446a044a5a2ea16d48bb44a3957e379455e449fa38e09bc8e44499911a305223dc47b1a5d125e5c587c3174e2dca241ccf108ff22344c1447b905e37cc4184475929a252c12342d597a60b52233c8a718bd1116698898d1c162612221c7c317462dca220c251060d10fe47e8e0111fd10ee3ff8df30ff910e65218ab48853084c12544259a662ad220dc3a505a9106657e894d0f921dba20bcaf117362de2207cd31129233c44c1440d95f6091a204cd33080e36d42104407884a34ca202c26f0d690fbe1a0830e87d72e2c3e787fe87d30eec1da824487af16142c680a70b6209221c3c3c7070d0f566678d348793222c12343c58632094418543b1911223f21d7c25f10d622ac43143ad861e368c18443ab89921314124438591420e121d4c009192233ac69143a79572384455e43a597b62f7412343a38d9209940eb83048743078c1238bdf17ba19e4331439f8a9a19b21cecd011a610e2659f8388872b11a4235824487132d0c1254387877e09121c2c88917ba218a1b9c9071bfa24021b8c1410286) (ReplayFast.packedGroup 6 0x111c7ed47239f8a3f6a38fcfc51fc10d361a68fb4851f0a3c7c846e99ef23e42370c28f1f151b7e7bc8f8a8da31b3c3f791088d9f0d5c3f490f486af0d5c3f390e086af0cfc3f290d0867f0b943de90ba85cb0ae438f90a485730ae4172833f06ae415a15cc2b9211d0b9636782e50f764072367c6b10f72401a358c6ab0f6e3fca355c4470dd23f72223c4470dc23f1a223c34d0dbe3eda1a6c33d069a3e8219ec28f067a3e32157c25d00260d8c157428f86620a3c7bd4037801e003412d805907d200da21ec447159a2b4c21e86b08cfb246411987228a8b04bc09485448a9309743c4854886a732743a2419d86a60672120c6cf04810a4614887f8854f0a4478382a70da23c7a198c29106621aac78445418a8219f2371c6e30cf91fd62a087f490a71b8c3fa4839a2e2460a41bd173230120d68b89180906745548b24831a2aa458a417d12306b920b68809114905743fc88a4827a202444a412d0ff2225208e86b90ec903b42bc862481ba162431240cd0b1218d205e1a89098856b404415a4815a0260ad2409cfe91ffd202e7de8fd090133efc7e9400b80163eb23fdc00b1f551fe6783833085231fe41488ede8ff33b6c7794325a3a20c921aad1cf06490d2e8e891d48677473c8ea40d781ae3e52170c0d71f25002e06b800b1f2d0a6e1708f7c81af1fe419d83550696035c14d8f468ff30b847c047f785c23dfa192d1d30649127e8e2849e8cfb46d433e47f5a36619f23a5d1b10e951fce8d7874a8a8346342a046e3a3161502354d1890d5114de8c3853686bb44c41ae435ba25e0d6a291d12d0a461b8c89c45238a4645123f7d0f10fd343743f3d0cd0fcb42dc3ded0a10e3f0ae48454351a0ba0d421a7d05b069d0d2682c83488dcb415419f42b986ae1c7c37290530572418a372c6e520e11c7e83e907e856b408c15a4337a0420cda177d01f05dd1b9e80d82e486af1eec1ab86e720321c7c81446e78dce40da3ddd0030f733fbc3dbcfd90dd33f0c370cfb30dbf3e741a6cf89067b0a3c7bb43319e3a0a9a147c6d1051e0d3419e8f3f1e360cc2147c28f1ed51b4678286ab9db63bba152ce6f05490d7e73682a4864b0d7c19286df23bd0c9619291e686bf0d7c35586df23b91aae19291e48a8315048d086e1232d15062a091aa8d531aa48cf86e123291aa62a091a88a6f14dc8ce86e1232514de2a091a686bb0d74371913c86bb148c8a4435b86b61b8c89d435b8a46451a1acc3590dc644da1acc52322850d461a88359057241aa1acc6e520f10d4683e9086869f0d3c1a882b920d10d463729076869f41f4842434986920d3c15c9066869f1b9483a4349a0fa420a19fc33f06920ae483243498dca41ca19fd07d21010ad615a833f0e3e40c219fc6e7207d0cde1ae83370e3e40ba19bc6e720790bbe1ad82ef0e3e40b2177c6e720750b961ac82e50e3e40aa172c6e720710b86170835101ae3d0c1a442e1851e3dba153c2a7069e0cfc19b8f40854f0a3c7b642a585de1b4415282e5054e0b8437444f189e214dc69746a1932234cc4ca899713261aa451f824b0e622ae435086aa8f6b0c5c0be82848f6700045228a1e8f630714378408584ba023404246ad80021ab234ec44d0cf212b46d1866a8d07096c34e45a7808a1a0a1b6c00106ee153c1b6416984be072c0c6816889671f1c2d3441984ba12ca1ccc25d08310aae1cb839107320aac69947af87820ee41608d32870b097c1c247ad897636dc25e46bf81c20974057844f049e1afa09ecd2f00c200bc09e47ab897e35ac25c46d396e237e45bc46bd860e364418542758a0609d42f486bd0da5035606280d50b111ea60f88d8103e51e9e3348dc70cc91e963358da30cc9128e2518d32819b098406647a1931634c23cfc9871a611e764c48d308f3726146984007800e2832245c48b1a691e560008a1e84df09bc689478b956a34ca3c3c2750da51e1613087ba8f032c4c69a4775961e34d21d4cba10751064e4478d2b03251dce000836c8ee302d4696879e8edf2c4469a43a7874e34ca3b6cabf1a651dae55b8d328ed32ae4699476784be05a2244c4891a6912362468d34891f123c69a4493892634d2248c4911a691d96131889e8ec70974042463384b600da1d9c005076509b6136863280f3000c03c476184be218a20fc41f1a651d7e13a8d1c884f109c699441d883a34ca004c0091a4504d609a8d2e826704cc697475d906a34ba3adc25d0edd1d6641c8d2e8e9320bc69746db906e34ba19cc8331a5d0bce00486da853b097c4a08863110e34c206bc33901ae3c8413b8f171e323c8c4228d2f1e063c1c778829d1dae03b476c428b9dae1f7c76c40d78e920bcc7818f0105160bcc780874901ae0a747798edb05de1b4415282e5054e1ba41708e6d1aae39ba145ceed1de20a2c14e40d79dae035c76c4757970e1f3c5b84755879a0f4c122475381d2038c122409f813a027a3a8cf9912263e6a3a7c557048904e609c8d2e8577242c15d469186e61a44487824a8e9b322462946e98dd23a02179c2f31e1519f633e91bc8e9719f48dd474985e63c32152c2a51d591b463688ebc8e8f011403183fa8c2b0a0c6c382868c0718543018d3e8e874664645919a8e8305ec05882848e7f42cc21990b48e573fac4cc8fec8e53440c5a291048e4f3fac4ce8fec8e4b0fe406283fa8e47))) (q (q (ReplayFast.packedGroup 6 0x11c024843a957731846338d40957334bc0ad872f0c7d2ade12588d1147e306a55acd2f0a6204e409b80af00b20912554c9f5117227024d1ca4513452a9e5758aed048d2a9626780c704912a8e023832710e910f6859843d216928de5c38a36954334cc39d8c950f15135e7f582cf1fd9133e26784d71a7d2a7e1de83c30489122669a80990d12122254dc3190d792a5e6988cf1111a1e82549cf19108a3c5a4f9cd3521b614ec4f94a9191a22f0c2a14a8f970e1f345b84a8d885a10bc69f4a8b97362dea1c6c361071a109a544cb8316e12a1e0be8a8693f31a244fc4a87808e17dc0fc4a858e7e42f253ac49f0fe613e453a4a838cf609442f74a818f36381c3874a7f990e30545228a7c852327c44a3829094fb0aa46294a7b81ba0c6436586bc8ff713c45d1841c85c331a462e400b86be1fec00589df1f0d002e170800a94f3452c5ec914c86bf3cec0bf8f3c854b0d7c02482a494ef44a4288912694eb475c1924a738faa1e4c3ad4a7181a6070c4a14a6f838a29b630485dc8fb334cc5d18a2e8e2f1f6439a871694d71d447ba4a6982fa07ba0cfc881123224120cdccb719663052027c19f03361d2201cc04f007218ca2b0c6990ac122561118894835b34bc698878d035a1c3c39b83c892f3034c4bc4a67816a1e6425c4a6599e22f4c65e4a63848e0a6452f4a6189e22e7c25f4a5f8fb21cd41504a5d871e296e26287aa9427284c60e45018a0213ea52cc39b0a4a12fa52bc7d50fb2091a4c0cd31132222344c08298875f091c2ba888b075d250e02c894294ab2f2465e4a53991e1e2a4a1c03b0c6505960b281630e91059e3ae81670e91062e41f818b10091c6e41f871b128629466f3880092c734c43c68962949f1e4c4ae4a4d9082210c6a04a3d9a5e20f43c68758947334d41c18a378f06182a51acde90ad528ce6998bd3190e33c451f8c1f041e1db2518cd2f04961cc431f4a2f9a66323c39d8299032128b6697883d0f1a1d72026c039009a18ca504cd3117a633c46438885141230724e4cc69139110663c98418945731c42334a2394963082510c1d1068213aa50fc84113a6201a50ec3791431286e6998c8f0e761e2a4eec9dd036e0c2250cc3930ee514462888b911a69285e697873108f5285601f863288f734bc3cc847a814b242c44188fe810f02940434a1383d63052337c68d0cde19b2508c3411a5d283e0568248941b242c44082be941734c4678898c941307543d04a079216092a486c90d1201280e8be917f094a459c8b549ff94461e524fcc099137527de3c982988d0b3fac4d08fec8d0317d434244058d021012342c6850f0d27ce87182a7a1ee442a148c7930e1d09de1488277054d27b61e183bd133d279e1f283e703dd279685e89e3a122429a4f0c87105af275c16b49df9f3208ac7cd49d5a206136c88249d1910630740e98904939f456c8b549c98bf226a20c1c437111a060a4e2cfc11f91270e6588c52937f0adc25f49bb82fa09fa4dbc67b0cd926be0a18d2e935726ac28a49ad9fd626947f64605a206181488249ab8352068c3b749a982fa162a4d1ca250f290f461e883cb0489267e126824f0489149e6388526933b3e6448c8f9a9337413c1c1905090cb21943b04991911a322421b8183830624124c3c991130d265e39d8d2e931b34c44c9892293171d8412349899a5e0d040994987932e35024c2d0fb221d021e043876293070d040e8830493031e5c387497f991210da4bed15f22da45f24bdcc8d001125e618e85cc92ef26541254971932a1e124b7c3431a7d25b61e883cb0dd925ae63888a71912315a4b4c8a1114a091a4b3cfc91fbd258e4ca879c92c334bc5d48d2f0f321cec3a4495d8eee1d6a4adc3051b1e0c2a4a9cd311102264c3d0495183aa06cc3d0494f8eb237bc19c49438e3620fc40249419a5e20f43c7875c927f094449ec67f0cc524e62f386f4926f1e0c4eb87fe925b22fc378492b9a6222343cc8cfb0e1d24464e6891091b7236c698492997022e3427a49279902318462e49258bda011c1fc4923910a1e8248fc9c91223228c4e0490783e2360c0fb48fb9a6a0dfc262849291f31e3441e883a91eb325421b48b78e2a0a82459c8b71166091a478c1c1048906463c5876903ce0642454c8ad1152091a38bc717054123be2a8854f048923b60b8818d0ecd23ae45c8c8f18a5239e1fd8daf07fd23963bf883d100523865e28bc7048d237e4e488dd915e270246dc78d132a235e28a8dff0f39235651287b2913b2f1444e48d1984e30a412548cd844e232602287a89163359c248489f915e31ac62f489d944e1eca3a7c5550e9d226e6788d30913305f42fb83810dfa372c2c1489786ea1dca44ac17903e9224e69a867f0122122a448c9f11a6121f601f885e90f70de43b948798446089c1d548778aca158c12248758bee05f4435c1ed1b1a07ba434c223044e0922431c09909152186075852909f5217e1c085f707f121764578c7118a9216e33c866c90b3011411381f290af0c9c0b881ee90ab2f3c5e8824684af095c0b8827e8ff32e242888d3483c7078c0f08c148fdf443c888853b21ee436487147e9a2b245a21acd14f22560d623f3d10722311f9686f90f88f7b437c87947bba172433a15cc2b921451ee684690a28dcf423485446e58dce1b923dbcff120091d167f8900a888f) (ReplayFast.packedGroup 6 0x287629284f10a62346c69743cb8796114c50e48a588be311a431cd350d12218a38bc8a50e2d2a1e0a98ab892870c9c54340d181a2250a4eec9cb13b924b645c892c91db06d447648d595c62352277cbd317b213ba157c00d055d0ebe0a483ae9433158c50c4b578e6a2f7a356c5c516ad15562aa844b06f21ab2148c2911a611a06286868088bb153c22e83970d4d2276571889c8dd31fdc3744d1d8ef20e663cb83989a372e1c3e18b749a33007400c83aa9a2f0d1c540ca811a613456697813b1aee04d2689c57f055934462f586629a1f17ac3b94d0d8f9e342e4f789491221342688f835a9a0f1cec47e4d0597b22f4c3314d0380b618ca680c2470532221c498886e99fb03c4122486f90de1d82562c73515891efe39a87be99eb284c1254ced8d96199a673c90f1205339666e875e99c329044c8824a99b30d1c4c84cd384a20c641414bad926a2eb2668c6cb187933261d78246998b15642ad82448a5b14b427d43af825e04a449883ae997f03840738244997334bc09c8d5b027532c6320864e905f20bc418465582fa1952656d089212132ae19e834d0ae6277c7c345359a5e04e46ae8534995301ac0368282913f2f04643889e994f442c422cad72236148a0a7c14f108a34ba652c07500f60a0a03bc07100ee0a0a651c8031bba2012503c90f140d32864f889c0993f251c4a28246993b3c6478b814f152634ba63ecc8b16e22e1c63e4c9797462dba63dc07118f5324e3208a270f291f9e8598dbd21690d663f3835899172ba46454c91822a322e2268d348cab195431d8c8b00e60c5c1424c8b8caa18ec18b827e98fb113469a4c7b80ee0a02334c6631b8a19a23f1cd3317461da639d87688fc31f8c3f085748e9334bc5d1874898f323045eb8c5298ef2e8c5c38b7a83ef07dc6ac81f498eb34c43c889a50f3a37ec3cf4c73916a32245eb8c5a98db308c5b74c5992661e5c4ae42d3990e0b4a4d3c7c90eee24cc4d34c51837e070c1224c4f9912312e14c8c5298932dbc5b88b8d0b55311e2268d3515d21d5a065c0cb0491311613f80730509310e6988fd50e563f7c7fa497d8d522b544be4c41a2fa1aa25a3cba31a5d1f463e88b46882f0b046fb8416987f089c0fc4c3d96f237dc5b74a37999e28da619ca371a6930b622a8c258cfe19b2485c90b1102241223fc47f1a61308e5778af3048d269e57987970eb51c9e7f58fed0e4e269c6a04a1988b20dd41da8a18982700f41fc46d78d120dfc36b4c119ff63f547ef4c0f861a35cc1824c0b9786301e4688c1c98072bc45cf8b6e980334cc1738db30841138e2718d2e97ff0e44225887a95132b945444bfd848a18ac3194bf98e7222945fac71305412fc634289ad04952fbe5728beb970e2dc25efc8a50d052f760b881f897a303845df4547a2ea45dc3518546979f0c740f84bcb87fa36b41fd4bc78bca1882384c7f9170e1c2469a4235846a08e469f4bbf815e1d8a5dec0cf01a209125abc5c3049230e45ab47478e4a1d1c1244bbb8ff22dd25dccad522bd2ede1cd87aa976b0dec1244bb39b5a123a5d8c77f04952ebe4a48bad99e632f25d5c2b70f55291e3ca8a43148e1eaa5d3c779144e091a5c8c4bb1b6612e22d2c1f5006a16925c4c37f049126fe52489be96db27c43874b6b983e37f460c4b698bda2d72309c421080e184c15b8c1496cf24ec6678cbc96c725246788cbc96c32d544688b5f800613541244b5d808e07ba310c3b90c412d6e05a840e96b305d413f4b578006092a5a9cd35144e332c2b54b51870218da5a6ca490f292d2e0b88b49864e09fa5a3cb8b16e12d060ba8584967f037c2c64b3d846a08e41464b3998e2317a599c3470f41196669a8659012e123a597d09d1a6642f485f871921121ee2595cd2f028202a409c4501889203742928500964f3e647cd823304760922458c44b06ea22c435a4639907a18e2591c3810bca0fe258ec1ef011607c236dcd2f067237b436d4b1997162dca58ac27f01360a0a589c37b08012c4639d8338828b05140a38d3e961f05b40c28766961b037c124491f93ea247a585c5e50df92c261be8582960f01dc038827c95ff05f457cc03f04e7070c0f7427184e609c42c244899a6a026424486891b7e122a570cd35089a2b7e33f848a94f32e8c3ed8b6e94ef098c1254a359a6a333c51c47439a6a28d43ba46e38e861b8a417ca77105d0d6653c8a7706b114de3a185368a4729dc29147f786be1fda372c99b0dc90d264cd83488d630d7c15286b120150d3e4cd834e902f266c40b429b86be0a6a147c2a506be0a3a06bc35f01ad0d5e152899b06be0d5c87942e586be266c15282e485730a941af899b0571111e1af82a5088d1aae1af82a50d551b3e152899b06be1b3a19fc2a506be266c19f90ce8dc30a941af86e095bb0a941af86b120090d361af82a506990cf61af82a506790cc61af82a5066109de1af82a504ed202e005880a9013002c40448538e86214a2a0c7430a811fd63a187f48d531d0c354483394f220ca418ca7910610d6e53b835a86bb29dc892835c95af29e48a84ad594f2454a3e3c7c70f96091a568c7d515fa2dba567c9cb155100d60f7803503e92b2e0e581cf04892b2669a838109fe11242454ac7861a35ec18747bf8f7e22f41504ac58f7e22f445b4ac383ae07641224abf917e1bfa55ec5f703de)) (q (ReplayFast.packedGroup 6 0x2ac142803f133d293e57e89ed062e1a642fc8a4f12ba34bc05a817d006a07d418b8251089a1fac1d68d2316de0d1419a86bb09e21eb470a8231051936fe2268e1493db2bf469a8bef18ee34bc18b87eb84a21b2c69144e7991e314c45f88eb1c1e1fac4758c8f1ade314c45e835f1a6211d45d184f1056e312c57e88bf0c9e38146df8317117e27b42738251060d27b622483171a5e22fc36589ec9b7f2dc45f58d691b7d383e69a8bef062e1b2c2204dbf95fa19fc18b85f91b7e2f9c34c84b5016a1d6c04e87089b7f1fe40be8709070223ec01a81f5012e283c2c14be794ca33c44468be70a851fae6478c53117a0d7c698847518962bf44758b6f16f61fe45c38dbf0f2627ec53987eb0e7620ea6dfcd35062e112445f8d2f0d9627b643089ed060d345602287a9005e018468a4bdf908a456a55fca57192d291e25a8dbf096d0f56128854d0cf631142d889c886bf383c5ef8d2f17c2193c6478d6f11d62afc6988e11062e0944691863d0c92195c35d86530d860d7c1288d3115f62f841ea87b286bf09442fc8afb187a105c2788e1704a20c5c2fc8afb17c20d7c12883170bf2000435f8e191c2a05f401a435f9a6a2e1c5138b530c160d7c52384d509b2134426d809d162a09240228e1a9c2f2264703817d1c2d386e11a87a89c332c74587803f0489385e57d8d35146e0e0c51385849c2b0eac52e84bb01520922708cbe1148a38325f9c88d18410f5634585f917c2076c5f98e0d11320f547034e0f97c22bec3d98be10d9634c40ed8e0d0a9a3752703c31702fa1ed401a81f5188a02ac2d88b09049128de51b8d34933705cc2c246d1891601d42494523923223fa1afcd350f06381a152cad50a460d7c4cd82a50da24472177cad505dd1b9656a86e4866f2b5419b481595aa205215acad505690b9656a82e485732b5415c433f95aa0cfa6e5c68902fa160c6e585849c1b33c46a34e079a6a333c3054bdf97462bec5ef87f91c0d2f7e5d18be10c9e2bec7068a4517bd38365d18afb187931de3e18c769c0f1f0c5bd4bdf8e7617e45f08c8f15822f7c3ca8a951c0d124669a824907560dec2484e0b8f862e2c5bd4e078e76323c50d8ac1076e10cc2004a7794ee0922702c12f17c6312a701c7f9088538062878d349bfb2f4c6fccc8718b937de3a785e50bb901fe03f807d03e937d607480570c6537ce6998ba3032136465c5857f1b222dc26f8c2510632348a33ac6750f0d37a669889fb111a1e345404c4b991e312a228c45115d234d2037c4bf00de12d26f3c4ff089213ea6f2c40d04be2b3a4c4cd2f00ba26226f0c17d062e267c048827e979b0524097873b1a9d21be5e6886e9bb7096423280af010937660bd85b30b15375e39490ee938b3fe4608872b138904064458d3081ff040407f858a96670c245994dd58cf61a6422f82510cd93726344827e97cb17e45f28bd90b09370e3fc85050a1e2dc45728d3499cf1ccc6734ad3a1662b4c85a496192c227ec6974dc18cee1e1a6dec7390f1536de60a8e25182d36d64fd888d131d36ce8bc917b0c0e455c3f44d89a2ea45dc61d8d889b631ccc48789009b570014125491f9276247a6d4c0930225369e0698d2e9b4b0a8c2f28da1814e16326cfc7351a6d22864688a41183d2156094812f114221b444388549b3b0c5c6224d9b917e366618b8d229abb34cc2138d5d05cd365e699861700ba10726cac34713de0f126c8c7cd0559363e445876091cb24d4532484d9a5a37744724847908e213429c4ad5a02e0cac80a40d795aa035c6c68f8e81af035c7d34d8d9f323e6c6cb8f869b17432c864845115d234d26c4d1750d5a45da6c2c7cb116d215642a898a9ae327ec6b84d8386fe160a448c34709d622426bfc79902cd35f65e08c8918d2317a6bcc36312792ef60e480d08faf2ef415747d38fa61f5c1234d758452089469f4d738ef21d6a6b8c0eb1a5d35be62e8e0318a535b63768cc50ecd35ae7ba86e91f463e944ef8f870dbd2fae14a8bea9ad311346458beb1a69359e67b80089acb33c449a8ccd14a9358e18b899f060d358667f86991829356e51282950f29355e226828d097935566988cf1126a26344bb87a09aa705dc11981f49aa31f742068b6e9a9f0a6447e4d4d8e7634da46ec9f10f8223726a5d10b221a1ca487787bc9a930c643158306976334f42788dc318791cf60ed8d3516a6332c0f48bb10c15017e39e805f1a5d351e4468c891829351602482a09a87026413f4d3d88a22b9469a468382561a0a69dc31901ba0c1a69ccaa7188d34de4fd84369a5b1dfc41e880488f734bc5d4847a850f0a146b382869a570eac6924d2995e22e7c5b746838de61a0a693cfeb05963fb2692cd350922359c2494d23860e35dc1864d218cf619a266accd504dd204e4098fe31fa9347e66286790f49340618c883384a20c422b8cc950ae120c60ba816886bb0d74419434986ba20c2177c2ef06912b5606b8fa890672b544194cfd95aa45821a8c523220e44721a7c34f13360d4484d4c9b869e425a56bc34f2129148e2918ad686b744841ad47df81de33f23e2c0ed0f8a34ba30cc619193634ca3eec0ed0fbe34ba309c0ed0fba34ba204c4090c25324e3208d00988f04fc6494bff8256049c6274bdf97c20e0c3ca4acf8eaa09143a78bfe95731f0456741df83be29142858dff183d) (ReplayFast.packedGroup 6 0x2792437c8b5110e21ba74ecb870ffd3a6e5258e569d330d043814e8b8dc23a2a74bc3890efe189274ac73905413a4e39c8d4e9d2327541248e8fa20613548824e8d98d2317a745c57314d603b2542d09f1a66424c8538a8494eb2b6453a4e8982b6057c72d4a31945a28c25afd103220a27545af86048ef3054c0ae8e5a88331de420c4e8782e209121b3ca27148a1e520f5ca270c1506660f5836681432464490824a813f027c0c9819901413a1619589cd1ca13a0e7f582cb1fd93a0652282989bdf18e4543872f1bde1d62732cb9f16f5396e4688c1f0a8628fc6c5c885049532ae0b8876685a733ec169493d910a150a485c4551279067e0cf890b03e917560be8d8a8ba70b3c72d88028b8f276c4e98d408b2332ac2e88a370b222e1c7328ae50f8a2dc22c8c25108be32ac2e88a371cca16445e985cf0b8e174c2ea8c891ba705f472a8e691ba6226c60e8c1f111e0adc3b387730fbd1646128845f0b9e171c2e88e690b2226da733c2b90f75257645e895c9bc730c461b8d4098b3399c123476d8f9231621b3cd3306ce378c3b64e7f964a38d273ec933083139961288e649cf7289c6194e799872092a73bcacd049518ce56c8b9b16ed0a76433829c882300fc319841107f925d629d90d892e725d44b98c149cdb1ce46a24db3a2ce45ac6d94e658ba2173c69047f38fe613e270bcb8715b2385a719c68b19be161270bc7c3173e2dda6efcad9173e346a6c5c68b19961612655ce6515ca39b256ace331c2d03b671980ed19550a966c58e3301da0a923ddcd8b0f751ac60768e330d61208e6c588228a57362c295428f81da0a3a1abcd8b01da38cc56a8356857303b471982b8888f03b471984468d5703b471986aa8d9f362c71980ed15aa1b3a370c0ed0dc12b760768e3315b90d360768e3306990cf6076833c84ef03b413b45739c6615ca405ce331015002e719800b1f7a3f4a24fcddf093d13e66ef84f89ceb362c8694e739c663eea738ce331f7139be6c590d49cdb39940be85c70b9e2f4c33d858519962d8c6984323864608940fa451b917231a45e4851a9cd70aa462f4e6982fa19ec2c74e678aea222c60a4e658b9e174471b4e63910607545a34e61910630a45a34977932625da72fcb870f9e2dc272ec03f006d396e28883f89cb305cc3b34e5799f6351a6fac03f1be939560be867b0b09394e5d48a1a94eb2e1c3e78a8a867f1f3c4e042e59c66362c07682e50f7638ec19f47f59bbe1fd453a4e5182ee07dc05582849c9f3fdc7e0872296bb17e46358b5c9c9b1cec31181909c972e8c5b94e4997a61d323a2c74505dd391e0238e429c8b36e41fb4e4382e639062fb81ee9b9305d46e448df9a5e2e8c588452f93e224bc46f42f386c2239a0c2c52f05e505ae0c2816b0ecd38fe2fb83f69c7b05f46e44e3ba13a1f9c84f4ddf9a6246fc67f91c0901338cc7dd880898233f9460842cf9006377c40342cb859e0b2c1244e398d3233fc6a34e3784a2348271acd3515b22e1c3b74e339f5e094c7d84e318cf211543314d159a2a19826c3c58d1b0e16225efd10b17bd38be2ad85590fbd38b60228431179538ae5dc916c9827143c609429f98e20a7a712c8b90e9938861c082a291e307244784e1f8f6e1b925e3c24900862f1a70ec3810cf216322ffc3b9151a34fc2ff84269c3717fc1464bf98f9a2fe270cc7bd06b1385e0768b27193a32aa70ac67b0509384e2a9867b1351084e0f4821316d51226287848883e705e40f94e11974a25ea198c24718461e52145c0ed1a5e3c04549833c84170cc4076ced71db20a2c0768d2e83cb07941058b6a9c1f2e0c702c2950da536b65d18ac09ae72b5c8554d3b95de1e524d4c5e7135134566e686668eeb154c69042c586c20b1454646939a6a1a4c70f877486630cc413b8a931e0515ae69a8b830ad5344e34485e702fa37843a7858a98931f7c2928de697cf027404c8774974f34d43a18ba70c49196669a844d0cfe025c32c84c91b5a12325a7c6cb1a752d1e60d8e13183924ae69889fb125528de18b8251084500c61c18381146d00ae018802b07f9122669a838109112c3e40288031946012419581ee94ef2a3c6894273807609ca504c4d5169e29da4aec739116f1f3445b47ad97a608b2347c4c901521eb2273d0b30d1e42d21c7c7dd17161f445bd80eb168d0d7e1778ff5201108b61af8e05191e193c6b78c53189617e445f88bd04ba2bf4698847509ce1f745278549045a34c423a8afd0d321f741c780b50f2634bc07580e71aa22fac2788d35148e0e5c65f8699148e0e5c697825d0bf234544cf844d10ee2c3c70a438f8fba28243ee895d0d3205f433f838e941335cc69a422d97ce157c5328cf1111a34bc345854301d6039c6b4821b045a2fac6628c491a6a27a41c08a090da21ab42c644e786be312c3e484e6949f1f743fc84e916e127b632f8657060d139e6478c53117a0d7c698847518962bf445f8d6f11d6193c2738e0d0d3227b433f8a4f02fa0e3a3adc44b04890e3e18b85f9006a07bc0fa8e0f062e13c45d18d2f071e02d43ad809d04fe09f40558e15089600fc4cf438f89e20c5c523838f072e00fc4cf8c451c220a12707cb6f16f611243fc8b87007e383c04e827f1c2e122a707c4490eb629cc05a8d2f0a52383a70bc375133d384605582489c1f291c1cb83171c2a)))) (q (q (ReplayFast.packedGroup 6 0x3cc66348f2f9782316a796c7390ae91abe8ba91770a7217142e186ae8ffb16a43fe4f2b981e0eb406d86ec9e5303840738cbf02e635b20ccca3f0332307a793c88f18393c9662883069e47011471f4f21807e0ff278fc16102b6057c55b4f1d8b86163267eccfd22d93ace29283b71d653c6e18a83109e1f33a45264e77876e39dc0e18f0e9c6333147184f0f84ce09943768cc51e1d3c565c38c5316e22a3c3e485749de316246e6858295ab3bb47ba8ef10ae6001456a46a7998a1a9a789d0891a66427c39f8eac9d973c4c6994e7784ca099c54f845f0bee3b2c3768cc50ee52b4e85990b515a639da789c2991e2329145504f0f86d21dca786c7310db53c2e6178a4c830f061c3ff4e758d1a1992356cc3b0d592cbe31586f08fcf39d43f38b2e9bab1b2c6ea4f09a14e3b925e6cb8316e1221e4438bcc9e0f153471b4f05a2064414773c4d109b234fa720c0471c81083e44088fe8333083c0cc456384a215942b18ee684c7098c1244eff855a3bf614c8c52861f0cd41874efb8bee2be277cd00d066d232672788c91d21246654684068d73136c48c43298d72140c1944e698a9a16c47344e1582fa385277bcbc90459032e03180ca9deb3e8c7384ef398ae389c62945af846616ba778ceed1eea15cc076899d0d892c4e2158b129957267c6554eef8ce219b2775c54d1ca936062328d808a6719fc2994ee98cfa3e6a07ac0f50b36164c7684ee78fbe0c1a768c5f71cd11dee3bd8ed09dcb42f473a4ee3808e2f3a770c09306c13b764d2879a95131f745444ebd84aa096412240f581ea0c9c644804702fa17dc0f788bf1d793b663e48bea9da324cc5394e4fa206441474884d909a208d21d9c42b0765360605784b49ad73ae48bb4873910a30a44398d5993261d925dfc753177d0a061408d810505310e2b98fca97f72f9462b42e185c231742fc858497ef2fec5fb860a95ff15cc3914a85a20644144ea89188e9714dc27cc74b09f1282684990a692332d5450443b185320ec2416d0bd101339d487143f58bee0fd40f74435a16610d485a47f5950a39d23ddc72f11fd1ee60c18cf48f6f00fc3d4473d862e06dc0fb461f9a660e2c21584068c3b3a0c0028bf081eb03d40db831702fa081c0fb441196e21b4c69787c50b990a6e7cc8f9b164e09840504289848233120cecfcb033903d66ac8b871912094407a8e5f187a2a3c7678b710da63af427887c91a5e22fc45a831702fa19ec2ba8c4f1a4631746ad85f9056e39540fa80350b061914328828881eb3b046ac80f50ead0a260568eb684830c5c57f423f977246b4768410d807e07ba07ac3171ab22e1c6448c3d16e21b4c62e8c5309e21f1469785f9117e0c1c698888d051235645c386d31a5e322462988bf062e2dc43e28fd51a621f2462789ff00020c1c62e85f91e0630f42788bff1f0e445c303889d188e34cc07a90891eea0a6c06b88091ce63bb41058d6b1ce23f3c4099001056a205c84f8d330e7e20747f189c5201a0cdc56b90ab218239bc41183170dbe459c877918504c600740108d271dba1b145939009088e0bbc3db89e50dca39d43dc90e90f7643ec4ba882d0fde21146848cfd06ba45b441b917d0d521fd48d688e50c4d03d611f846513da03d40b8836907d2104207ac465062e07dc0f780f5007e04341b4423f862e0eb419a810f02fa34c4513888d0bf20c5c64481f703de00d407a803f0c3a187c120823f12422464050877f1886192439e83ab137d310e5f68bf7183a182c67f86bf1a3d0a2672a817d15fe19443228cc5006a0a240578ed9177d189e31e8e50833b3f546218fdf1c9d064e87b8ca6821b32246a58d6d021a064c30e819d0c4d3b7e80482ee9dbb00740108d27164e3fd42b98fcb1fbd022604487629d6f12fc0378b0c85133b1c33d8583016217141448c1b00ca3ada76dc05f1a6e34ba76cc0c10112092276bc39109693b56022843107f93b4e7768d2f1e022a4c2234ed1a2da45f435487f482b3056469f451997b22f4c28c4d598d9635623b9c3910ee53b3e5e082e09d9b1a3433886669b8301bc1b0432986523702765c3b7082200fc27483f89d93094418b867b02fa17dc2c281f50ab615641008ec58fbe0c426accc891ab222e475e4dd393ca39d26accec51912374a1ffc4011ab20ffa6e9c31704a20c1c07780f109ee3aec22f8d4b198a374c2fc8c5c89eb319c55d84f519d23072763c67b02fa17dc66285849d8b322445f8ebc9d87169c4824cf593a233d2760cbd917823afe2fb8e549d7b314c62b85fd178217e472a497b99ee25ea75dcbd917a638da74cc31704a23a6275cc5c30b8a092275bc2b709693ad618b87ea9a9733146904975a1ca43dc6a5897522151f4e3e982470e6e0a8259ccbd3115e2ce2472cccf11c93ace22f850501ba13ea758c05f05250cb619685131b812d0633d8b409d5f337466b8d4085730ae439f87ba935726544d54ead8f721eea755ca251699338667d8ce11a8d3aa64988933048d3a9e07c80f707f102ce18280b3060d3a9600286388ae31cec2b84e9f82ea1d9a4ffca3b13fd23764a488dc959b1de474f4761910e1d82348c2bb04961cbc348476b947e2b343b54ea386660c4c18649c193de27026b4c45f1ad13a266ff8e889d173e1c7454ea197462dda74fce891461061e0c3880293cb427c69990890e7e) (q (ReplayFast.packedGroup 6 0x3c26699909f0e7e3c2267cc34709d52e764f788b9067d00265ce8cf913fa00227c8c08904893e3662e8c57117a0ab2534c32714d1254660e8a1312a2092a7c5c317133e348a4cbc9970e913e266978f030d090d2e2f3817d0d12163a192c34b06490cfe4e5833e9f0b02a409d4f83970e3a827c0c92111fd3dfe459818282cf2ea40b34f338ad2159c7bf415782ae3c623a2c7451e660bba7bfc7df146d2c8615b8b21097d3df60a986b089a31354268435ba2160d6a0fec1fd03e93dee226893e9ef325d41ad49c7938e200a606cc0d11fd3dde64d90aa9eb744341ad4f59838a2152159c5910565262e459898a8cef19dc7ac439d99de0e747ad4f73835e06a43cd851519fe094c3334b798efe2de256acccb1ea51a167ea8d311f823e1c7ba8eed04161b7c56a87230d093dc684f8d332126429c39f8ee49edf02d425e4d77838a28dc6bb8d549d431f0c7504f6d8d16332c3344f6b84a212aa21bc8b3048e1ce44f784369ed3289c5a64f67819e34ba207c9f51a62103c446818319e21e3467a4f658d16332c3314f1f911a284a1aacd2f19e23a244f8877914610cee19d83549d133a2478f4f639106305a7b0c03f0bd505661288317197e0562255c44d0955245e6978b9f02cd245648a89171a81373e4858dcf1eb53d7e6e786628a5b0edc2964ed19bea286437646859c3e1a1426b8ed11e323c5c3628155000a3a0a7aed0c11c2111a6234846b0fbe3c927abc45f1ead3d6e22a84aa92c3295c4b042838cfe02641414f598ce205127abc6990cc13cf6697873b13f611ea74cc1b71aa9136e0db8e9889a3136c2688f3c9eab17441594f5397862d8a7a7c151008a37ae02980788dcb43f488742379f3208dc7cd456b9f823f5437242c5970615ac6f5878085870b141618a8c9dd3153475f4ed982ee08cc0fb4ed19eea387c37289ad1cfb3ba47cc4e7398a20eb2738ccf314a939be7cc80a11f35240639789009adb005c0098d6c9bc300540068de08faf004c00a87d69a7304ac0a48d389ab705246ad48dd939a23725a7c1271db121561288b4e906305244a58854902b15441268830869f20541a742b5856a0d3a40bc815102d127e15a88168697127c1a5433b893e0cea411ce6f1045397673790e89c2339bc87340d781ae39ca19bd00f066d376e7d28e7099ff33fc69849ab935634c22ffc5ff1a6531261db8c4883330664699497b93fa25ea6eacae518ed2ce66438b3886cf2f141b34dbd8a9a3752623cdbd1a65247e3ed891e8d07049c3414a058256311a36bc01f00361b5a458c8b11a691dee573877a865317ec194486f926221ba4f9c7771cf9153e5028e10819f033c6ed43cb8a9e0f2a16fc05f05bd25d64ba89f285670acc2c9859b1da137d60e18e5c88ff34c44a3879713de11fa6f1c08d04fd338667d8ce096db378c8bb4add9a621e645b645bf8cf6198a159c2b3191222e43a68bd91782315c2fc8e5481470f0c2df4089814602220dac1b9036a0912372cadd0dc916fe0dc8df48b7b16fc2de82489ad735ac8ba4c31986245da6f7cff50e891ac6697815b1bdd0bbe35882ee9d932e7c5ba4b478cf61046662866285673b0420886cb056606dc07a8c891a620c5c75a8ec91aaa09446978347060e1f145cf81679a5e1e6467d8a2d0eba059c4688b47183e22147a6ca410c7108060db8d5502fa080439e441185660c5c5c384109e2b1f243e682469d9b19e43344e7f973630f26aac31704a20c32670c9d119c11e163c78784930326046aa4e6383a6305a4ddc67b137538563c88edc9a8f331472a4b7996861e0238fc5730e3d2466391829b0ae51bbe62886ee8edb2e0c5bc4597973e165a159c91901ea32243b686cb1d760aca3b6c91901ea322473142b3856634bc5cf8e0a856703ac3658d3119f622346a38b37056634c4755876d189d0ace18b82511d6a385418588bf068e0acc4c889a519e9398e5e68a8f1e2a1f2414c85751d5531665c387c31cc9246648c80f51a622f4c68e8f51189d246607a8c891d82094462c845f0d963b3473186cb04a2322429480eb1d6a256c69888bf068e043c19a8cfb111a316c21b8d4705a617e402f82b71a660ca41db89189cc734bc6988cfb111a1e644fd8a131a8e1e6c5988e630c721f0c2714e77811a331262ccc5901ea32246ef8b871cee34c407a8ec119f6351c5988cd09cef34c4697831704a2348c45f8ec119f622346a38b31166e2dd43ee895b068e0acc4c88cf5134a385262cc0f51e9a34bc7a78d3101d614a4365845f0f06322467d876d1ea20a6473b8f5119f6379c1db8d3314962e6c62c4e779cfe39dc6998a4b1736316273fc88d19f6256c1a38d17132239fc3c88cf50d16341262ccdbd18b13d3e07a8d311e9e3d4667d8a4917aa351a7a7c0f51a621db414c8c891e293d3607a8f4a9ca734cc5258e529e9734c467d879913f6223454042a7854e0d6a759c6cb1d653d2618e81bf1c8d270645c89c093cb2a7c50a4809a1ee27944044dc1873637027a3cd331746286a443c9fb110d3d160df83689e873c640aa8f1694ef29dc1164f41855a08b26c0c5311b013b660978ed89cbb039c72e4f3f96fa2e545bc4f3d846a09226f6c68b0cf2182a135c26b1ae905661a0831082af3c5c0ab8158852f37b414b4f3b94263ce667f8cf11e6f117c68a4f35868e2412799c72b1fad) (ReplayFast.packedGroup 6 0x1aac177498b8252262a0acc1b702b11f4e56c8c58869b0aa43e9419d869a0672681c0111a052b560948ad49d0b272c7424dc7869a3f9a08cc1191a6511a66e384689ce32bc47384ab992762ae26c2c1271b090a7e2a98bd919120a7a1cbc3971a693a0e4e68e829e6707147de416f801e05ba2f4c3b90bd13aae7da8d3296f32de469a4b9d9ba23cca497c92f17391dae3b58d3295d72b6c755408788ca099c06c808694e72bf4539496f89e225ba165c9a50595268e57589a29ab704ac6ad487d89fe21f23b4c7691a65408604b8bb28033006c00c8b26a03f008400e8b26a03b34d41bd84c51a49271e42089c69d1b321c746501b990e37fa162c2c51a69283e2c58a0f03e9232e4658902948323441258a4116d540660be85f70df909d618d8274a02f0a34692500da01a34d265ac25319fe32d43304dc19a6637041cd8426a02b0d846afcd33080e357c21350139a6a0e042bb462d8d120de43164d839d72360c124434b8a9609242d8837f069522860af815b19122282808c77d100d3f664e68e851fb1283e01a8a0e87f701241fd500f9a6a0e04431500d86ea122a6c2c2a91b09402e2f68bcaa0132f4c7fa50078fb640165d181148fc3321c3f08c529f873f0c62b4397812e1324247436d872e0db26cbcd330c2e01747e38d96a00717b477140cb8da2032c24949838dda32fc4c14fff9a7a2b946924d0f9a1e091236cc7c11ffe1c4c36c4fff94f22bec3e944919a6a143c02184909ffb0ee47508d3285030d84161809705013fee5798e7e9feb321c6b74ff389e214a45b94b2f98d2193a32ec5670ad219745974d43863219fc1288d429fe3094433f8b149f772f047dd4f2388623c8a539c94d14e51c6e5c5871a9fdf1fe45c5840089730adc52584b8945732245e98a2a9fd332546db43d784920df41eb4fe7833a3b7a21ccb9b087136968868844976b0e046d2407b812e01ec14046dd8ff234d41d58bb309261b745da4291911e0a427f2c09916960cca530c4c5071629827f0c3271a853f7653c88c1118610327edc3a5048e10343d94fd9919a09227ebcae50ead01ce039807a89a3136426843338eaa0cca7e9c40d1ac93e1669781411f091f5e05787d69fa31b4431b498b9112262a316c17d0c593f1e6dc841e9f8b315c7e1ce2918a93efe1ba83e90ee51ffe195831d0ffd3ef645f8fbb9912316a035c07500d612ea2e4c31d0b913da612283e91a0524c65ec8c891add1d8649887609a072b2c6814bb39a6a2ecc246407b9a6a01ec5d98f68938b3f246988fe5138939ce18e8e729f73007400c80a9075612ea7dbc783170e200a7b8cd331736292c3c54f6980f601cc2464ec98f863b223a4cd2f13f61f0c39d87489dc314945efc39b00dd067610587f71f1e3bd40ce474596be2f7a355c6ab0e892db65b69174969302345a44dbb9a66107c6dd84069d070cac0be81ee964713fc591459797162bc42cb4e6b8de6317a0f9c3ab10f207ca13cc5f90bce37f2134c27904d2348a2b9c6c9127d0bbe10587f71f1e3bd436f8573033a3f041778fd494df17b45374e658186107a2d9c17b0b66161a5a4c17d1691382678987bc81072b64732407d810601f47784da182f23bc25decda10b092b561d28d8e92df0adc556841c8d0f05ec77042758d0e09d235bcae515a918a62958824886b0e2c314432d8d6e0cb2161c42b08620b0a199cbbd04890b26199896e85870b2416141199dca3dc421a81191d06387a6b6ca0712112f165e28f6895bb34c464f8adc832743940c9442183a21b342ee42cd80aa10820b7c16f030235b2164c2cd059209222dcc5b904d923b612a88ec95632ac45568c1e8f3f1e6c3cf8e091a6107563cc8389148233ec59d41b3836607543cd487f8d2a34fa37ac695030917a62f686f4865b17a419640c58d92034c73540bf817e031420f486590fe2192618cc3122e93ed602a8431180139d629284fa9cd707441a08d009bff31a45e08e6a93472f6c4d14dab9fea0cda165c9a11b560b2a0abcf191e2e05540ab467197b2314a2dec6711ce9055e64e85bd02ad307e60f8dff183506862fb81a09f3f2f0474445fd95c62b9c15485fc834332240d082b315c6164457382a91f3e17f472a4f9f95c62b9c46bc2a91de5080646b8d3083433e7c0d086c91d82314a0d0c20103413ece65b8c529f6332dc6294fafa182208a0b3c1671a5d3b4e7768d2f1e023b4c5498e1f0e5615aa7cfcf9f1eaa2b9c57182989f53153434c8664888f15ac2238fa89f5b1c648444fab9b0233127d4c72b1c3d3e7e10081a09933179c30cc3171f3d06867d485d1056618640d08c9915c60a640be867b17f72fec6294fa98c32326415981a115c60a642c88ebb18a53e9e5e984828c33186464c82b315c62b9c45985911d82314a7d1c32716d1186664c8fa30c321b247608c529aab3cb46254619856634c457282510c320d1c4fd8d5512b634bc0e180e11a9518667d1861919323b0412882b315d22b947d28cff1a293e96698888d03063e863878fa10f413e8e15988bd116a0a5254bc26701c2256a241cd3119e222342418a9703063e860d389509f3f05f40fa4f9d935a3e5e26b8e7c8c3318647744f2187763c8230cc2b315c62b9c14c85910c323bca7cac6cb062e158a6b8c3471ae2256a7c9c67b04a2198a358c6b10495215e02381bf10ad))) (q (q (ReplayFast.packedGroup 6 0x20469a80051a5e03ac0b48d33089a0c0c17d8663073e3414643866d19fe038407383810bee012c2888a4f0afe2bec154902b04e2223c0cd8c1d056e32ec0b98d0e84e30bec18180811a6a0014697844d1a0a17dc17f866d19fe3ca444b82ab02fa32ea025c1691a66001469780811a6a113418182fb0bee0e0433682ff05d2124c36888fb093a21ec31b804b113e092403f8f2882d3001469780eb06060bec309816917161f4464586630b3a15fc6598cb7189d05a60028d2f01d6039c040830305fe0bec30982e904e20c0c17d8669117205a449d833f0e0105a617482fb05fe0c0c04087f9117205a2138c271125e34c2138c8b91a6a0a44138866316e232cc6448fb285232dc464581690cc509c61b1846f1b9105a669a8bd319121a041c0816918a610042ee860d05861ed20b4c5f90bca316a002c0811a6a0c0c17d80050cf219a2002c005129234c2002c8b917a60014699885f02d214fc0408d3505fe0bec14887df20563a343164169800a34cc42f8be10a7e03bc07880811a6a0bfc17d8951000a34cc42f8be10a7e0bfc17d827113720aa400087df02e6396444d8d3102d2223c53f870f0f4231344b94271800a34cc42f8be1010234d417f82fb0c260ba4698867904e232824a8c9f5117223ac39d89511776409a4b9ca4512e525466998001203618b48154271939638f43da817d04e2321c62f485f90be2524698485f85d20bec17f8081000a217c309895115510a4672c889b0521217e6998d3514f2380c57e8afb13622f8c42f834c9363184c6998a791a6a0e0470185f7009634f47258fdd190e317c55c8689072e1b7431b8c6b1ca1217e024885e8ba7143c023885e800b020469a8ab90d12001417f82fb0c260ba44fc8e3d02fa027404b83810bee26c474285d2936302741c085f706c23fbc58749519a6a0e0434489cd1d0a17dc0be80350e0d247e2f286110bb923665788ec8881f1004288840e8ba7201c2e9458f809223640f7440f87fa01243858800800b103c0408d3505fe0bec174891f157238f4344817d0f6a09c400289491a61001634487b51c7a025c04e817d0bf238b41c090190b1e31ac3a0836104920ffc00285110c722af44d8892284e3025c34485f918e231a4507837f04e1247e20780811a6a05f42fc8843108233ac6718abb0df91c161c087048e0734d422488fa881f22e4181808105fe1c0c5e9891f17a617a4644840e923f322462d4703a06617dc69a8381117231545e48dca81030bec17f82f705d20204697870306063f5c69048c38bca16442ee4785907a2d0c3c240818102272c698830305f6184c6908ca11186230455388e481030bec174867b02fa09fc04e8d3113e2247c18180810c262e1c27989c70cc626dc572894919fe1a645bd8ba5172e3aec5328cc7198235044468c7f034e254460e8187043626d462f49239a6226844914b679d4a092248fc30305f6184c6908bee8a5f011461f42f3988a283a07bc0991b922b3a040c5f701ba034c697830305fe401c69982e905f6036c06c867b01ee19ec06e80d31a5e0c0c17f90071a660ba417d80db01b2184c5748bcd1aae0da433481750102370a07bc6630cda2a2467f80f7200e34cc30980f92092391c698852f16b103de07b8ae517a62d9a07bc0f702ea412207bce41010209fc12283771d4d02063b3891f20960a1413f808101ee0bca6abd0071a663d248244cbb8cf21be41c08c2b0b1d048e0918d569967071469886c9206632cc65b8d2f209e32ec57d8afd05321b246448fa513de35da828c2b70736383278ec37f1e39413e36485e88673188c19c818f049541361c08f22821b17b43a7817d0219412e0ba80171d7a19ec6224489891234d2824ccc5048a0da4823c3770ee50e7e34c839e942b1b246bb45178d32145a0e4c1c9078e28520d3c7a1034e1c3a822cd2f0fb62e8c3114cb58a2a32d43cd486b862e21aa1b9c72f121e0dca7b1cc3b1ec53566129892a90e321c46ac504397aa2baa820c34706822642681ccfb1a6100f606d803d1a0540fe4578fc2a07b40ec3798fc2a0772f5462e50399a5e1e645cf89f10fb61d7253dc25114f532864a48ca08243229c6478bfa823b048408e86030de910e621c8d3286430c843c3455182e615442c44309868e27bc18450379a6233fc4468a80a06b099472c50338bda0ee453650319a6233ec7d2502f9062091a5ddc88f17753fc604c8ff094bb1a642268a5ca05b18043078d3ea04f09143a78e589777323c47e4425856e10921c6c38d04911cb662886f08e2317e42f28fc285431c4439682a096f313fc5dd43fb95e22e6c3e683fb16f51ebe1c18b78887b407c21e43fb97a61f3481388bd20561ebc3fc8a4b1736321c62f85f90e720fea815cbd30867321c62943fb8f162b04150843307f529f65e98c8714f940a61a3834111e905963cc8164a04f2bc45cd8b8b0f9a2dea7afcf5f0ccd40961cd85310981408e4538fba9fcf154c3648e36820333fc34c81010a8537664238b6c9b6f33fc34c8db690670c5c4194d8599f634c25f0cbe1055a1cdc6c240df818e037c2c14b2387822c8a403c049100d21fe19389f88b671a3443f404d809a09120d7cdd91b5e16ca0d4c1af03521e6a7ecc9ad1a613ef633d82510f693ed669787c3173e138a713c32b13960c1a62cc9cb1fb113d671384f48d57) (ReplayFast.packedGroup 6 0xf256ac94b15a911862308bbe88332bb420c4b9380222e4a18fc50d063d006e1c5801a978b003c8254adb95b62f120b7c1cb02dd3a165c5840d0da531364098c4c9cb33be415a4c4d989a0ad2727c8b914d909de13b87f68d071cdc34141419a623f5439589f8812b050404a81129c8f1e6467d8db4912b0df4385444b8896225257ac94715e939162ba8c529c832f4c5ff422f9c9e08bc1188f049c7b03245074441862e1102714cc871d9d388e3468eee9c032e2c3e7833e99cf325467348f18bce23c42ee4db1992a36c415d824a9697026433f8b4a9bff34d41c084551fa12d2e12a8b4a9683156c5a04dfb802a003475e8b4880833f84193817704920dc40204721993a3d0c39086c48f3b02c42f741a3834606ac3ce45b58b6a16326e4cdc9141d374664a84369b9b23c48134dc9819216123b3cd35089240720c0c363127d05b60b681810ad21d9a3f3cf090fce3b9215ec2bd1f21370e3ee87cf060936fe22f8cec9b7722347f44da99a6a143c8074d7799123e9a5ddc5311775355e700900c8fab34bc3ea8793132d353618b86429a3719ec7d446eb9a5e2e7c3754d0b848a00fc7b44013802a004c3658ec4972700545c9425984b23af45c9c3771d8d10664a6841891f72e4c47d469f97821a7a2bbcea91a61137e69a80910aed137626f84dd1ae933ae1e086c70bb9338e1dc81d1123d331e2ae86c918192efe00a8013177d3036128889a9813302460645018d9a1402528ca51100933066d88dfb19cd26864d08d309137113444d4cb78a2213fc7254697a13e34cc39f881c899f0df4124423d847a133a159cd350d2e0aca659c88d1211040646888e1020101060208112810b267c04246978706182a2eacd350d2e1dbc1c185d4994b06dc1f74ca1828236a247cc9fb11f1131626280c701ea34d2641c6ed0d921ec263fc4bd0f5602d467f870e91f31cec5d188f898c31a2c3b74b439f0e1d445a14c5593ae27347e09001189b271477c4c478f9e3a7261fc3171e4919963338dd10cc9033609581270199309e19a8f1a984b0f047fe4c23971615fa04dc17701360a1260cc3ab20420922609ce8b0e4519d667f866688e70a14622809b049111c6239847104fd0cc652483308bf734cc5258c95188d0c7e18f86bb0bf619d2449cd3508b6224a476c56511d92fce3318bd90aa610ca40dcb871c09206640c881b1c7642aa5f1c6991b7d2c465888d2e8f1734cc5d18a450f152f863c98574977709141b48ed6973332546a646df84161b7a5c0cb810f010646699873b13f62e8c47c819097030e0c7194b7d856e29146c08d328fc734cc7a38c8f03ce1f8a131cc9d1e86098c3624b6b9e2234ca5a1cf8f1de92bd62ba82aa95a32f642ae8b6a87670f1c609401b8042006c1d94ab98362074c2a14aa9983238a460b4aa7991e315a53fc6990a9a1a72025c3b9009505960958d2f13f6298c5cf81648c672e1c3194a6d991e3bca4fccfe31ff1272e34c844d0f4920ee7a1861c8fdb1fb441d47d18f8a1f447118b18938f2bbc14c43f998d20fe22b0c44d0ac11bae69789fb0dd526e667f89b59782322460e49b1991e341a4b9cd35089a19fc5d9492581b218ac1c383751249254633f801d0c261b723bbc77714e5129e5c28b7d094d24ee6448bf288a31144226893a929f234460f493b9a3634d21d9c3ab06f60eca47dcb8116e922a61dc8ef291371a6461248958722225a43ccae70831217e6138c2914610d565e183548ebb2b643ae8d348f23017c6dd43f9808e17e41fc409b813602ac0fa47858bf217b462d475d95e22bd449f4701849625dc3c8898e8db32e1c19f43f99c8a0fe21c6cc9f13810b3669983610c2e0b341c6401d804200740bb88690e791a063bf87848c6f089c39e40cd85520a22039cd35194a025c03980cc8c2717e463588cc87f317e402383f88c1b34d404c867f201911be6418c6118b50d36697884317321d7219fcb731c462dc2181c9f51ef90bfe6118e7e85f7253c69742e999123982160c17d00690a266438c5283fb34cc1db9014817b17dc6e68de1051100160028bd903fa0aaa014c0bd0052091213cc17d1c8109c62fb827083fb154c002419b9a6a0eac5d940058c260bec181819b1a5e03ac0fe8d35000a0c0c17d833f033634bc075830305f63b347eb8005033634bc075861305f60c0c76682c101c20bfc174827905f60c0c76686131a1634c213cc34d0bee0e047218e59008a0f8403f83ab04f10d361c387ac867f34cc1dc8ecd17a60aae45c82919912314a13cc6791ad2124a0fecb8717de2dc457485be833700140cd81fd07722f4c13c8c891add09e60cd800503fa184c1db82ff05f60ba42fb82791c86396402283e107b601fc5f78d35075635a46924279833600140fe8613076e0bec17483e900ce2fbc69a8ab91c7907f6699819b000a184c27b8ba3200e29e45b98d3d0ff207f413c838700ce404a13ccfdd205509c644a88790756011448341fd9a662e8c00284f7033629e457d82ff05d234cc56881fd04be2b4445486d883fb097c72180490699066e17d83031a4105a6638903e810319e41cf4005810234d43448004809717945364005800a34bc0408d3506060bfc17d82e902d234cc22686631a62321c0258b39071e2bec57e82791bfe0aa47d885dd1caa0de465f8f2904be05cc0fe84368097)) (q (ReplayFast.packedGroup 6 0x294c50186a90fe60cec2a0c54115db20e441b84a522cd2b7e8ad8a528d9f4274699881d1f5a251a152c6cf221a0a921a8d10b06a11fa63f4917a906f2ee441b4a53977245ba4f2d0fd222120ae87d882a902743ec888400b8016204a429d1ad10a51fce8d687f284332dbc10c8b70851f31ac14743318662091a422c5751841040609481008ff7003c655400d801a27923e5c7cd1a8901ce654807700e50e8664583a08e0b1c1469a45f197461fea2dcc9351619151e56f8d3482cb294c6994117824e04a40b2404b8a96012a088c1170221114e3e58844877b114c1de43d387a6151a12ac5f10b7105b612a816c88970ed42254ad5837e2bb201ec00d00791ba60978ad487a3326c1e845b784161ba20a2c5b7028909de13b8ef497eb322445c8c5a92eb0dd41fc48498bee37fa11ec23d1a65211e6ec8849108d0ece1c083b2915b03b46f7405780ae07221aac7cf1a5e2e8c1aa44f9851a13e2422c8ad17e914de5b8857f15f622ca27cc5071e110b1e05782c689371bb40404359a2ce43bc4ba87bd108a456c8b58a030d52150419d84f90a6e45e46d9917522ee126c1ac449d893a343a7d9c0a9096d33564c38cd49f631cec4844fa7807a1aaa7cdc6cb1bcd2dfe5cb8b7f16e51fbe87787ee9f330e6c8b34de78a4a0edc6f34f91901e08023f7c7ef15ae43ea7c7d0ef1056209487d853b21b2319269ccc891e3d2b5e56b8d3918313dc678c88511e2d159622f844d200e34d20b5c56502d53da64578c6f1f85126e61d85c516bd014669783ab00a2126a733c92f1a610b9684e8d3305ca1c6473343d1a13a34cc7bb8f68809b0f440264f6f8bee161c42c85b080433fb44d08fea803f008400f84e695a7057c0b08ad29ed33d747d68c649c3334d486d853b1c311fee69984f11f8e1fea71fc0470a1e0e042e98db91c7d310e6218fde996b1e3465a4f63837633aa7a1c29518ed3cbe2068b7099ab33a466a4213852a084a792c03f0e9d398e0248906836306c47314c4393be310a352c9770d493c8e4978d309dbf34d4784904d075523e622680170ab223e226ecd3509fe1372352c6a50495225e7728c18877b0ef444b48d79cfe3fec57788d6961b333473846d18bee34d433c83811e461b44586448b9a6a143c047848a99373ddc76f4c65a12231925edc5530bca0f045ed44dd9a6a0e0433c8f090da2137238fcc430e3d32060de81bb205519ae34c854d0cd5053e69780a9029e04d2632c98b193521866408c6518ad12861e084ff10c1126e24d84a102653c6e1be81a09e23011c0248c469337156c4cd4f099a6a0e0433c84929b2f34cc1cd85311b2d122e69a83810cf2122a2c6ccc50b192a2e76a84e51e4517665788a8a887b2f6445f85d918a50b960768e1f21123ab421e82e49ddf17e42f3864e8d6704a409586b289a72f0c2694cbd95ca32f2427c45509fe14b2423c8470a72213c5b64edf8e7e3d72762cfc116d137fe1c0840295bf026456f423d990e3dc211bcf991f3608dc11e8b2689cb1fe42728b709b8b05047e089c4928b42444a24d8f80be3b120e6c12f025223840e6411d8aa6047225bc4b71b8a12f2610c2470552363a601c7c318052f6e69a867909fe37fa545cb8b15151b9e84986e68b6b0d1c4f8830483bb0da41cf413f9a6204fc76f8bdb0d9233c4128888d1a6632545228c2103ba0e0c2ae867b0b6a0d9c44d8d348b6b17dc2da413f9a6604ac09f81491fb53b7e6998a4517b6325424c8d309aff179c72a449999e212623adccf11b75113e227875a9acf34bc5cf87db13e235fa642cc851acd32760768aff193a39f2127c0e1049e02222dcc2310b713b5e0dd85ed119933ae2f68cea8bc7178c3d44bdf8d322f7a569cad30e7e34ca71dcfaf1a72208a5a1c20b16863dd2477c24511de05d437e4c9b9eba326c69cce3b214d2c6e58d8d389a531f6c6944e79807a0912160c3170581225621588949bb7071418b83108eb320f433e421393fe091a0f2c21303ca1e022a3c1d90071148636485530bb910b6699842d0a42109a28bcae51916145a17dc75905f63dba0a6cd6b029a151a6c6cc171ec639e2105c20b1dea376c6c686de8bbf03ac1a0830487af177c1eb44dd89ba21a26bace1f164e2bfa5b4c71f0fee36ba5b1cd2f1e022a4c370408ba006022c5b444d399962b945b144cd90d213342698d749d8b017447e4ebb80be10fa3e3c69907363602359c7c7139a1aca753c6990a653a9600283109cbb0a543ab4e5986d2346a163c05d058d38464d087649b5f3f5457f45878b1636bc2c34b0d9c3a2ef4586476d95ca1db2626c6e918861d447ba480b901631324a8c00b0e46204c0a08e58851f11344a84101825e040213bc277051d326e8618e109833430c72e4823a186208a56bd0c11cb9206664d88189317326c856494795ae20624a2cad721590cde7fb83368fef3fdc76f40d781ae3f32391c0d71f9d002e06b800a81db03b439146e981da3f2a105c20b0dd11d4e10587f6857b1d4c15e41918f86064248fcc191a6923e600a8fbe823b0ee448f41118222047221bc947128a10da355c3e9209106760ce86aa839b05244c5416d839a05b2280c7c311f10f3e1e785008027099c0094e8d95ca2392745cc871e5d2df65248b7c8b1f05fc2c74bbf876a411a040c44d0101114622f845095db156c81a403d8776) (ReplayFast.packedGroup 6 0x1f3c4758b8716e22d3c5718bd71ba120ee22f86cb0cf609445f948319b5e0cda3d6cc510a6d15ce698857300523f5c6de894913de22e46bb4779991e229c660476b8e6622346738769117e33e23b4cc95111a10fa052cc9501491d6e30391788ae734cc014875b0ae61b2c3b445238a4632f23adcd330ae600a46ea875b1a5d1da65c38ae51b6629da3add02b04a222fc6cc45738d9234cc2b98dd5005115ce18b81c51a5e0944691453795f2267c70345238dc20d7c24acf711075115e441852286cb1f146bd8bee86ab115c80c404f89fe0f0436686890bca152c1c088c316a207640eb8d19012e0d9424a40299a6600a40278355191e22e4779435586aa00a469a85370d92094433f844d1ebe15ca29bc3550d92094469a867f009e00a469987cf1ef612ac35f844d198e34c45ec8cff1a2227bc6dd825b192a22345228c9f12223e84672803f1a990d5602780291a660d5464788b91de513de77684f715fd0d56698804f129227bc68681c5062e17b40148d351a660d546638d3486ab1d6c64a8bc3111a33c41aa844d0cfe1284128809b0a6e000c7d045378dba27bc3e78b730a6e2aac47a469b9b56135c33244a188921b34250419d9f823bb45a18fc91fbe06740ae815f1fb21a6a0cecfc116863f247ef8f870dbe39f464e819c8d371b14456419d833a20ec6f746659b560cdc4d68e7d15fd13de4ce80ed193a057c362434b9f823e1c6f78f970339079e57f8fd91c3d04060e283170d12179c04d834a809f00a469a8d3303ce13dc647804f09ee079c69a80290202079c53f8d348203186c5e0844d0d7e193c2fc824117da347c67f869b1a61013e697873b1746013c3328d34809f2f043c5810119a2313c02789fb1a6104060808d308d3722344da466584a2153475344f783ce00a469a8d330d9213dc64a8a151a5e1cec3c58d31020334bc5d187c30e763254446850113f62a1c7bd8f6b1b6e04045ec8cff147e1de434d45739a6634bc5d187c3192a094433f844d0ae619945ec8cff1a6227ec56644f7998e34d20f3c0291a66079c77b84f71a61149e5e18c951a5e27ec6788acc83cf34c469980290a4e34bc3e18ba308ce071464c81e68a4f00a46998527142a3bda1a5c1c5062e05f41608c450695149e6998d3109ef3cf46478bc91b66285462988bf1d69119e6478bc9041f31ac23341e79a6634bc39d89fb147a323c50d876903ce28c4050820e89d331ac4538c5a884b34cc7268d2e877b2fe481742cf907a0b3a16ac8311ad9048669a83810bca2d042a98689067e32442888fd111260e1a014c0291fce0482086c6cb070a32ca014cd350d1234cc014838102fa40645ec82a311d500a669a86891a6600a4647901911322f641168c53047a23cc16a40298d9204341298d350d1234cc64783171bc2071480c86f70846348c22b85570e9e00a41a387c5077a34bc012873b0a7e2e8c805876b014a18fa20bc94d08ea291420b4423862e108a20bc3a5192a1262086c10d1fce04821c2c0ef01e238c2086cd35084a34d41c0810d0d1234cc1c28527191e229c62b86710f5a105c2fc84e909ee13cc7e84425817a40621c2c10d077a34cc5fc8c8f114e2f4c62f8425114e323c5e98c5f1a6a0e0434480e101ce1d3c585817f02ea0e141c3844f081a293c52944259a5e1cec5d18d51070a222446543bd9a6603ac697873b1a6a03c407785e50e9e1bf464781750fbe0ef45d1842497131a242f3817d0c5a071418b8de1058207bc012874f1a26267c2c28741188a2e22086c10d1fce048669a8d631a6634d41c0868902fa04826b1c0bd203104360868d350ca6406222bc5e50d1209046f0874e821b34cc0868d350d12406444c8bd91a623a6c11641c99a6a115c26f410d9a6a1a246999019113218b464a8dff0d12071418b8de11a62358c0868309111a3aec0e44dff992a2f642f28d3119e227bc44684991f4a3e8452281c7114622cc672825d1e4a1ea26ecc88d192a1cec4fd843e9b672bc473f4d6d8a92091a6a2c3a51f4133963998f80999331445074cbd9faa3f7c698835f1f3a2da2659c2510d1211046f081c3037e33146bc4b438ea62d0a551cbc3154532b66358e6a99570a647244aa3999e24d46788cbc90cb219412546bd990e1cec14c89fb1965192e32586450d791bce3798aa2810f021c3554a5f9e921aaa4cbc9fb132d19ce5d187c314610c86339832092f329fc8b346f3891234c47468fe70de62f546448d6e8de7122469889790ef61bcc6648fc313f622346448a5f190b1cd45d2c8cf121107565cf8ad903a9186e6359022830b186c0c24a0194022e946424c9b8e7635b25c2cae30da506161a1818487df034c1f74829903e20a428a4b19a30a1aa2150d08918ca0a82208c67908212a7e3e18b188a0b15d46b744fb8a0a2a7c27d49799e4625e469749d9970a27646724c4198e23f12610c68b1c691086300842092fb3ddc8488f8f214e20bc77288350fde25f2586c3510a811c667d78e3b0e3232b2529cc6b18e217e47e84541a2ae2c3206ad1570a8102fe05f80d51cca3bc21ebc5f707ad0a866e9823e851322bc14487e1054215d2501c455192115065298a030d521fcc2a0832497731fcc6c48c40847f438c41590f7105e279411f427793be09da11fc8351a1208fa586d15b161925f64298d09067625f43f94b0da2ae))))) (q (q (q (ReplayFast.packedGroup 6 0x34bc3cc89fb1f0e0a7c172918522ae3f2469a90d90e523d7441387c3173e3ed47be8a2d0a720754010899d16d2374c87186e5069220d4429833b0fe61aa48be8e2b06b61f947898e1f1faa0ae20eac1d50c7115ce18682e504a2366c7838025061a34c467d888d1912094433d817d17260c5c7de827f1a4631440348a971a0a0d1c70a87b8873f0c6c546430d861a0b96012839f1a5e0b94128854d0fa6226c69a44f7a08632aa1cfc3171a6213dc68682e504a2348c128867b13762e4c6288069073d1506075884e81631534128867b02fa0c5c05844f785ca094433d831713762e4c1eb8069073d0f5e0be83170bee1eb21c2c3471b1d0b9669880251ea232241c280251a623d44720847504a219ec5e98cf31912223460e817d062e3ef42fb8c4504fe31d4356809d0b160e642ad8559053232fc1729030870b34bc495855f08ea0c2e14c8d9e85cb0d1c4f7830a804f009c47742b99dda2262050cd35170e35ac6c487af151500967e08eed16863f247c38025014219ec64482b90ea2229c698888d05ca40041288e3716d22f642ad8559053e316c65f835885cb1f3c1eb8d6885733bb41288d2117b20aac8008118853f3bb45b140a197a632246b780251dda13dc8008118804b009484f90ef230a455c0148eed0ea63f0406b8b43138a002c0508f07053e322469a90db0a7634c415c88a70ae60e141a7869707a2445c295882b130a38dc4178d0917b2150462d8ca718e2202215cc0a11e0e0a7c15c8d34853f028433d8025230a00a477687531f82035c5a189c522ce322414f844d1a6216844538573070a445c1eb8e3717b2316c6388e370ab6455c0148eed0ea63f0406b8b43138a002c1a78697213e3ddc1728d3121121cfc47c897d22ea45dc61c85231a5e32fc65945a185720a7a291cb870f8627ec426869087af1f3c4e6825113823414291438584a20e146f342b9817a406214fd1670142009484f90ef230a3f047768b430ea6035c4e2800b21b20ae414f82b9114e32240508d31111a0c3471b825117b2156c2ac8c5b0fbe0d6214fd1171a6215cc1a786970a560f5c6e9829f1c6d15ce77c825118aa400469087cf17b22704291cbff15e90d664698f3512b50ae686c80a11eea34c41ac888d1f0e3bb436f817d1912028433d8025213e43bc8c2915700523f045a18fc90ea6035c4e2800b0a4a3f547ef869b069e1a5c1e8852b10560c348008e3704a20c5c7de8dbf17b2156c2ac8f391376311471c87df1e3e0adc2208c3f12b622fc7998065068e17e425b899119ea274406f8bf1134a18143628b270f36261457f878d0692387c78187f50572438c7bc87bd0fca2c321accc8904a234845ec8671087a0aac5ff88b508821f145f5430d991222e41288d210ce1028605088a717a6322462940a181420c5c0be8efb0bee094433d839f1e8a381a050c0a1017a40620d9cc450136360a050cc8917a634c44468cf1183a284c27b831702fa34d45c38ae504a20d647248eef117e0c34691830703de18641a38d2f0f8a01247058d2d014223fc40f872f03650d6687780291dda1d4c7e080d7168613dc800880b004a271477c8697213e3ddc17290d907a220ac69a8ae5143a2e1c6988bd320a2459c8c291572112374c84887ef06920d6418b817d1df617dc1288c8917a622346788c1d0cf626ec22f8c450ae6331432685228ae7161c75c857300690d6688b8d091c5620e41ac8f131f121b4a0d9c1b3049515ce45f8c528a47019425a44f7917239220f3c5990b42162a00ccfc10d5e14e400c81e683273f044ea8e8f032635d21ebd1571a6a43641e890e3105643dc41789e51a1215047158ca71072440c88289d510a62d545dc833a82333f045a18fc91f0e3dd436f8cbc803f046400f8ee485cb1cfc7d740b1988a0f5a012cc8f05ca19ec1a58e3704a202c439d8d310a0222344fd8b991bb223fc45f817d062e11044dd8c4500ce19f46628025120d02c6172834b1c6e156c2ac8bd90cf600a46978cbf04a230fc69884650162199c5578e38869719ec452834a8163094422080b112b50d2e45c825117e50b965e9822c833b3f047818fd51f0e3bb47ba86df0a4634bc5a18fc91fbe34c46f7819d135a3dc41a541938042349c5af40b1917e40a2014cd33005213dc36586c9169e0b940588a6d116a22f414c829506cd02c62b9867b1a6613dc36580290d922d3c12880b11a362ba42318465151e064a172cad91cfd064e28285750c9e0c5c0be8c510bf214da058d0ef0ae619ec8ab8d33107613dc3658029170e1b242218f031a5e2d3c8c291170d761b0c77687531f82035c5a190011016271477c86cf04a242747e48f8722ce14147ba83170f6a05f436f8cbd1eee1c647c48c451faa424c85387e718321fbc41583491a1238ac06a883922b6214c19287f30d5245f48ba91770d4636246b580b11876055c7ec801916be0b940c94505991e2fe428248ad9d2e092a27bcd3109ae34cc2b9883b1c6e0c5c64a8251087a348a26bc88d1a66325469787490e7627ec3c587931a9d06767e08f751f0e3bb436f84f716863f247ef8def09ae0672291caff14d613da24acfc11dda2d0c7e48fd51fbe3e1c29143379f823bb45a18fc91fbe1d4c06b89c51b560cdc24a8c12803f007c5698918913334bc7808a93182520ee45c8d33005215cc6988fe71076) (q (ReplayFast.packedGroup 6 0x4e406b8b43138a205c014873f213e20746978df5027a43642958d350e52209c4178ad9062e19ec6d1817d188a17dc78186c9230a1aec36191671f0e1b946848e2b01aa20e48ad8853194e0c943f287f31e261aa48be91750d4602846c481570f9e052c3709001003104f62fb867b070237846a3410d9f1e20bc058d0ef213e42246b9916722ae42446e982a10fde438c8ba91771a1243dc61d85c50e8a0352036c06d0d960082036c06d01621f0c5f740b19a6a0084329901880db01b40588bd300520c5c01085f702fa34bc2988d3120a2192432986570c7a39545c98d8100de0df4664406d80da32245e98d6e81632f4c010810d04a217dc058806d191235ba058c31702fa18f45c980b11376381c1eb804505fa0bc4032813d03d9060669889491a6227bc241410d80da043209cc0d7001504365e98d311ea2043468e8c4e821b322469a8d631add03262f283b906fa10ac200406d8d920082015c32b139a07d2011c02b00460084036867b04a21b2c3e18c7d1f5101b6010806d00561b2c064401f9f821d4c06b8b43138a3f547e48fdf1a623e1c7ba86df0d36427c6b981192122429c00f8ad681932b14742812f029232aa015c02b04a2008c06481c3037e3962064c0c900da008401586cb04a20c5c0be802314fe346c69a8c8b169e2a3c2ba864f1dde0b041ea41018aea313a015c0210d9601b4064802b0042008c014810d15ca3644777864f15122e2c697853107360c5c0be867b04a21b0c35d86570c92194c7de89bb02020f544e484bf013a175416080530b5a3b9c17880bb026d04360148d2f005614c4011839b004234d4080c31704a2195c32489bb097e11f42fb8eea80570084365806d0192008c3e88c230bee13dc01080291a6a1a246f08dcb06f23144329802a8193012c036c6c90041008e01086cb0d922e2c0258023158a1b4c0278d631a69008e697825100421b24365804b062e26ec04e817d0cf631146448b8b02022d3c0118bd917aa15d414c87cd0e2a22dc62b8bfb100a017c2fc89c90e820324507824905fa0bc40c040239a623c0c6978fd5066e008401186c90d96012c0ce8eed0ea63f0406b8b43138a002c1a7881904a20c5c014806d0a62459c88b918521de04045a7810d21b214ac0be867b188a32248ab874d1c4a17dc77e88bf20020b0446a8f891ad6427c09c404f99122d3c571804e835715d43a6418182aa0a4a09cc7f507a208fa086c9bb02fa322433d8471090e12045fd88bd053215d46ad89bf0c8a0b82080cd631a6901b66448b8b1ea20cfc3e687c9009f15d477e404b914e3102011c04f0042392445a88bd00461b2c74240238042013c0118d3517a634bc6988e0d056e2f4c7128e49117a22fc45a88a7062e34c4128817d0cf61fac32b86490ca61db42fb804b09e20b0404d8eb70b15013e3648020809734741d2824715d5008e0118e49114e0c5c0be88bf19122f4c3448d31111a33c460e8eef04a20b040d940238d12008401486cd1b262e2c2ed85d1145632242eb85cb171205f46f08317005607bc5628a9f0da63794011896f0b4500ae18b817d0d1216141bf8a0f05e6025c58382ed04fa01b429a40278b063ae432d8c7b188a0b6409c40218052008408686890356152c0278101004e012c2f281af03ae076436b81810bca0e041dc86090d120ae42278acf123e137c01584311c063002130c2511b9d040608681ab0ac200a4010810d035628ac080404f8052008408681ab1a5e012c0eb81d9081d009e1c0804f004e093627f81c88203152c30486890202378431688f1049a1d520d5c0211fce098451581aa84c30b9401041ab8042154c69883d313f61f0c2af810d00420d542f2838100520ee44468cf10d122c2c4538c89177a05fc6cf818305761ba42d183a519ea091c51d82610f1a0f2c5a884451bba1fe40d5440f8d7e2b3a1e9cd2f1a62043401083551a1a00a41dc888d19e2155429886bf15862f4c6448499056e0f4c2ab874f197e00dc01184eb068e10fc55785cf08390f4e4468ac3191230742f283810d122c2c4538bbd1e3a05d465f824509d60f4c1a3824904c21ee21e5c24b0c7209841b0840e835718e412581ab10090e863c784e2804f0f2c591804b0bca009a086c021021a3f9a179c17d05e50c363e786d885cb154c6bf8e130192179c0be867b04a2071418b82f2821b0084014810d04a219ec02581d703b2077215ccb8715ca1b4a0eac5ab156627a4486410d9a6233c469a8021021a07544538bd319123c7c2918a151a5d07564518d3119e222344a489ef034e32245e987b8821b00842f3817d038a0c5c33d8e130aa635fc1288c451c79009649087ba80430b947838021061a0b94698802503aa04340ea830d05ca0ae2086cd2f158a27ec6448f5104a2043465987c517162e7c7648a2d15e60e8414c8ce08573094433d8cb31bc20c5c0738d230822116462841d59a62009467d888d1a6a0ae469789fb0f321f0c7da8f7d03aa3ef44d0879a8573009418682e51a623ef412883171a46070c6cd8cfb111a32246908d4b17b22a5c72b8347166e3b74670402185ca3c1c0128d310ae634bc4fd82e504a232244468cfb0042358c45383730f862e7c5168cf517b23482010d16700521cfc77687531f82035c5a1830d2002202c4e28ef92112251c0128d310ae63cf484f8d731f5e) (ReplayFast.packedGroup 6 0x34d41c087cf000a00646978341114a273402889731a4a027428886b3071904f6009813d02de1b245a7850482df006469783411d3104f60158d3500260e046438fe71d8235ba015c013027a3754015816f0026006469a83810d12402400e81d50e0d00ae0b7802b17b505be0b7813d1baa004a0d9ccbf144106be785863882df05bc5ec813d0f86004c00c8d350d1206bc8048df92056392c64b85f9037a34f400e817d10b21b720d7c55302df04f40098dd5203234d209ec16f17b204f4009855311d505be697813d203234d47eb84db003104f600c8d2f062e17dc0be83411d32173432986f906ca34d202bc8ab0dd100ae00c80130056375464083171a6a1a2429f8705145609c2026cd3507020932015c0130032013402b813d1a5e00ac5c780a30bee268c6fe8c8114fa2a7412e84b31d060fcc6a3402b8bee05f469a868909fe1bf45ec885d1bfa320442c8a9d05762b24111809d00560faa09ec553003206ec09e80571a5e028c2fb817d0cf60a8c12c837d062e0bca09ec0131672013202bc013009a3f5c69a8c2317161f3c2ce8d2f0032015c53e404d803234bc009813d15ca0944026413d836e0c5c2fb817d1a6a0e0402b900904820fd413888b11ffe267c02640578d1240646f0862d0aae1d3c65f8056806700cc483410d907e3c32081cfd5036501361c7819c80270064009804d021a040a09ac8ed02fa153433d8fa90cd2396432a81b91edd04366998251102a19ec30b839b1cb23ea402d85f108a1040e00980191b2e34ba026c04d1b7a004a026c04d0032004c5728b871b2e34bc36940c386260e7a02ac25504910136009804d14fe34d2026c013003234cc30b80c300aa10c40868d350702040c27f81c9159620543ef804c8207004c00c88151a66185c0618055086234d41c081350f860e6c75585f1083e0fa45b98bb1020504d600980191b2e34ba086cd3307260ed417341038a22137a061cd3507021a2413e80131a6a1a242a681af1a6616c400d8248802704d416385f702fa19ec0868d330032094418b81b71f7a3bec00e86370e7a26ec62280e9049208a404e806900ce01941be80df1d7e160c08180c3027a0ca400981fd0a3a0b2209ec86b009206dc18b82511bbe1f0c5c38e9d17220a9467f86450c96224415c4135858e34cc00c802104a20c5c4dd809d026a273462388e3207d04d600c8d3305c234c40be85f7062e06dc297867b04a231140109089027a43641638b930e7e04348b3909f05da1b2c1db8525088205bc09a42ed84a20c5c4dd809d05da1f0c5c38a85107e328a176c67b04a205f418b8c451ad6455c88b8ddf21de3bb43a98fc10272400424f881d0a5620944178835170e26ec04e87c3194620fc8c280d70c3a0bb43e18bee85db214c19287f30d5245f47158d09130a3d746b98ef913f23f520b7c16f0fbd0b861638d33021a2e3c00c8c710e3a008412883171376027421d88c51f8504f600c813d02190b1e00c810d1a6a04f62fb8381168219ec0be8583172634cc1288317036e04f46f08c450e8214bc1dd803f1a160d8409a8bcb01e2125a027c7c3179a2b1402742bb9a6a112434483970e06092215cc9b312450a96622809b006a2d9c58742a1973e2a7a13ecd35089a025c264848c83670a941ab90d90a760d42086cd33003234bc298810d036508fe01f8d4683ab011418b8874836734bc699801900460c5c2e680e701d306dc18b817d0bee14bc05040e381c603a475e8b46833b0c5c6524157889a247a086c1b7021900863648020826b09245848d3306c209240618d5e81ab035469a410d8cf617dc0be8d2f000a0c5c12889891bea14bc13f80650141035606f837f092502c632d8c7b0269028618b817d0cf609446628ec7188a01b6267802782f61d042c340239a5e0d0407082c68043154c671401980da00640108251004619ec36587c31f5231f2011c01900da00a41288d2f0bee19ec2a6817d0b162e4c18b8df51376079c2ca8ad50f4a01a41224019804201b433d80291b461b2c3648019021a358c69a8b87088634bc2988023111a34c2011cb4f062e05f462285f71912008c5c38443169e05f464488bf116a22f414c82c1052a2fac2ba87b30a161f741c18026804710cc3388bfb0aea162c1be87390e8209242d389028033008c8448eed0ea63f0409c80d71686271440b80290e7e427c40e806d00421aec3618fbd0586028486c852b0d9634d45c380191bbe368c18b867b02fa09fc04e8c450bee1f0c3648c89230a445c7e48f871a623f544fd888d1fbe02c47ba86df0d36035408c9001060222e430c8b0f0eb22412086cc890cf6229c282893110c22a9c388825d0f922d3c6378d35089a0e042568e1d168234c467f83e9111a294c2888b73155a075461b8aa881ab42248ab810c816322344fd8b870f86322421f8ca310220452050c5f707023c8409e4019803243bc01190891dda1d4c7e0813901ae2d0c4e2881700521cfc84f881d00da34bc6fa813d21b214ac01086cb1a6a2e1c6d183170cf605f413f809d1e061b248c2911722ae34c47ea83371ae63d74415882f0162067424a90010f9e27bc3598af5122100666988023005234bc6fa813d21b234d4781909f00421b2c39f90891faa0cdc6b98f5d0032438c6e98495061a400200cd15700da008436591170046422477687531f82))) (q (q (ReplayFast.packedGroup 6 0x11468c28852889f461437144499f5e20aa222c823105510f6295882a88773ebc41244299046209220ec823104d106e2db8c1087a73b948724359918e0d62152c3d3054910463398d2e881f327c42240c981922f1a088c6c302210b3e36482ce880327bc6b843eb8d9615021ebc8b91b35003e4cb8d2e801b003c00643d598de27621e9c27718990a3e1478d34879723242f98f0487871b2c130439f9df2202c36743978d96045211acdf50bee266c1224111868a04420b5cdf518a23e2a0a8cd331bea286452e87c7176e14c41cd8c51048a132426184c702d60d84124823500a6011403c841f02a2180a127c317049e3a1c6224395862e394458a809118a10026646800887272e34633875e871f0e0433c85f7133637d41b1431590de2e7c4fd87c30f320cfc63687350fda1efa187c315061d0e361c085f71daa39a21bfc67f070237842fb8e6918a20b021b2cb8b067d0d5e161828102ee0a121aac6c90d963fec73f89c714d907ae69a8cdf03d50d4669a8ad9170e332c68e8e71129630f4547824716362e9a0fecd3515b21a64355836903fa1e945a28c60869722b469a42cf8aba0b3a1a1cd3519be2b8c73d433795ca2f246658bae86531f1c6fa86aa8647177c11f8b70861b071467540d5979a0354597430186fa39a2179c767123d032e065884885db24d44c989e085d73c5417042e7878621f2170c713126d0b5616a861884ef09dc5a142d5845e329a167c3b914dd028e69a8317036e0d040518ac709fe22c44cf42c987020c5c1388d2480db33ec03642c787f6106a156c88519f630a46438bc114450a266998c8f173625742ec87c91f1a0ab477f8a43051234ea162c91d0f51088e3c68222841b08343c0429d889a34647dc80a905390af622682670dda33141c8887a853b12f415b8e388073149422f896d04a63224698888d10f22b142ba89fb1f4233fc46d8e8d04ce368c3c18b8f1bda1e9466281c301e200e473a829d1a6222344fd8fa119fe21e423c84bf056e356c627429d858a1ae45908d5b183e0a7421440619a62223467b89fd1f4100ce0308032853b0a642ba829d048d0aee3e287cf0b990ae64378fd2856743bc29d898484fb27ec13e428d868e0cd41468c7e85532f2459742a79a6227bc5e088b9042d0a964ef8ec4854743bc70c42978232278a144ca95094509f66778935111a1e646da8f1f13261c02137c7831d3909663be884b100509362db8fde847f1f0c5088dc2821b043469742238efa20f44b840e99a6a1bec074421799123e9210aca151a5d07f634c80af204907ce3be82ce839340dc79b41bd86861bd20dccde9180d06d64109036835f34c449a8cf1052e282a0b7c7c50b69059e3348b2d164a31820aac2990f7104f665f834112b504d6877853b054d0486159852081ff07142f385910a4103a6757876e81c706fc23440df9afa22f47e940d58f9a1f2432040b197822fd2050cbc1190e059a036cc29127901a669889ef111a32547d04067992a2ada032ca2d180d015e7ba85b71f8232f2026cd2f173e2502015ccff15a1009e16a8a90803321b402b401384a2009c00c8013016201a401580650aca1b040ea806d190e1b1c033804c80db0c5c036402b8032004c015802701620194643856500d219ec3ba86691e6e1a5402680678bfa31da026c329172617dc02680ff09ba019a034c0650f822e4c2fb817d0cf6401c7258ba31a6a144422883810cb2224c06a88691a8e019e0da87b680cb2e4c2fb817d0cf60944120801d062e06dc31b80a1188a26ec29b806d00ce0194124806917b2192c1be80df190e3bc425c8d310b86307a058c2511a5e009c5c98019002603a409081350652028c22f852901fe02c436386c1027a2f642ad8645198a0af423080af013a12ec06084cd01c606f4219413d804e00640ea831700d9038e2fb867b0f52316478840b18056006409a80131a5e009c0518c8708be34c407f852901d22e4c2fb817d0cf602c43e78f3701c634146a5813d019a097423080af118206f45c382950552027465c8155148a2c3c42588511b16358209ac121003200ac0138d2f002604d40b78d3101d21f3c6b48c8703aa06bc3ab8b4f15c60aa418b806d0aa619c20d7cc8701d217dc0be867b1a6a19641c090191c423bc47608bfb0c8a10f475c8c1f148a2eac15481f304ba08fa0b7c0190056009c69780e90696004a036c17d0cf631140368ebe824300640138d2f002603a426d812081ff17dc69a804d0702351a058cd2f01460ca45c985f702fa19ec76b8553054606ec7b187a70cc60df419186010c1e03fc23583951a7e37340b6851f042a085c0588248824305f433d8e011cfe2e6c3e78a7515de2bcc69a812105520e046438bfa81d317dc0ce824101c203a2013c251004d055612389fe827b321c33d86631a0a154c6294027802600ac0138c870cf61b2c7f3845f1a0a35ba013cd31004e1f0c009813d170e392a09ecd350702004c0158c871fce3b046b740518c7230d40d74027805619ec00980191a5e321c09e87cf139a22bc4528bf30682001436482eb18f23da46b788610a3233fc0138b871cbe04545a78e5d09e22e84144871308a61acc400805f013a2c045818293026618540aa85a9016a0b2c1378c050f3d009e009802b027a2294643867b115e2fcc3648d6f0a322f5433882eb004e) (ReplayFast.packedGroup 6 0x76c0aa40f5801a00e400880891a62059469a8d2f170e28e407a878304121dbc11d81b116e10b5614c8ea9042d074e5228aaf0761061e4468c89183a3c7c1a38d2f030e3e844ab8803034a1ee43b8824b117a0a643d181d3148a0d4c16f8c08836322342988c89076e03ac22f8f371e721004296895b0d2a1a340d48503066a0d040c38a8d0496109c60082b700be06c447f41659a6a00346978b871472059211dc5f71a6a2e1c34c836b0652153451c8ad502e616642c44089868634d45e080890d960142044cc89068634d40448ae705323bca0fdd0f7102634242fb82d5091902b668a8bed1371022669a800d1a5e1e0c1288d35170e0f5c0c54051969e313a008c00d1a5e322469a8d33002234c444681fb169e01441708ae915c60a646aa8c4f0ce215d43e585f71b462e4c18b817d0cf63afc43a81ef03da161c1be890305fa314411d80ad01120922170cd33002207ec69a8b4f00a2368c698888d170e00346978c8916e22a3c3e28575189610cc3d988bf070617dc774817d04820b045a0850b1de23b1c1b480891d7108ae87b8d090427329c106cadf15da114423c832483f709442fb8d31111a34cc01c800d1a5e322469a81fb15d22b9c5718d15053233fc34c8e3704822d1c5ec8a97068e410481481eb1f4107ee6998039001a34bc0fd868b0cd22f641eb843283f734d45c38d33001a34bc51c816483d71ce4754416587ae3b04219405197820d0c6254011801a34bc69a805115d234c407586cb1a662b9c5718b65097a0a646aa85752052059412d895b056e004437640519a6a2e1c02841b5a2ae1292028c0390d9601445ec8e3680a300e4365845f00a21a2c3358d3304a234c4446800d1a5e322469a87831e72079460a8a45036a1f2462541c9974225ea028ca391d8234cc1288050836b34c444680eb191210044ad8f390682061c4bb87a112663a4c7544187a08212b40c340519a6a1e0c3058039001a34bc698888d01d61b2c644840112b60d040da893300a23a4c2bb41b59a6a1e0c1048d31111a26ac1eb8d312082092c79c898c80a3076c71c8f36807334d47468d30801b322469a8d31111a003445389d7075e1f0c5c3877b14020f547db826f05c215d414a824718b627fc467863900a221c2006cd31191234d4006877b15c60a6401c87350aea314a01cc5f70ef60a644fd888d191223f4484822b036e1862006cd35001a1b2c3e18b8716e100366988039191234d43e18b87140207ac69889f3007217dc69a8b870f8606bc4fd8783036a072445f8299000207ec02f880d1f6e2c3c0b987df001a1bb471341fb9a6200e40d789f303920a6400088bf13f606d469a8b870f8632245bd85f7170e1f0c3c1880f0ade3edc5878049065605cc48387df08ae080c4ee41eb96ea07ec0f588bd116a206a102cb871f6e29441958e6283f72e5c3e18d31132627ec446881f102220a45408fb712aa33a44ed89d3122a3504617876483d717dc69889fb111a23f4484822b036e18620e4cd3113e632240e487350aea314a0e4c5f713f6223464488fd121208ac0db8618836b09440e4418b97ee3eea0c4c8670ec100e669a80390d961f0c5c38b70807334c44f990011dda3dd410587530e46371477c89511e9643bc4fd888d1faa322486c8d350f862e1c7468a01031634cc84f86970e7e07ac8ab80390bee1cfc69a8b870f8632243c1815b107e1cbc0c384c714a20cac45f8299009206240f88e43000223fc1028207040607fc4ee8f290fbe18fc88b8b970be23e6423e40398c0a18a40da83d1130a0d241068d350c0a34c40f59157031634cc39f909f1d1a2e1c4f98f4b21de2234644878321b2117c0fd824b0a720824345866b22ce20d4228833b0fe611c4715835b21ee20b44f19089158a28a401c85751e75083688b8b751a122e5c2528ca721ee20b44f19089158a15d410687c31a6a1e0c54e8a9918c6287c7578c32841b316c45a82990426289431c824b18663edc4ab88da836b3bb47ba89fb0e562a4c644900104a20d7c1268f0107ae38dc5c9816b0cf6156c09e84650cce06d469b41fb9a6227ec46d8de904a63ce20f5cd35170e07aa0c5cd35170e27cc64487830e7614040c5824b147e36b40fd820c83171cec3e189fb111a32240c584c71d0236b2252cadf15da114419d84798fe611c423c84a522ce273a1b3cbc10dfe0d9c14c41eb93e634d43c18bc103d6313a263c83f0e5e29440c48908898732245e08fbb17da306a23ec5f71a6a2e1c877878321b2054c41f871b030e2c3c84489db13a605e46b98b6d16be11f225ecae7189d0dae2a6836a897321bc40d44b3876e2fba256c8bf1c4d128e36584f301e203bc43b8660893314ec65389cf21de436c15183d10f7a1fa41598f5b1c56113e41c8479089d0e4e66d839288a709dc621444f88a6113c19244978f862fba180c977049622044c740838f862e1c041409b8bee19ec0be809b006a31141808248892b34d40ae815f170e0d2a23ec629105e3d7423e44938f862514632889721b6278c5c38e4b213d123667e883908a20c943f9860708e1035606a8ac518d22b9c658436d88c60db2241c6cb036e094418b85631ead11f641a898508a2342419d8e2b08e21fca008c011002a1a9a00bc017037e1fea23cd17f163111c68be8b1888d745748b54461a126262a229d1850e95)) (q (ReplayFast.packedGroup 6 0x220b3cd33190e34bc0cc87c31746043444685010e7627ec0b3824b157224220bccd33001211346988e8d201240ac70188bf059103d60048d3109ae11340db80f50019059e6978d3317461d243c98eca81eb002427f8d331a623a3480480f482cb2f4c6978c8913f63df413e41639f2a30320a7c53908e10536365845d093504ce684813282772f4c6448d6e826b20dc099ce2b08a211c43f9832481f714ec65382a3093211ac8ab875b089d03d622681b7059102fe27f80be81d3455c29d90ef026a06c2072cc89178213a2060c3650f921f340d58575116a193c54c8330817f1fe419f40a99a6608f403f8ffb1e5902263fc86d11e1101fe5ff8433116a0bfa03ecbd315f62bf46274075978222740284049891a0122038d117091a329c87b882d07a6436c789889d00a101ae5c5859d18463bf2030cbd304590156697883d074101268ab820c807315642318bbe806717dc0db8e99062e05f41a38abd161e25644af8f90802310746eb8444801b1b2c12885bf1c5e1102004c0091a6a2e1c4538c89002200343658d35170e1f245738b708023314c5eb8bd505d615d2006c251001a34bc0048d31002222344538c891c6e2f642ad855918b632fc0ac83588023229c6448bd318a500262fb8d35001a34bc01c8011170e37d464487830a6205540198ad900921b2c0048d3515b234c44468cfb1a2e2cd46684009801234d456c87830ab605cc6688b1f170238d2004c6ab0152097401180e1015e04cc02f800915b22c7c66840099c6a3374698888d00123d4414c8d4f00fa315c48189e911f6087407440499a6a2b643c1807f12b62a5c3e280eb198a2dd43348b1f184100ce0198c891a6a01545738011001a34bc6fa808902aa03d4571829918ae058c5748d31111a14c42fb8b870f0601240198c8900aa34d45738ae30532058c008800d1a5e022429885f7170e1e0c12f81bf15aa05cc14a8b0f062e0182024c6ab002a008c07080af0ec62ad409982b100e2017c481804905c601ac03a85750f9607b4119824907160df43868be480930eb419587ff04b2012433e87a8815315340fe407f9a62223467d8d1702ce2cdc5ec854d1cad01d66448efc80d717dc0bc8c5304922f641c5837d0e1a2cfc25b406182e6156c2fb8e430f9639b402f814f0b4a3c6c05f40339a6a01545738ae3053200e4008800d1a5e37d4044815501ea1b2c88b86bb0d8634c4395888d21de14c42fb91571dda1d4c7ba820b0e463c0c64490d920020d1c19a82f505e20b641a090411b1e353c4828fd512a237146aa8ef9213e1a5c01990ef0bee455c39f8f7520023bb456a81731c8601fc01a819f0e423a44357824d0c520d7c41783d1130a34241068837194e114487b8325105a1fcc4f18471211238ac1f981a522cd00ce3558329015e459c09d8033029a2a14314882f106a114419287f308e238ac684898507a20d7c0be8d53049a067c39040559912061c3e287c90f9a15d4054800d1a5e00e4008808900aa1a2c0b28d3519ae33740c387cd0f9215d43e28df502aa03d436591170d761b0c69885310bee455c5c3873f1dda1d4c7ba820b0e463c0c3c19001066a0bc416c83411faa25446e28f871df201843e687c90aea17dc12f855b15aa05cc4cd8f150b0e01fc01a81f707060df407d879504922a9415b8fb280c30da435580af0ec6018403582b716fa076c25b86450d1a1e0403a84d5151a283c0bc824909a20114029803300f101866978341068e1f343e485750f8a22346448f1505323aa43b08c732082363c48289650b1e018409d821d0ff902a662988bf062e0eb203ec7cd0f9215d46448efc80d734d44ff90ef21b23bb471c87951ab612ec0608b05211208dc1319105128e371c223862918ca079a02ac1870f9a1f242ba87c5002200346978df50112055407a86bb0d8634c42988d35170e32243c1876f186628e47aa80551a6a2e1c51c81a51eaa30cc3c1876f0f9a1f242ba87c50d761b0c4468df502aa14c42fb8c89066a01ac16c82f10d761b0c2fb825f15aa05cc4cd8f1500fa3bc401a81f70c6a18ec0ed84d1183612ec0548eb880d70da435580af0ec606240ed8e39183612ec0358b5509b23b9c3568a8d04da0954268405580aa17dc5a0405586d21aac057876301ca04cc15880710426076c6298e39117e360425d80c1061e102c02a42138f9a1f242ba8c891df9015602a8ee683cf1b9c4c2882f105a08aa0d8d0f7042506261a38d350f0608243e687c90aea223478a82991d52062482089ab049506962fb83290aa2166456a4187802200346978df502aa03d43658d35170e2dc20b2c5f706522b540b981e682ab099413386aa81eb34d464480f515ce2b8c14c81630072003469780111bea059401c8d3501ea2ba468a869919fe2b9c57182991a6222340068d2f170e32243c183470682345c6a7815517b238da0b2ca971a95058e3e68e4482ab1ee47d281a51d52058c40240f59a6200440068d2f011234d401c8b871bea1e0c11d80f50d1619a45ec855b0ab2331409e8369197e097454b8d15068e33fc71c9037030e1f340aa866917b2322468a8cff111a34bc7b983d70f7105563c081db05a903d60068d2f00720044044823b191234c44468d35170e37d43c1876f186603d43e287c90f9a256c2ba8347068205542328d4a82ab345467f8e390352) (ReplayFast.packedGroup 6 0x223409941359e323c5c4258f71190e2f047cf894f1cb6098c15b8cff14b504ce53f85f70702113435f824102fa3b1c6628d1f197626e2088d09d1a6610a421d8fad13c503a6004831f089a001c6988bd3126a33c40748531070217dc01c86790222059c6984111846a0694644888d20a230746c0864d0c921a5470e8a970b760a32074cd3317a608b2035ca970469013e6998c87111a27ec45387e30a02326a005c699001500fe02e8df50a620d0418f844d0d32185c3e3811114322edc34784cd048a0634110400b9a660c7c2268ed102220542003c0070012002c698803f14fe34bc3cc8b9f134e33ec3e18c89022e27ec02a8a871ea215d47548f1f060100fe79e8d33089a34bc5cf87c31d1a165c5788b791e121b442a681648017001c698800b0011003e365819e801716e45e08d2f0f321f0c6448e531ab227ec81b8315122e128c7cd4007800e00241c08ec1191235ba003cd2f15263c04698872b20023bb47ba828b01d2001c1af84531fa9001e004803f01d21134003800f2111001e6978a931e023bb43a982770e463dd420d800b20023be41a78819001214ec877803f21b618a409d873f00d629fc8b380070d96445c3e18d3109260acc684835d0092329c87b882d13c6427c5d181870a0204348ab8539026900fe6978a931e023bb43a982770e463dd420d800b20023be41a7881901d206dc09d873f001201ac53f9167000e1b2c35d86c30a7643bc6988a010f862e1c725909f1eee10ec0a09117001200fc0279157211220bc2498835056604ca0a0c7c322ea45dc6188c39187630dc2e086391f6e081413585c681d33dd46978a931e0234c439590011dda03a41af824d1fa903a669880070d9600240358a7f01d234bc4fd888d191228043e189b1192e110c39d87d511be0a645c688ff03c640ec10e8f0e81d3427c644813b0e7e459c6978a931e023bb43a982770e463dd420d800b20023be41a791170a7643bc50087c3103205046978a931e023bb43a982770e463dd420d800b20023be41a788191a623e1c09d873f001201ac53f9167000e1b2c88b853b21de1f0c5c3803f009e392c8ab9089213e35cc24989e308760acc4178d0901d238ac1e98aed1e26114419287f308e245d48bb8c390b860a6c7698fd48283436c31483d1056634241ae8049194e43dc41689e321121c6c7678b7f22ae38ac5768451064a1fcc238917522ee30c429c8c370b8e07ca09dc0091a5e001c22687c31a6234cc26b8ba3196e06dc1cb82c880d7001c3658d2f0f86194c035813a801f06dc007406b9a623a345e985f7001219e41c0844d191239040b3806b177a3b7c62987f9116a3cba09dcd2f1a6205e426b40f58036092201fcbc11a622ffc25c403399fe34bc4fd8e390faa06c2003cd2f01ea06648b385f7000e275c01c80090cf20e0439f853b21de3bb43a98f01152609dc391800b1a6228043e190011912186c44689fb114e06248ab899b18b631246388c6f11c6234c88b908904de242424f90db0e5e1cec84f881d0c5220bc09d81411df235cc7ae82b31a1238ac41c8451064a1fcc2388847202214e2007c31702fa0fd416440079a5e03d40cc85f7001219e41c087c31a62322444689fb000e00cc4cd8189029e003c67f8e391bd23c7c60e82b70372092c61d817d1de1003e0db8d2f13f617dc18f8039089a1f0c34e8d15030a094c133815507d2342c01f805b05ba09c40f88efb17220894103856d016a003c1008c0113321014546414f9f0e00cc8ab800901ea34bc0cc8007033e445c5498f011dda1d4c13b87231eea106c00590011df20d3c698872b1faa09341af881913f6223464491670e7e14ec87787c303b633fc81b8e391bd23c7c3dc87931cde22f476981d308c2427c21d8a09105e225c1598d09036a38ac653883921ee11441e983251e261fcc38d814e83b7002407a8199000e3daa0dcc5f7070211346978003107e1cbc54384f105f613241d586ad1b4106c66448f1f1a5e27ec2088a4515721af20c4c9fb0cf2113468284ef02aa40dc12d8be08067002407a8d2f0332001c0cf911715263c04776875304ee1c8c7ba841b0016400477c834f1a621cac7ea824d06be20644fd91670e7e14ec87787c30c0e061c84f8f77087606c438d8189150e42244f18897056634241ae883508a20c943f9847119fa329c87b882d21b61e0c5c3803283632f0469781991a62223464481b119fe06e20d8c0f5001206640038f6a833f0edc6f380ef01e20af471840079a6234bc4468c890bee00e40048679070211345e98cf102ce30744cd8c4918a639046988777126a27ec64485f714021f0c45f88b50532103481d8b710432299410d8b8d0e12330c5268d41130e02742e38807058a001a0ccc00904a202020c4cd311a5e27ec4468c89178228043e1872f150e23fc5cb891b09ea31720c3cd31030e34bc3e18ba3021a321c5e08a01001222343a485010e761b6c4208843033223442268a0107361a6453384cb0311066655b84f510e623a462d4189978237e44938c6719aa2aea0c3cd2f0f862e8c0868c87178228045cc888d0e92140439d89fb117a1e4c46886db11fe074c421893b158233a410f85c7072629320b3ce41057103d6004844d1a5e34c426b80f502f2059c5ec893e82cf00246988d2f09ae03d40bc8a7f030e33fc0b341879ed6)))) (q (q (ReplayFast.packedGroup 6 0x414460e8a55097e01bc5b08b5308e902c600380091912004c5e0825107ae314a04dc007002601d469a40978012015675a88bf000e004c6448bc118a5013e0038029002634d4699889d1782136c028402f9b5e1fda004c09b012e013c017800922ce001c6978d35173e1f0c6988cfb00262f044fd86eb1efa0154468893b056e0c7c18b82510cfe1a6425589cb0d86166c1ab82f88137026c0178d2f173e2bc461e409b8012459c04b8d350786025c69a804f005e02c40b14097805e34bc041407d81c627b2027cd33030a00be00380130c36001c0049167005e013c032c31704a200e468d809b08ca3142027c0070052094418b81b7013501166998ba3000e00a43e1801317820e5c725828f1bf100be697802f008a00248b38007092e34d450c844d0cfe0c5c128807306fd01163e1800700262f0469980291baa392c6fc8c81051d00be0049167005e01141cd852508be00248b38699096a02d469887491b82166c36584ec808b001c0098bc11a6600a46438c5d1de622fc3098110805f117c00491670d3234bc02785251dc20194166800922ce117c34c8d2f009e3b841b08a590a4a0e6c698831700c227ec03e8dc1080e131402f824912fe011401788bf120d01966978dd502f234d2027c45f000e004c5e08d33005237e46ea8c811a6a184c33f84ff05e5002600480070c36004a004c0091a5e025c3e1804f000e19fc128831f00ca1b0c15081851a660a041c080bf07fd02c600380131a62359c69787c313e201344688799069a40e45008cfb178222e4058811715ea391c49d846f18ce15ec7a64187800e004c64388d6830b3cf469840659a5e00240278b9f0f8634c467d80650012013c04b8d2f1bbe36cc699859711b21fe42268ede80cb019479e8d3080cb34cc0328007062e094433f8a191ebe116c628809a812f025c004804f0d9609846978d310f3233ec0038013178234e417486391f69025e04b8d330012013c00680971a6600240278163800e19fc22a8251030a01ec1b086cb09fe34c467d8d2f00262f0417980450f862e7c2cb8bcb0bf23ccc0b18064830b34bc3e9409780123cf4698404f9a5e34d43e9400f99120c2a004c0070026186c004400d800a3e6a004c04f001a1134003867f04a2003c03d8097001a001c027800f0cfe0944226807b1a6233c40044097817a14cc67f8009800e19fc0098bc119122cbc05e8de10bee0e3412080090d5501966978d31000e004c5e08c89111a27ec5438064801f013c0068179000e34bc18b87c30cfe003c00387c30cfe34c40098ae5199610645328bef0d9613fc003831700262f04597864f189e17e40008e2d16263124124809704ad003e0078381017a378447c817d0bee0904355801718a202b40d085a506c210d408a41799a5e113433f80330f86001c0098bc1196e37e471485f9203a38b448f4033800e09446988d2f0f862e8c226867f00262f046ea83971ed63d7c019400d800e004c30d800d01ab001c0098bc1055502b61288d9c801b43bc7768753000e3f0406b8f011a5e2a4c13b89c520023be409c82b5009e34d486c8165019a1a5c84f8f750516015c1e8843d0e7e003436586bb0d86445c003831721de34c40098c8901aa22344fd908913c620b487b89e51a120d7402481fb194e05f42fb81b7117e3b0c748400da1de3bb43a980071f82035c7808d2f152609dc4e290011df204e415a804f1a6a43640b280cd0d2e427c7ba828b00ae0f4421e873f00262f04056816504a2117c698800700262f04446800c815b445c59780072002427c877908913c620b487b89e51a120d7402480891fa900360068f07015a3cca066cd2f000e004c5e08c8702f2033463c8f4282f3001c69882511a5e1f0c5d18397002622745e08179190e34bc3e18d311402001c009888d13f6237c3ea873b1082210c14c8d4f1d16120c27a41799f06322c78380331a2905960038d2f1a6234d4572801319960c5c5c3825108322f046278a270c1602744dd414f83aa1aac5e28248809f34bc698804f029d0556003801318d62f046fc415199fe33c4255414f800e00a46998013178237e421985f9117e2334088414d8cfe32dc09ed01d123d04460038013178234cc21988bf1a5e044463b889d15ce0a62088c7c31a6635a40038013178237e40148d35051e19fc65b82f3088503a65e08ff481cb43bc29d81110e7e10ea060c979009102be00380131dda0a2c0728f748153001c0098bc1055502268778ca71b4a064c7044007800e24bc698406b84ce038418240098bee05cc56a8cbb1e4d001e003806b01d234c44d3886f0281001e69880e9134e15d45ea8bd71e2a002400380a907d62f045ec838f01820cfc5c38088815334cc5cd85fa80d700241c080e90cf234c44468cfb000e053c004838101d219e42fb899b089a001c6988e8d015214c41f580391bea08d482880c10dda02bc5e8806b0cf211343298649177a130423b8ede80d704f46fa80390dda24d42fb899b111a322467d806b03ba0d1c7a88a13130102a6699828901523a6c173814c829f29fc72b8e9b16622ca459b8d331a2e00e411a8a9719a105065e08cfb17fe313c327833114922fa449d40e9801203a41c08007028219fc35f8039046903a630d80e8828300241c08ec101d23fd4699413b932a25dc51f8d8c81d3001c698800901d2) (q (ReplayFast.packedGroup 6 0x3bb43a980071f82035c7ba820b138a04e4008802f0d7e002402a83e902e20ed4628831713ce422440b844d0a6219fc128827f09023f544b38e510776093c1f5873f063e2e1c698801317823e1c64482ab0dbe40040b5866502321b0c03a8c5d115201444a289470016007c5718a0501ca459c4df864900e1015600880971a65013e0038013178232246b7402f800e00440178d3509b60c5c15d8b8700262f045b88ae300a101267c58005106500ce0278010805f001c1288317006600a439f80130c3600245e082ab00220edc04d909f1dda2d0c3a98fc101ae4004405881d138a3be488b8c891a6a2e1c86c90ef005e3b3c028864f1152422457183d71ae61aec3618f5d089201c40329166806700240038029076e322469a8b87002234c40098bc119e22b946298ccb20a2014452a83d7144e192431e860b1b02027412b83e8802300240198d33076e34bc0088b9f000e004c5e08c3d15e62bbc627403380223cf46984011800e004c5e082ab21de01bc29d806121b600cc699873f213e3bb46978a931e0209dc3a980071f82035c800880b103a18a44e28ef900ae06dc18b831f0092113400483bb076a3af433f807b076e445c00887c3015e015415283d1056634241ae80c1194e43dc41689e321120f741f383e507c6224c5ee83e880c300cc6998d2f00120edc03f403380de00cc6978057089a19fc02481b70f86001c0098bc11bf232dc309813c80af01bc29d801121de3bb43a980071f82035c6978a931e0209dc4e2800900262f047c380290c360aac14f873f076e400402b911710163be440c8061213e3ddc072807f165e436c84483d113c60acc4168d0921ee0d7465380c080c3001c01480091a62004c5e080610e92104c20a8a45016a38e4523406f80de34cc6978009076e34d403fcb87000e004c5e08b8500a101be69a8011019901866978d31173227dc3a44011801234bc3e180111a6612cc69a80070cfe35a41dd83b51d7a004c5e08c890c360aa45ff8c53072a22d420684e51dbd015669a867f0452089c11288690dba40745b985070b662982008c0071dee004a004c0070012004c008861b0039012600380130c360072008c00704a2004433f8009002600a430d839508b20dd405e877280230044003801317820aaa008c00700260024008861b0039004600382511a6a2e1c00480130c360c5c0088ad90cf601bc45f8e508023002469a801104a20c5c02490d900c2004402a4061a22e026c0174049800e004c30d8c891782314c45f862707ad00be87790011dda1d4c0038fc101ae2d0c40589c51df2407c7c380130c363dd436f802f1032427c1e8843d00521cfc5e08b2f2112278c41690f713ca34241ae806522ce01247ea80888023001c00980110012186c00e401181aa00246978d350106436469a807f0e7e34bc030909f000e3e1c7768f01203e2a4c009861b1eea0bbc800856b141220b47e0829f0ea6035c13b89c50e3e20c41e88c891d9e3c4c3f289e5211204e41a7881908c2004469390ef0f7a3d6c1ae81650152459c02481028153001c009861b00c901fe0038d330052055400e4061990e34c46ec8b99111a27ec39d88bf11fe0c5c76c4009800e004c30d8008802f001c0098bc111d50026004800700262f04155400980c2094403f80a9002e001c33f8d3119f634cc0098bc1089a01ec1b08009056e0e6c72b4009801234cc2988d31111a005c00380131aba101c029891f003630ac2c989b4815301846998009002e0fac03f809e814734c4446813280ff001c0308d31111a00246998531002e004c5e0829d00160d8403f8cf120a226d42038c2b00a603d203fcd31111a04ca030c00900fe005c0048d31111a0184099407f800e004c5e0843300fe22fc75a4045862e0aec0038013036e2f046fc8045051e3fca022c007002606dc5e08df90c260eac05191171dda1d4c7e080d71eea082c4e290011df2427471490891ae6319c493853b21b643bc1cf862906820c5c698867f04a2113474c8045051e2f8c0398f0316e6459c09a8fd509ce0cf402b80ed17422e547ae89e30e4e0acc4168e1f1a1243dc756835d194e33f407d4097800e004c01484db00e9005e00380130c36005a017c71f005d005e05480970012001c18b801704a20674070804f00ba37d429880ad0c3e053a056c007002601d469a40179a6a025c00b809f800e004c5e08adb00a101be18b8251137602740c540179dda1d4c0038fc101ae3dd410589c520023be44058009009e025c04d8697213e14c48778c89062e37d40098d311a6a094439f8b8721b22f047678bff211235cc7ae843d01621aec36180170162001c004804f012e026c69a80650d3214c4572865717be2edc6e084c50c8d005e03780bf08ca0da4328863b02e2005c056827f013d02fe8b3804f0e7e43647768753000e3f0406b8f750416271477c8c8900263b3c8448d731eba43bc88b8df51a6202fc45f80e3130a2754748822f07960d847a740e3a1b23bb43a980071f82035c7ba820b138a3be464480131d9e42246b98f5d1a120d740fd882d052d01c645f8c89000e004c767908921de445c5e08eed0bf2232436989851e063424342835d02321b9c03840bf911a32245e08fbb017e2fb460e40bf911a33fc33d84c30f4a0adc7d5406f911a322469a8bc119e22b9466586570c92) (ReplayFast.packedGroup 6 0x26c3798083063a3f9c6448279117e015c629409f9a662e645d18eca8137020c6978097863a09e40678b9318a1020e37980831a6a34bc7f388a7012d01fe0a1807e812301fc1244083810600e406986f3114e322444680cf0121025e644805718a502467398c51068e01a44a1408981a637d437740839fce34cc1d78d351fea2f545fc8f1517d501fe02184311bd501ee2f283b30ba60efc6414075838a17b4023831d0a1e1b240698d23012a099413383870e8d01c61df836c808b34c436486f3063a07140228cd91e5501be56a8173111e07e4034c9131209016602c8d2e80cb179c0be8dc9135101865d1840d1aa229e4378405b9a6634c4697805b17322e8c4998eca80b734cc6478d311a5e27ec46d873b0f161f543ec405590de037a022cd31111a092c4bb80451b4e0154698403f9a6222044a9803f13f6369a02ccf85070a2caa02bc77b1b3e15d202ac9fb196901166988995111a071418e87b10612094c13382650a2a069c46d8755016a33fc69780d1177500fe4c98319166500de698888d1a66323c4fd8b9917461a84765879312661452019c0d30fba40146974031800e34c44978a15000634bc7a5402f862e071475286f6804f228435840219a66000c003813f07f60f24163401f868e245a00dc9db0725006618b81c51a45005e4fe83a88007001c3648251000e000c69a8d31111a1dd40408151000e17942a9817d1912406465d8bc31839000e12880070eea34c400d8007000634cc3ba80171912229c00c401b9d1a004a00ccbc318d6317a00bc0070eea34c40be80070772179433d81c501fe0c5c1608e8d06fa11ca001c02f002e09440018007002e1dd469880191cce00c200ccae5000e074401340038006399c44f80128007094469a844d000e154c42d86950cde02042f2867b03a2008402b8ea3003e177400d8d351a62113400180188037004c5858269003500c635b8012804f2e1c6ea83231a5d005e01780171a6237646978251000e154c69a8d31070211342f2877510b6343401b86bf00262c2c5a0826904f60e1c0ec849d12e5005e1288d310ef234c46ec8d2f000e1dd46788d0d17f232542f285530cf600c422683810102009c6c38585082e004c00b817f05ad00c65728b8708ce004c3c189d705da28d46678935041216140bf86a4805f094401780070aa61dd40188d352032113442d8d3119fe01540224031800e00bc0dd8553170e2b9402d88c31baa00c46978013142a134c698402f84a2001c2a9802f1a6a34c422690190cf61dd4040803f178600ca017c251170e001c2a9877500b600bc1c081c5118500be003877515ca05f42a9805900263db46988f53142a00ba02dcae5000e0f046128fd7042901665728b87000e17942a98783146a38cc0e281208007001c1e083c7077e34d433f8669077204fc44f800280af143418d8786800734d433f866911360544003898302da321c4468bc31a6a113433f8cad0a9215fc54880030db901560038a15111a1f3c2f68ed71a6a113433f8b5b062e18c436e8157075629747f482b7096e3fca028c9ef111a32547f48fa5148a10da01bc88d1a6a0544226867f000e331c35f804f004e34cc1dc853100a2159c2b485eb158632fc02c8d2309d602cc01b840906360d141f883ed085e405a028cd330a62001c1dc86bf198e113433f866d1c46112c34a8ac31a46322418d83130186305420482b700be01642ff843f048a04941a381230745009e02786bf000e12844468151192a2fe47f48a4500a222347f48a450a860ef401387c915fa1ccc3b489fd13d224a45b840519a220764073876b09d6396c1a381a70ed23aa45578028807f001c50a89ef111a054464a803f17b2157460a8a45086e01a40288fa4804f2fe44468cf1004d014645d80070bda27bc64a888d0306339445987a904ba3d82027cbd9178624fa024cd35089a19fc0038d33077218447558157033610ac1c5837b0122300402d8d0e803334bc3e18ba3021a1a0c6438a01178224fc6788019159a396c20689eb0a922dec6568fdb1252077a022c0070bd234cc69780070bda3b5c3e18dd51ad20c5c69a8631029900fe226867f1172198c44d8c8917860602019cd2f13f61f0c5d18c950a4e19d4566402f800e07142f68b871a5e27ec4468cf115ca309464485dd09ae06843048383005e1dfc0d48b16805f0c5c0e289fb181600940be81f4803f001c30084f92059006e6998d2f1746001c2a98d311d9a06bc519844d1a5e1f0c5d18cb7021a3c2412584cb0445005e446813a80231dec0078c928013001c1e085e10841001e00380130c36001c00d8009003e094433f80171a6232240088317002622a445a814104ba0fa40b8827f013a0e64051401f800e005c00880131a6600a41a084db030e0d5474c401b9a6a002400b8033076e027a00bc01b0022001c01786bf04a2113433f800900260c5c18f801707760ed41f48c5102e200fc30d801e802f001c18b801b04a200bc33f8011002634cc01481b701d2394400b8044803f0a1c72881f7003e02e41ec83df0be6405a01fc3450d86012200fc1ef006a0f6c1f08d2a8037013c017844d002201542988007062e19fc12886bf00120fa40b8827f090e0ed462883bb049e36e46988013178207dc0d0801f068200fc15d805d10d201241cb801b071630ac558841e803f))) (q (q (ReplayFast.packedGroup 6 0x15469780070006004c0048031005200340508c8904a21b2c01782cf068e00d44538091009a015469780070006004c00480310052003405086cb04a200bc1a38c89006a229c04882cf000a2e74485807d014d013651b804d00f6361402240358d96001c1288031001200a40178347059e015469780030026003405080af000a1f145ce8f7d12160c341c485910706029c3bf86810162015400186cb000e0944018802f068e1f147be8005062e17b40e2846d08d21d0c0b8868b006a0a141658d3081633d9434940af800e004c0018a3700b6013403d8d850089029e0098003008a340a050c2cf05d101ee56c8494801b2f04009400988be1b2c128807b0026000c5e48009001a2bdc56d8b4d1a6a0e0c27f8892801b34c400480ef04ba000c677800703a2094402a8d2f0d961e642da80a1001203bc365825100aa34bc00381d10b6a01b40068d32814311d4123888b0e1d01b60018d2f0e6e11ea006c00703a21b2c08e4009800e002469981d10d960472004c0091a6a2b9402a8d2f000634c43cc8cef000e074412886cb14962ea459d800d0712285c0b7810c801b000c15680128013015469780031a621e6467786cb000e07440098bc904a2115433f84ff015e01b402a80071a62000c0098bc90012331c16988f70141002636580070c2209d40e882510782000c7cd800d01e23a8c2f58c2d0012029a036cd33027e292c5d4810d07f62bc459d8cc7099601b41c4806f0d6a091c12f85450fbe16d442f40af800e0744128823e814f12c421685b280ab01540038a1509b602c402a8013000602bc56d8251000e03ac3658ddb014e3224698847f068e3dfa058c0550942001a057c055000e128469a40ad917e228c42a4055815a3d6405680c508be1b2c12885530b7e26dc34c8d31129203ac6ca867b11720152056c6cb04a2322433d845f1a0a03ac12886cb125a314a054c67b0d960944682892d0e990226044817b0b0d029e0098007006200a405388d100060b3c6988cfb111a26d2053c14b00f900ae0158cec814b2f0c644820e814700fc018401d9a1a007204fc99f16b2091204dc31918a209e204bc1470a12044a04ac5e714d1022e33d8dfa8113029c3ce4083998e34d2009c031002501f669a800315b22e1c018801302ba057c1a5404d8062004c5e0800305d234bc3e0805b073a0134022407b800e154c2df407580b60112037c00315e233bc69a83990f2e027459d84cb091d01360018d2f13ea013202dc0031a5e1f0418140459482000a01fc03f0d96011202acd311e72341410b4045807e3acc022892f1a61011601f8045117e2152022c03f08be09443798d311a6600fc02284011f262f646988c8f0a9a3cdc67f8e3912fe3e9452281ea808b00fc06e8055125a099418e805b04ce011429484fa80ab01548158d3280ab2854022cd331a621bcc02a8075117a0114037407580aa1bcc6998d2f0e7634c44fd8935191e270c4b18df280df34bc4fd87d51e81016e32f807c80ab3d6401f40459a66323c69788871a6634bc037873b087100fe005892f1a61002e005803f15ca2394698403f807e17dc023831d00162f4c69a850f0cf20e044cd804500aa002c01f8d350bee0e0433c899b008a020c6d98d3280ab025c2268d33091608b41c38553176a032c321404599122f4c5158d6f0a1e249403d403f801600fc0b38d30807f016c02a800b17a61b240e282cf0cba34c449a8d65154633c415c8d391a7a34d401f88bd0896011202dc00b199a2f4c5788bad1a610156379805b00162f4c6998089045a119c18e81c50116011c3218d311546015403a8d348113002c6668bd315e22eb46984083812e34d2037c9611a5d018e6998ba30e762dac5508a3f14ae34cc1d380a5067100de3648df1019e2b0a005cd31125e002a00dc5130bea1aec1904011837e01ba005cd310106002c18a80831fce1bcc644800b003600dc0088ecf1c7d00de3e189fb1a663d1c5d187d50a02237c51787f103c23a8200dc6f300220c74041801b0016034c01b80a300c6004418e800b01a6143c02383ad023e026408940639782143c62889751e6500de6998f47191e0adc0c888bf075a04b40988a4719fe153c01b400b81063f9c00589a710de0502005c0890d860044226850f1a5e034c04f8047063a025418f80831fce32245e08ecf0136002c52e869914da37e445f85f9163a3b8c317824900c62cf41fb87ab090a167c4e5409b9a5e02a47f38083013e34cc04d84888153027c6fa80110146297a044cd2f0022020c44680891a6602a469780d3117e1102054cfe714da020a044cbc101461134069831f008e0c74287853101120dd41c883b507f23ccc69183ad04a60d1414685f3085e100a051c2670fad023e04782af0236044a04fcfe70c36020a04bc5f7008e0c747a486790702143c22688f9091631441f48907163a032a048c90f1201020e244808300223f9c37980910ef6027c71f8b830da62b8c00781008123025c697408380223f9c4b58e3f1a66229c2198bf9169e15d2008c0111a61015e1b8809080231bcc02b8d3501060d0c008409b8de621bc5e08bff052a2234644889d039229b44938df906ce3cfc75488bf0bf2319c27a8ee3130e27a448e8ce5040221cc3c48ab6810734bc02b8083063a3f9c7a485f704f2090406788bf0d5629b469940579a6a) (ReplayFast.packedGroup 6 0x7e45c8d3113de25246bb40199a621b2412881c5062e006405280408033000c014802d17a60084167802f0032322400f406580260c9c032406d81f209fa035c3770e15018e00486c9002600a47eb800d03a201aa028c03f006100960128d2f00a201c401b807480a30144167802880a30094697800904a21b240e880c50682000c6e18b87067d0096128855d0d921a644db80630012014418c82510d92118c2328ac3004a0452031cba3059e34ca028ce170005005618c8251007e023458a80151a5e0d1c042866d195234c41b0888d095e12a4683879111f901366998d2f0ae2018a020c319038a09e2013c25105ee0b6c03a8d35004e0d040268029007e143c0208d0d1a6101061728041008e023a026c027068201d469a867f05b60bdc128802d007e143c037850f008e023c7f2402d9a6225246788013059e0a9a013c0091a5e01340138d33077201d469a867f05b60bdc128803f065a3fc42878099050602dc2268051033601cc2488431022600b4600810f1c3501360018c02804f0024697802700ee00fc03a8d350132143c16d8ff1001219fc128853f089a01cc24885e50c41009e6978075068e34c40138d2f17461f6c69a8da91405009e0018013009a01b409f825d004d01de6d9800280eb00247eb406f88c61832033c3190afa16041bb899f1bc60912030c08b1726026a02dcba314ae0452028cd350cfe1134247404f86320fba022c1c711460c1a012c7dd0fb60c1a010c7dd0f9e0c1a006c00d0d92009402280291a6200842b3856902b1008669986c900520744643800900061d74128823f14962e6c3198b771a6a1fe433f8f7b198e11340378020808b00347f38d3308ce010601f831904a20094069800d008a19fc04c8b4b00820034012803f142a01145a582510d9234cc027803b0bd6146c6bc404f807e285412883190506026436480d31bb60d140e28c27018a025c69889ef038a09443648cc7089a3254446804f02a201444de86d51f420b4467285e28083011c2f6850f070e1c946508040808b003401280c51a6228540e28d33001234d47d1817f113a325421b81cd1ba22b9c3ab4025808a34bc012825100b600343648061068e27d437b40619a6604ac0938d2f0e762e8c3118a2e808b0134699800d1a5e011403382510d9200240e2806080cf34bc69980250e760034026831904a21b240978149038a019c03b87d880b70134697800d04a21b243ee87db0f61009601280451a660024697800d00b604a40958cc71a6a2b9455f405b801a1b2469980091a5e2e8c02682511a620114012805b1292252c6a88a9a80b734c46788cc71a6a2b946658a54804b013418c8251008a34cc6978ba3001a1b2409f805b03a234c46788075004a01dc39b847500f500966998d31008a2f0c6788025190e396a03dc1ad034629ca03ac34713e2303a02dc045001a01341288d2f0d9234cc39d8c9500b6019c03a807b08ae326203dcd33001a1b240268251063234bc39d805b00ce01dc012824b008a34cc64a8bc31d1234c203bcd2f1746411431187dd060d01d62338d3280b70714006402580b601340068d331a5e00946984067868e27d46074025992a2e646ec888d13f622fc012900280b701341288d2f001a1b2469880551a6634bc3988ba30db6063c6998d2f17460e9a02ac7dd0fb62a6a026c0451a6600246d98002808b3f9c0064029806200a2006c00d008a34cc0048aa70c9e22f45a78640808b001c69985f918d6011c53488bf14d900360068007007e34d402285f918d6011c2878b4b009a036c31583630c19013669a831f0a1e00fc18c8ff101320944141867f022601dc05d844d1aae2ecc2a3872d18a2042407980c70d861ea469f8239049101165e0864e801b393c69940098012003422f80dd015100d60048eb3001201546978a7b1a66323c06e82510d9624b41e2834717461f0c212402b807e2d2462840279a6233ec1e48adc801b002406e80551a5e1b2c0158d331746009c00680551a5e00ac699873102b6054c004863f0f823d62015ceb3001100360068009007e00ac17280551a5e34c46ec8eb31a6500ae004803f0aa60b9402a8d2f0d9629ec698845f11ba3e4a006c00d001200fc1288319038a025408589ba801b1b2c02a8d2f001203740068027868e27d41e2400d801200fc1288319001a009c01a802b013a26ea01ac027001202b402a8d2f140e092c4418eb319123ec4699402b9a6a2e1c22f88d104a21b2c0b0802b0012094402a8d2f0d9600d2015c625041207a43458ccb00563db201ac51715ce2b8c5ab824711c23acc44480671a65009e01a80551a5e20f400480271d6634ca01ac0551a5e00d47598008806b2e8c69940279a5e1f0c588400d801200fc128831900aa34bc6a1828302fe0f3c6998ba30e76003400483cf1a6601546978ba3147e2a82006c00d0f86188a006c8d1140e092c4418e1080131b2c02a8007000600240068d35006200a4013801308aa013c128839d005e0b3c64483471cc2011402d8f7d0f8a28da013cd2f107a1e3c7da400d8062002401482510026000c00380550d96003401a8cef009a1f1403a802f059e0d1c050802680eb01546978003107a1e3c7da404d80060154697804d107a1e3c7da404d800600d4677800d0062002401480070026015436582cf191228dc7308074806b)) (q (ReplayFast.packedGroup 6 0x1600380131a66000c00281cb1f4d00160138007063200040058061002634cc001801d1912005c0b48005207a17e4004803d198a009c00a825106320d0418886c30036003c5e28b411d3e0df40ff8056801334bc0048007004e0004030801d002e27bc0098d33000600f4128888d0022007a00bc0131a66001c001803d0002009c18c800b00c2094400e888d1912013c69789fb0012007c008c0070632002c64486c3009640f400d85f9001a097c007c3e900d639e2006c247190a298a004cbd518a500060018009002634cc000800d029204ac0088022801b001c00080d90006186c0db80471782007464482990f0a2f3c19782030b922ffc2074001800600740098d33000e2f046448001000e0c640b88018800339e40008c4e8007004c6998003076a009c003800d000e0c640058009003a2234644861b002e0014069800f1a5d0036045809a8007009c12880070632004c699888d191219ec01c800b001a01840018c5718e217e444a80210086239c01581750c5600a401380071912004c69983190016003403080030086244c03f8d2f1a6e017c0838078805315e44d780288043001c18c800b001a004c699888d1912008406d80168057010c446827f009a0414014891300fe3b6c03c40298af2241448183471d61008618c8027002a09245e280868007001c18c800b111a322400680131a6600e400d86c30006156c3158016803b00245a7803e802700a400e8ff517aa002401f8bd700b634bc015834100a2229c020867b19120114128801318ae17e400380330d861aec18c888d005a34bc067834104a219ec0e78acb0422072c1b48377052600842c6814506e100b61d689ef0fc201242ba8d55174a3a52015c029007e001c01988a7008222346448016803b094401488a7008222346448007003a2f642ad855911d618ac54d8016805300fc0048029178222745a78c4a8053001c0288060802f009c33d825106322e4c030802b1286244c482834713de0eb2006c007001a001c30d8fbb0bf2215c028801701160fa200bc61b000e3eec2fc8857002e2e6469780cf14e21aaa00bcc891e62001c7dd80470bf2186c4468051005200e46448d3700be3eec003861b0bf2215c028808b002d0036699800d17323d9a014c85704a20c6469780cf0a62034c538824500b20e440148177006e07b44828903046202ac1a38d9500be17bc3618677026d00a61b0840707fa014c1b78248802300fc5c38e04801f003c44689fb004e001c0458251005a1b0c2fb80310022003430d8241005100461288007004e022c33d817d19120c642fb804700162e4c030802b005e00441224031807e06ac45a8e0e805f001c18c803b006207e44538068805b007400f855b0ab2070c6a4401b803619ec161802d0d0e00ba014cf490bee00d400d8f49011600a402383e905860ff2026c0fd00d9012609781271cb901162eb86708083321c34f403f80a2001c69a825110fd00de0bb85ae801f04ac093800e80230c5c0084017808e005a01ac02700cd004e0448012806703740194031863209ca001c0031c6d00be0138cd2805b009c54140299f7a009e01f8030804b000c7f34021800616f200fc0031a9500760018d208033001c62e8c53117e2d7200bc3e918a22ff200ac31904a219ec0448e771629000e00180070632002c5e982908017001c45f88a704f1000e364800b002e000c0e88005004e3402001c0031a6a005c69886b70025000e00a8d2f002e000c0518099063209444dd4003800600246944017802a34bc00580a30d92094400b800306322a6c06d80d9003a007c00c8ba301ee34ca00fc00b0146005c001801d089a094433f86c91536036c06c80990632027c1bc850f10c5007600a8d2f1a6a00645d18d330772002c00a8d2f1a6a00645d18d330c221b24128801700062a6c06d80d903a237da00ccae50d92002c128801700060054697803500aa2dba00bc0151a5e00d45cf8af104a21b2421187dd16dd005600580c5002a0ee400c85310016017469886c90006004c0048017003a34346984017836615a41a88db3089a005c27e401d802a002c69886c9142a00740518a150032005469880cf064e0ccc0108b4b0d6e34d200ec003002600242f483370ad236cc00e80488033005400586c90ace0f3449c40178c2209440e881bd1c46030c6914015801603141a0801300c6003435f8d34801734c467886c90032004c00f80350016094418c82e5004a22340148d95008a005401b802d15fa253438781a70f42065c0ca80170032004c00f8015007200da00bcd33141a339c64a8017057e36c47d08a3f09c232bc60b8b710a7a090c3fc8be70d26129c1bc8ae0805b007c00c8013002a00dc01a800b05ca09443648029063201146988d95004a00b401c8d32805b34c44468cf117f2339c64a84171a89005600f82510d920064009831900520c1c0ec81d7006a002c1728045078a34c46ca804d06d219ec2a986ab19120052014c0250032007c33d8013006a002c172831904a2154c69880d30fba036c06c8d2f13f6013407b8029013a024c07c802d01120322016cd3515ca157c6988cf10e2e2e0c1d281e50b3a157c1d28d3113f62234678896908ea091c1b981a710c900a633d8039013d009612886c9004a020469a40218cf6154c5e281c100c9007e00f80250105) (ReplayFast.packedGroup 1 0x251a62322400380270002018400e8319000a000c81e800b002634cc4468c5317ae2f5401189fb0019))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008000400000080002000000000080020008020000860200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008000400000080002000000000080020008020000860200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008000400000080002000000000080020008020000860200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 54, 59, 77, 87, 101, 115, 157, 175, 202, 219, 231, 235, 250] 0x400088008000400000080002000000000080020008020000860200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
