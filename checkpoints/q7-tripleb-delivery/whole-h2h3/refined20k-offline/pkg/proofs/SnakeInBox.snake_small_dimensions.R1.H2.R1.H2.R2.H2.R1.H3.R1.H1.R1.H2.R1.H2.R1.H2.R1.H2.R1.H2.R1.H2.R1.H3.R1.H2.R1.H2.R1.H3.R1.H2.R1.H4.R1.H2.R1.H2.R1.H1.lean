import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a631461883)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b22644a889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1d439855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde19c17827)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b43584d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d639c718c3)) (.fork (leaf 0x13a2444688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb255d2b8)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c4578ad) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021c436851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x12e25449883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c31847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc33837) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844e899) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15e27c4788b) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba56d236)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4781f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x104151) (leaf 0x1da394668c5)) (.fork (leaf 0x1762d459833) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc53827) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xca58d240)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c31843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21dc39867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4e821) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19a2b44888d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb6565234)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043f861) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822c456891) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3544a855)) (.fork (leaf 0xea1cc31853) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12222408809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc6d8623e)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc33863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422744a88d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43b839) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023e440879)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x103145) (leaf 0x5702e)) (.fork (leaf 0x16629c51883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de39c718c7)) (.fork (leaf 0x1a224447889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbf57723a)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10213d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ce394718c3)) (.fork (leaf 0x19226444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1d239c728e3)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be35c69897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xce595242)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842c851) (leaf 0x123896))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d42a835) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2f45688d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c234466851)) (.fork (leaf 0xda1ac2682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c4e899) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb4561234)) (leaf 0x1722dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d636c668cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2744681d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c23746a89d)) (.fork (leaf 0x104a07) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe214427849) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc48831) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3646a855)) (.fork (leaf 0xf61dc3a873) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x101147) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16625c49883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc4d82302)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ce1a433847) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422744d895) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be3746d85b)) (.fork (leaf 0x106a0b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc4782f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x85)) (.fork (leaf 0x14227448821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ee3a473867)) (.fork (leaf 0x11218f) (leaf 0x13b846))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xbd5732e4)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61b43582b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023846c8a1)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1b235c6a8d3)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61cc31853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea1541a815)) (.fork (leaf 0x1111a7) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16e27c4c897) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x121812)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ca334648c5)) (.fork (leaf 0x1c61cc33863) (leaf 0x124898))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xba15426845)) (.fork (leaf 0x17e2c4578a7) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae35469853)) (.fork (leaf 0x10c16d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822844f891) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a844))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da344668cb)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x20220430841) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a472869)) (.fork (leaf 0x1aa25449815) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc8589310)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b232462889)) (.fork (leaf 0xee19c23827) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2844e88d) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x10c145) (leaf 0x73066)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de39c53867)) (.fork (leaf 0x16228448889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc157b2f4)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d6394718a3)) (.fork (leaf 0x19623445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc738e3)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22a452889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13225c4a889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x122894)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a631c61883)) (.fork (leaf 0x10aa13) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22844c889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc2a835) (leaf 0x106605262))) (.fork (.fork (leaf 0xba14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2b45288d) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a233464851)) (.fork (leaf 0xfa1b43584d) (leaf 0x12a824))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2444688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb355f2bc)) (leaf 0x17a2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b6334658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13a2544681d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235462895)) (.fork (leaf 0x1021c434831) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16625449883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xee1a433827) (leaf 0x12581a))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646a899)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e891) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15e27c4780f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbc5712e0)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61b435863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e2844f81f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023846e8d9)) (.fork (leaf 0x18628c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c6b8c7)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61ec39833) (leaf 0x130830))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2dc53827) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13e2644b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcb58f240)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c31843) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da394668ad)) (.fork (leaf 0x1762744d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646b859)) (.fork (leaf 0xf21dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x10716d) (leaf 0x12b826))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1c22844f899) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15a2744680d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11b806)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3746689d)) (.fork (leaf 0x2022043c861) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1de39c578a7)) (.fork (leaf 0x1622b448831) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61d439853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x15222414809)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc758730c)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4748d1)) (.fork (leaf 0x1422744a81d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e42c839) (leaf 0x134838))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ba354698c5)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x107145) (leaf 0x6704e)) (.fork (leaf 0x1c62cc51883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de39c638a7)) (.fork (leaf 0x16224446889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc05792f0)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec35863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e27c4781f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e63ac728e3)) (.fork (leaf 0x11e23445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1ea3cc728e3)) (leaf 0x1ea2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xcf597242)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 8 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b42682d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822844f89d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb5563234)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a433849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61d439863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x109147) (leaf 0x14620c11803)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11f88e)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1181c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43b875) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf61cc35863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x87)) (.fork (leaf 0x16629451883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c63867)) (.fork (leaf 0x14224447889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11d80a)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d639c728e3)) (.fork (leaf 0x19224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x13e25c0f817)) (.fork (leaf 0x15229c52889) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xcd593242)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354668c5)) (.fork (leaf 0xe61ac31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23bc738af)) (.fork (leaf 0x17627c4d893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646b859)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xba16c2684b)) (.fork (leaf 0x1622bc4782f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c48821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e2444788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb956b236)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a23346584d)) (.fork (leaf 0x104169) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e2844f897) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762d459893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61dc39863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x1aa2744c895) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x120890)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110619430))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c4578ad) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea35469895)) (.fork (leaf 0x108a0f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a22c448889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e6394718a3)) (.fork (leaf 0x19626c45883) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb155b2b4)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21d439855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x15a29416825)) (.fork (leaf 0x1d22c454889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722644b889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd159b244)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19631c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722844c889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1d439835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21b43582d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x15a2444688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb2d5e2ba)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x17a2744a88d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc56831) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c434851) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13625449883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc357f2fc)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1a433863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xba16c2a853)) (.fork (leaf 0x15e29c4782f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc35867) (leaf 0x12c828))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1422744c821) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13e23c4580f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xbbd702de)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x19a32c6284d)) (.fork (leaf 0xf61b435863) (leaf 0x128820))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x18624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61ec39853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2744a815) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcad8e240)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0xd619c31823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc39837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xda17426845) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae354698c3)) (.fork (leaf 0x10616d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822844f899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb6d66234)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d636c6588b)) (.fork (leaf 0xf21a433829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2022043e861) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e22c456891) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61d439863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a893) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc758723e)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b232463889)) (.fork (leaf 0xce18c23827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4768b1)) (.fork (leaf 0x17a2844e895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e43a859) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023f44087d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e636c69893)) (.fork (leaf 0xde19c2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x105145) (leaf 0x5b036)) (.fork (leaf 0x1c629c51883) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x14224446889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbfd782ee)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61ac3182b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3ac728e3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d22a453889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xced96242)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842c821) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2744d893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d42a835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e234466891)) (.fork (leaf 0xe21b42682d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14227c4e891) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb4d62234)) (leaf 0x17e2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b63346588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23746689d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c4568a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba35462855)) (.fork (leaf 0xee1d439853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x104147) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2b452825) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11f80e)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xde19c31827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4778e9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x10c177) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x7)) (.fork (leaf 0x14e29451883) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239c638a7)) (.fork (leaf 0x12223c46889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xbdd742e6)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61bc35863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba36c6a8d3)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e61cc31833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1171a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x121892)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac31843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23bc758af)) (.fork (leaf 0x1762744d81b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0xee1cc33837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xde19c27847)) (.fork (leaf 0x1de2fc588af) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1c22844f891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb8d6a236)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a23346588d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4d897) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x12622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc31853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x120810)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12681c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1422744681d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1de1bc2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x79072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a228448889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x11e80c)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x19623c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb0d5a2b2)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0d416825)) (.fork (leaf 0x1722c454889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422644b889) (leaf 0x140850))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd0d9a244)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c631c61883)) (.fork (leaf 0x1021842e851) (leaf 0x123816))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d439835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xda14426845) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2b45282d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b43582d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11a804)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d6334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2744a81d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c23746a8cd)) (.fork (leaf 0x102a03) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc54831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a625449883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc4581300)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ce1dc34867) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b23544c859)) (.fork (leaf 0x104177) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1de2fc5788f) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x5)) (.fork (leaf 0x1c22844e891) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbcd722e2)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023846e8a1)) (.fork (leaf 0x112a23) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1da3ac668cb)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe618c29833) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ae2644b893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334648c5)) (.fork (leaf 0xe619c31823) (leaf 0x124818))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da3946686d)) (.fork (leaf 0x1762744d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc39867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae35469893)) (.fork (leaf 0x10a16d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4c821) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2744680d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb7d68236)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba344668cb)) (.fork (leaf 0x1d21a433849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x20220438861) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61dc39833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc7d8830e)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4748b1)) (.fork (leaf 0x17a2844e88d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x109145) (leaf 0x6a054)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de39c63867)) (.fork (leaf 0x1a224446889) (leaf 0x13c848))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61ac3184b) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1be27c4781f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d6394718c3)) (.fork (leaf 0x13623445883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x101153) (leaf 0x1de3ac738e3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee35c63897)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1422741081d)) (.fork (leaf 0x1722a452889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1661cc1b833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x122814)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(filled h 41 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 57, 89] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c6a859)) (.fork (leaf 0x102175) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x720dc1a833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233448851)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1c22844f89d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2744888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb5d64234)) (leaf 0x1ee2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d63346584b)) (.fork (leaf 0x1d21c434867) (leaf 0x12781e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1da394568a5)) (.fork (leaf 0x1622b454831) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x18620c21803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c728c9)) (.fork (leaf 0x13a2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc658523e)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19231c62889)) (.fork (leaf 0xee19c31847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778b1)) (.fork (leaf 0x17a2744d81d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e43b859) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e635c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x102145) (leaf 0x5602c)) (.fork (leaf 0x1c629451883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c53867)) (.fork (leaf 0x16224447889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x11d88a)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c728e3)) (.fork (leaf 0x15226444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xcdd94242)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca33462845)) (.fork (leaf 0xde1a433863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17627c4d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x133836))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844e899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4888f) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb9d6c236)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba334658c5)) (.fork (leaf 0x10a169) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1ba354668c5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc29833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc9d8c240)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17a2844e81d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc56891) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea35469855)) (.fork (leaf 0x1021c436869) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x340580a012223846010) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1388c0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb1d5c2b6)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21d439835) (leaf 0x105603262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22e454889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1422644a889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xd1d9c244)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6e60dc8ab08753103c1d3c51b09dd0e964ac895d158d0e8e28f8a8f15650e6e484839a87430f941e5839d86de0dc411641fb83f623641cdc90d04950e5e55889e30e610e56559851b015608ba1c9c51b0a3a1e621c8c117023209221c7c893112e091a1c6cab3046e2c0c11941fb91aa07ec46c438b86ce0d8c11643818db22acc28d8ab886ff0bc4168436986da0dac116435d867a0d0c124435b9ea63d8a166c2cd1b2d0d661668d9486af0b346c9433b859a3642196c2cd1b1d0a3e1478cae864f0a3c6564325851e32aa190c28f19510c7e1478ca682c30584650431b82c2327a18cc16119390c4e0b08c9a8623058464c4295852a320a186c29519010c2e14a8c7e860b0a5463e4303852a31ea180c00b18e50bbe15d8c2085c30aec60f42df8576307216ec2bb18350b6e14b8bfe854f0a9c5f742d9854e2fb2156c2ad17c10b0e1568bde85272f44161829317850b5e1618bbe85ab2ab441542d3955a1b9a155caa70555050e553814281632aac05842d187ba0f2a167c4a515710b366c580011b190b2e443888b158d06d60da8ab08593025404642af9316263412342a3955e1c4c59b871085332fdc5fc85e2852b31dc1378c7882c3325464b815f82be1b8455981611571057e558815f15710a466428afd190d0a3e651827b19490a2e6328c6315ee30ea07fc0ff189d002e0058c5f189e0a3400582b50576317c1458c11184230cc00582bb052e317c1458c61188e312461d8c2f183e0b24607428d984a2bd4613428b989e301c5768c0880170b2c14782bb18460ad460a82af180a0a9c5fa82a3051a0a4414a82990516002c7b08f5f1709002e0058b9285170a2c5d0429985322eaa14ac29517710a461488bc8851b0a345ec42a385462f9a147c2bb056a0a5c15382ad186e30e46138c211822304c6048c0117de2f841668293051e2f045e18bbd1762041c5d742cd97a2199c5e642cb85760ad414b8c4b189a30ec1638c331842304c164cbff17ee2b9c5fc42c7987630945788c2685870b0c5d68261175d0b0e1478bb08577305c1388c18856b0a5c1578c02852f0ad415d829705260a3c5e98bd5179a2f045e18bbd176204145d742bb855a2f8a15ac2a717e10abe15782ad05462f92157c2a717e50ab65ed800317b90a9e5f4826d17d50a8e146829717ad0a36148828d178d0a4614a8291176d0a5614c829517510a6614c82a31ebe3d745c142a380162e4214cc28b173d0a5e146829317890a36148828d17690a4614a8291174d0a5614a82971eba3d6c5c0429780162e3a14ac28b17390a4e146828f17650a36148828d17490a4614882931eb63d645bf429380162e32148c28b17350a3e1468ba3051e0a447ab8f5516f50a460058b88851f0a2c5cb428d851a0a3c7ac8f5716f90a3e0058b8a851b2e64145caab1729002e5538b868013002459a800a85130024599800a850f0024598800a85070024597800a85030024594800a800f002458b800a800b001456b800684f7001456a800684e30014569800680070014568800680030004567800284df0004566800284db0004565800284c30004564800284972ab45548ac284932aac5538ac0848f2aa45568abe845b2a9c5558abc84532a840054227952a002a112ca910015088e51b800a844328b4005421d9456002a10dc841000d085e41f8006840f20f400341fd9076001a0fdc839000d07e641a800683ef20cc00341e19062001a0eec8070005074e4018002839f1ffc00141cd8ffa000a0d9c6ff000d06c637e8006835f1bec00341ad8df2001a0d5c6f7000d06a637a800683231bcc003418d8de2001a0c5c6ef000d061e3768006830b1ad400141738d66000a0b8c6ad000505be355800282db181c003416b8c0a001a0b4c603000d059e300800682cb17f400341638bf6001a0aec5cb0005052e2e48002828f171400141458b86000a09ac5bd000d04ce2dd8006826316e4003412f8b6e001a096c5b5000d049e2d98006824b16c400341218b5e001a08fc5ad000d04562d58006821f15ec001410b8af2000a083c577000504162ba80028203001c2b9800481fb001c2b8800481e3001c2b7800481df001c2b6800481db001c2b5800481d7001c2b4800481d3000c2b2800081cf000c2b1800081c7000c2b0800081c3000c2af800081bf000c2ae80008197000c2ad8000819300242ab800a818f00242aa800a818b00242a9800a8187130c00440c1897e002205fc407001102f616f800481770b6c00240b985ae001205bc2d5000902be168800481470b3c00240a18532000204dc2950001022e149800081130a3c000408782e60012042c1710009020e0b78004810305b4002407f82d2001203dc167000901e6065800480ef031c0024075818a0012039c0c1000901c605e800480df02ec002406d81720012035c08b000101a6044800080c7021c0004057810a0002029c0830001010603f8000807f01dc002403b80e6001201bc06f000900d60368004806701ac0024031806a0002017c033000100b60188000805700bc000402980560002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x16fe00185be8cbf0a044b5465b84de04da206c28108191936136808c8c6f098401c41bb83762ac2171c00505c511062208ab88893112455c4447888e2ae2222c445157105d613d8174836f06dc55841a5834a2aba03ec00300f9066e0cd8aae8c5b09bc35b423184622aca119c233156508d611a8ab286630cc455a46298e222aba313c713155d18963868aae8c170a2454e433986722ad2197c32f1569181e5288aba8c0b295455d460380122a922f2ca4d1575173652b8aba8b33294c55d44f1949e2aea228c4f115750c2e13685cc85bf00242a742ad889a1144562428d942a141c4ca405180a2166455740d5861603546368c630d22319206ac5e505be313c14682df189e179406a82ad188230a416e856f05320b6416185a705ae2eec56d8bbc851b30ec61f828d0559035661280d5184d00ee3e8803a833b0674557460185ee0bfc11645ff81ba036c11645fd87d624ec1e6443d8b2610f22fdcce50e86339a2fcc9f716ce27ba2d3c5a7179d0b7e16f8c568aef15dc79345e78aee3c922f2c2df18b10a6614c8bfa8adf15bc60545db903a254446a45d98e5e2ac22e9cf011e0612d455c45d1956a0b14259851e8b9f0fac2e5c81d11b90d166fd83451bf9172669a87a11a6d171e726890f1c9d171669a87a51a6d170e1c583e107a1170655887e90b3e1cda2dec74903c6092c2ddc005049116e66b887ef1add16de6a18d451a6a34dc6948b151a4116d63c98ab28b670f2457783d28b631fa43dc45af8c461ee2257c4af156916b60ad84468b570e7427d41bd837a2ac22d4c15902ae2acc3f28ab08aff0f3c58e83c88ab72ad417383fd0ab511864858907158d110e44a8899074f0e9c55d43ff956608e411a433587ae0fe41e94301895a05ec23f42e1909a162c43a42db87fa0ffc163c5f50cf50aee2308aba856b050426d4297824e04cc43942958b4a0a4619a8ab4851f110c55c416184c215fa0a0c1410d962aba07fcdfb06aa37f2005c2910b520a3c0b082a719260a5417082db00160a5c15a82bb18e6318c63a8c25058e03fc6138c650c522fe207fcbff182603fc6138c650cb6302207fcc21181e307c61a8c4701fe316a16dc2db185e0c041458c4285c30c0414582e1188e31740058c748b5332c465d4291999e33342d48cbd052232fa2d4c2a7191e0c6c193830d996232e2153c30d0b520b7c62e82a705c231222d4cc7105be315c6278c6f18ca2be463142df854e311462182c7055b0a4c61542a785260b6c618429385be16a42d582a7055a169c14945ab85322ff22d4c56f1819169e55a85a7179a16945e545a795622f340338bca8b3b35f40038d7e8b0336dc0028db88afb2ad46e282fd1b8d15ee74389631d1115e677c8a171ded15de79185071e4115d67a182891e890bbe7a580091e990b8616d8c3505de15bc15a8c1085b70b842ba829905b515d62b78c0e8ae72ad46d58da9058a2ae2117c22f156515c60a881c30379096e69a825b1a6d15be60385f7181115b62c687148ad725344a38ac687cf0f9c2ee86528ad3182c30682468acf3b5c2278ed88acb26645b1899a8ac70794562418b9562135c0c587308ac32acc0a98514846f08dc55944f589ea2aea2afc6230abb1fa433d455b956a0d741248059078915664bb8979048d155e3878aae8aab017c197450794ca141c55d41638cfe058c2a9c68b049515460f381e9045915363ea8267155d14fe2408485158914de5628275047208ca29acae90421068e557817b155e04fc0e181a28a6708ec09f82128a6303ec3e8804f155d0e461c88249009603ea297c509047e083a296c159045d14ae0f4808c8a4f107420d822c8a4b120c2438ac48a3f2ad44b183388a3b2214447824a8a3323645b188da82c719fc0b1867a8a2b08ec11a407b845e08cc03d8501847a092227ec7c10cd61eea275c26b0f75139e491892704951376502884713e1136e1068ae50421135e3968ab0898b1124580844288fb1754327403d8ea61d44563403b8ee21eea014ca8115720ebc55940278052009c01d803d155e02cc55787d10c1e1ef43f7847d1571130e422824689631f4425844c18c2224e225fc735167a1cca25ec7e70ed21efa25dc7d10f7512de423898b13e112c630787e90f7912ae57f81ba8943211c43a433386662ad224fcceb1a01126e69a82411a6d12564818b4511f9101e2038ab28923051c0b882468917240c5a3890088fb2ac40df8b01037111ee35f86b688ef220423b44799e160a0c78644778d1e25aa238ce1f1c6911be74a82811d2d119e796846688db2c9427b446b8f3a2aca234cab5095a0cca212c4251e6d119e2128f3488c313e458884ee887710ec34041fd83fa085c439443d8fa2183c328443b967a1a0a21bcaaf0fa210d6557870f03521c32218cab5094a0cd2216c60b0b9910a655a84ad0669109e28284f4884b3cc41438f3288471dcc3b88246881719ec5a4867c82db05b412544098fa2183c32740b38fa21fa430787bc80330064059440782e205bc3ce43f58db2091a0dfc1bf15610fce0b481ab049505ae0b5824a87e320745308994878f1fa43de43c5956a0cdc58d8332866f0cdc55a43bf8ed22aea1ddc3fd15690ed655787d107690ee62798aba876b2abc2c98a0b0e190bae17582e504590ebe558815b094e06d20fbc8f903ee23fa1d6c15b087d) (ReplayFast.packedGroup 6 0x1a023b6c58b048d1d8e4ca81ad133916162c281608cff1a145a2867e8ec328143a8c81d025f21d4097887c8e9b0e6c125881711b51d2e34485eb0d011d1628284508e83207453988d48e7b164c50a88748e732074364828c8e6f04cc097865087cf0f9434483e68e6b035c06c822c8e6708c457f82328e63035c397c0d90df104ae0b08246825304ac0948ac48e5b298455d850703d613d2392c58902c11c862a687be8e3b05f4116471b8b16058238cc22d0aa205a220cc98f1576106455c47158fde17dc33d4713827a1c460ab865a82d304f40bb865a82cb05940b486808ca7188c49f85dd0d121f44329470f90261982386c22d0aa204da255c17b09762aba0dccab1095606e2385ca0713f5011617880d900891c263f087c70f791c1e02180d902f218da381cabb0a0a07c427a47018fce2aca37fc1f503e608b237ec7ef0f711bee0aa865a8df3105c20a822c8337066c582819c8def070c0e38248898b131455c46f58126131a25ec26709791bce55d8a6112ea13c2022c045030618da378c61d06151bae4bd897d048d1abe12c82088d573ad4764433b9d5239f419d46a79ca6399a196c32d1c851a967148e428d4338a471e469f9c02385a34ec2d91bd51a6e6eb8dea8b3b375c6f8457d8b3a15f234ccd3b1a9d1a5e69d8d548d0f151c69245bd9a1e34922dccd0f1a550c7e18f8d0085d70bac66e45a7998633722c0c2eb19ad15ce6618cd6865b0cb43528e2a865b0c4c3508e1886270c4c2dc8e0286270b642c08dec85b315cc16c8313065a36822b9c5731bb10b662bc82d90d3e359a2bcc5750d3a35422bac5490d3634f22a4c5470d32349a2a3c5470d2e34422a3c31f0d0e340a29bcb110a062acc27f8536863f0c0c2d38cec86070bac18f8cd8859309b4009836905910bae1888303198900e6007800d04c2017c175803888ef252c14084768a531d1c0ed85bc880b1fa430f87b8850b1fd43754149850a052215bc405056d02d620280b4856714a4159445d8a9211721b0c54906c1143e2a3850e85270a4c35742c38526314c161857918d50c4614983110aea31522bbc6a70aed11e623c86aa8ddf1a9c35546ed9daa3b9a374ced31dcd1b9e76a8ee48dcb3b4c77246e39d623b0a370ceb11d811b7e73983588dbb392c73046db9c92398236bce4b1cbd1b567248e5e8da3387c71b46cb9bee3832363cdf91c1d1b0e1928de2859b356c16646bd9aba0b3235ccd331a8d1ade6988d468d6b34cc6a446b39a12346a005c00b19f11ac60058cf68d5f314c18842938d5e0a4c61646af98523102177cf3b05dd0c9e79c82ee86373cec79f430d9e723cfa06ac0d519c10b5e06a8cde801703540058ce2854f0b5c66340d58d5e0c34193831b01aa0a9c64846af85ae332a356c2d719910bbe79e82ee884b3cbc21245779e3e15da355cf1d0aed179e78d85e68d533c642f344799dea11e2353cef308f115be778856e8af73bbc2b7452b9dd614aa1acce8506b10d5e741835688df3a04237857b1d1d11be2378e9c8d4b3854350cdff0b7337a42c0c5731ba90c966d383248643369419043199b460c622becd9f062515ce196857d0b0236742b98dac8b0316046dd457d8afa3722166cd6d05990c166b5830485bb35a416e459d9aca0b62196c69f065a16746b185b91ae516762ce8d808d3f353434ecd390d37348c34ccd0d0d2f33fc343cce90b4f335418fc30319810c4663482c2860715e42d3831f0622322463383028b4f32c4659457998a215d66148c3c85332ef414c435b97760a62177c35b05de15d47a442ef85de3d421adc35b0af215d47a3457985de3d3a23cc4791e1215e477f447988f23c4a2b7c56f1e0e15e477e456f88f23c42295c52b1e0a15e477d452b88f23c3a1acc3590af63a4a1acc46f1d410d5e1ab857b1d210d5e2378e9e86770cec2bd8e8c867711bc74d4325864a0cec2b98db4867716046e143258afa3742190c321064a15cc6d943258b023702190c57d1b9d0c6618c83210ae636c2190c5811b7d0c662be8dcc86270c4c18c85731b5d0c662c08dbc862715f46e542cd859a0c4c2dc8d7a862716746c4430586b20c142dc8d78860b16746c342dd86ae0b742dc8d7685bb16746c242d986760b642dc8d7485b316746c142d785ae0c9406a8c8d06310b5e6588cb685870b0c1908313060a322a161ccb119690a6616e856f05320b6416182d70b4d0eee424884f07760f2203dc07b156502ae13680ab0a5504de137818102aa04da2e7c3e10b9d195e1f08a610b9d0a261448a9c811b09b4049808c8adb1fa42d7454f93ee12d455a4535955e1cfc2b640cf84da033c055808c8a2b2abc50386cb0e2513de11d813f0a6a14ca23dc26f08f5131e136852a89532acc0a7851488fb185423e442d84da10b224ecab915022a0c1d68ab287530ea455d444d98ca1a446314283893a0a0c2268349098d0026254800907f6150c2a741a18ca22d0432b40b180ae17dc058419f955e067c57d81a089e72aec27b8b2709e5033613880cc8cf31cc455846778e6e2ac233ac4f7157513be2778aba89f313e455d443f887e2ae2339c79b156519c63cb8ab28cdf1e64559466b8f2a2aca334c0070ff5199e39a8ab08ccb1c54557466180022032143c287152d152e144854a8c1309c430442d382be0b4a056c5f7155602b214dc0010535))) (q (ReplayFast.packedGroup 6 0x2ac2036c06d00e2083a4b4cedd0ade1aa245cce5708df22e4735846e92cf008c00d87bd0f761fbc5ad807b01522aca4b2c7d11291257646587b88e67008c00d8ab30a0202a4399495993b23b62466cce503b2339a03cc733156501d603a8079041d01ce0398077041d1ff639f87fc91971d9c3b2824690d7232c4668994906b06c412546ed9d663ae476886ed0dde109441a84670d5221ac2bd494b94da182a2a6c54d12931ef45ad87ba928f37ec3538dfc8cc3156440a8660928b37f46fd834f15690d4e1a7835315891a9e1a98ab486771a9c19d485b90b637f2425c8671ba5130e42584c292831ee45a587c0927b19bc5a98670926b1b24503899485fb0bf455a49339566347c2e489319a5234fa2b8c5711561069e02481c7034d140611d8500925f0d9428284fa925b10fc05b844692571b144ca492995621cec493c6d30ccd249650d8a2508c122a655d851b03d613ca452cab3101606340b547af914a22a412345c59a6a34dc2e287af158d0dae1b582a105ca201a2dbcd450b6e347c69442c385861f3c125492388aa2b12162c2c5157105b60c6866f02da23f21f6c3ed158924867378ecf06ae247e45a8ebc833b2abc0be819c923712b40da40f981f203d410549198bc6083248bc5dd0495244e55c84a7087d241655c84a7088d240e22b8ab88e23060438848f38282264a478c76911db2a0452c48e585022b1a2dac7e70b69238e032846891c31f4409e8aae833b2abc244819c91b3208c001824891af265c5a7899c833b013c0ce48cf956608d4575823091932ac40dd8adf0379209e09e82630415154e413843e84d709ac105420784ee06d20f1c87d025e081c12541db99ca339c0ed81e30491047634485528103082c040820e8237046c08e8ac4827704ec0a6865a918b2abc3648a070c49019e0338ab4858b0b1455a43c78c460f1a41ccab102a2070c0dd48378dd61c3a404c80911ad1e1e30c87ba86b70d6c76886ed10d61e1a2e9c60f0f850a9e2e98cd315622abc65f87f5054e336c67746df86b61e1a2bbc35b0aed1ab641b86de867720e441b833a8a570d6c295446f906e11ba2bec5d30d590b663d0857c8533174c3d0829905b237c218cc7a1063115d62e982990aea3552190c7a106411b0e3d086c285af174c16b48c38ba60a9a175c2990ba60baa06ac5d301a91a7614c85d30f421a72343c5d305321a1a2a4c5d305321522189c2990ba61e841898e168b030a642e985808af3174c14c857891770a642e985751a9d0c7e2e98299063d0c0e2e9829906050c462e9829906210a2e2e982990515151e2e982990a8e34aa359c00b0d650cb62e987a105320cb2377c35b0ddd11e61ad84788adf0d6c2b7457b86b615ea371c8390dc51b8641c86e086af20dc1ab4359906e39d41ac48b990723ab245ac8391d5d128e30a8617048d100629084a3080209f42a182de9167056432d48af880a1fa4123861d0f7122ae55c889f82b608d2306c60d02c1226e3068724911f126c6a1488781de167c0b14535955e14d42c6873f110d222e46b8b5f11b119965578665110f2d3c2ab4883836e2c240df48819a6a096469b487f858a240a2a7c54f15710bb617682f3045921de55d876915021792438c769156517b62f688fc90df31943488c628c2730943098c2690db0504364821290d73b8c7638eca90d33b5c4118ed890c70a642e98303093e0c7c2fd8cd290c30cfc1a08ac490bf0d7415f83388b07166c2c1816090bb026411e821290b3056c0de48558f7a1f0430f8422909f379c55a8e091c1621161a28def1087374c6ed48419c0a381c1a28dd30d3520fe21286a908ce20d241ec459157120ce2e88ab88d6320544ca400b8ba61ac441e8cd1107620cc005483d85ae002a41dc7f5197920e675184191d49174e6428141190d0d6e2e98ab485330a642cb835a906f39e44ab8e76906b3d041774833854e0352418c4a508fd20be28e83c4905717ec65f4829894a10fa013c055004e18da412cde71bdd208e4f089df0495208612386218c4216840b0481980be203a27cca81151e13e2407c0430c6d203644783c4820f0484098867c820b041c082867a90171a0408f867a843707e410d4651967e1942346c68d0d1e2b1a404cb4111b917a634485e90d0117be253847e885b17bc216428994120a22403c2c10535201610381e111f91a560238636881717d420546938d2a1a4c563480395621cec369867690030d2c12447ff8a3613ea047c0a7011d1ff639d824a8ff733940eb8ce6858734d43d48d36852717ec669857285170a4c14582c28ff3376c6f7474f99ca1d3c67347f79dae278476c47f599ca072c673428f95720a3c58d84468fe724342f588fe8fd73ae476547e3861a0c9a3eacd0b1a251ec64c587b08f9f34d43d68d3689cf39342738e4e831b19bc0c685b48f6f282c4f8416791ba059c46a47b592ea1ece40e8a050ec51ec640886608f570bec17a822c8f4f33943a38ce68f43366440f8d9a8f3f148c55c479d8c5a091a3cdce451cb5023e047864c8f3301843834797824e045433e4795873623fa3c9c3e107951e36312812d0c4d1e2e7678ee08f130ff42d947878dde15ec21286a9061a119c1934785824a04cc33e4779879e2c7c1e547779a2634a23bac59114161dbe43b8b5f10f1086e10d890082d717d447f81f702d6) (q (ReplayFast.packedGroup 6 0x99c3dd435b956e0c9451a835a8b4b223c54685a48ddb2adc37647a1911e2a3443146df956e1b7a34fcaad0d3d0a664478a8d0f420a622baca8d111e15d2368caad0da111c6556847085d72a34175469d951a223c34e4687951a223c3434549951a223c2a44581951a16022bcca8d111e15e245dca8d111e22ea18fca8d111e0c7a181ca8d06050a2e546828a893f223c24f4547911e2a342a346b3911e1aca005c88f0016342468e432d955a223c54687a10659109655b842488cf2adc2334aeb955a386a574c88f1a0d2b9e4478d0495cb2ab470e4741929e1d02570c3cb15e60f4a01cc22d0bfe011c01c4adf808e017256ec5ff07910c4e4478aad151a379c189483f956e11e441f4adb8936347a56cc1eb0e021ee238aca3b04e2208a2b0cab302a62acc11d85610e2a08c256bc171030a265256ac0071589265e0a0899716e623ca569cd411a1616f2568c64910e92b3e50389f0959b28ec22049878d82261a565c25115892b262cd85848d2f1a5c16e4ac382821c42560c6f909f52afe502897513e12af6283881d133929de0438248829b207453b4139829a04e432d4ab795723ca42918f2a955b384444c8e128b6f34bc2db48e391c62ad212cc29702662d9c43d425584b20954124488f99f607b467e476b95663484696888e83db1dac0f68ab29557258c2d94a4d9d96395c5264aa987ca2a52553c7e910a92a9648f8ece8e3b05fc38e4aa389ee2a72550c69b153f1a6416c4a9d8a02092404e82129537342c24d8d1312612a66131885c952f0ff406983cc952b0ff406983d095270dcc1e44a91956a12b417c832e951f2a34627886f060508de280823686230c44546cc250c36309a51bcd151a5228da545c7dd1be52a264a785e111a50f3e1f080d3079d2a16423884d048d2a0e2f1820a94ff28144ce475d8eb61d741234a7d86ba093c430431190de0c4253bc93b11b929c61cd88e711d6202a537c141132929ae0c08183073929961fc83db0799296e0bf817d0739295655d840f115126d61ec89b494a71f343dd4a5185ba34fc6a94a4f810a0922526c46f1d710b763d082dc85b31e8416c43058f420c1235ec7a10d790b363d082cc8d3b1e8434e43138f420c4a02ec0dd00ba18da523c68d0fae1ef2031c05300c608ba225c15b089528fe4a785930c9d28f66fa884e8fab350c2db85c90fa928ee481883d049128e650b85648eab33943aa8ce6946f126c69f4a359d663ae246cc83d11b120d63c688350c4d28ce281854a946337ec6fe80ff100112be33b866700ce12bc1974a2f81de03f43a64a2d8f8e1f4c5634a2b943e0ad2514c0050495236648188d8944f026407d4a23957220a4252807f80fe11220fdc91703f526de48489b6905320a455c4429956a0d742144a219572056c4894a1f847e08e45624a1d82be244a50cc01700220e72506c01700220e72504cab30476054c467454f894a153a501cab506722b8414849fb93fe286c4fd4a019bf614746fe49fd956a12cc032832e87db0fdc1f649f9957212cc1d649f5957622c42f247a19ac2099c6af40d58f4203544f38cda81ab035467949e799ca339c6698b0d19a11c9630b87248f270d943c949db83ce104c45949d3813e098c1058b0f041127462fa88a4939f17d440542bd87b62b1214dc2bd0535231655787cb11890eb655c851b075927360bf80d09397187430f824693932ad403283fd065d23ee0e481c515890c2e4ba842314b101d62ea830a80e723e45b488fa80db0924280809d007f01cc03a806d019900ce019803f036d271e7228ecf1cb6263448f49c5997e169c5578cef19e21fd4668857293670b9c4d949c38fce183c34049c18fce183c3e249bf955e1cec3628626937b257c4ddc963079926e604f820a936f206c40445a38b460cba4dac3e3158926ce1ee83d292d33b2c4b449b184222ba410949af9a6a095469b498f94c21b8a35cc7e70f711ad635c86b51a6a34dc6968d21162a347a4c3ca631329227649d889d127108964ca8225133122d62838a6111511b8e55d84f116ba1732370c61d0c3e0aba309cc4f0c260a2a356c6ad0dc50d661ac86e286330d6437042dd85ba0c6216bc2d719e51e8606a8cf48dc722d43714325916a3afa190c3210f420c946f248ab864237823eec3211bbd0d5e7388356896b12d455c4523951e148c55944b5896a2ad2133c2670fba2aba443c015130d19860738660906f039c41b4759912a1d622e9c7e90ba520665408ab30f3e22aa3d8c0ed110d034606888188de3211c3d845d78eba175c378471382ee1c4a2d6cab90a3616b2164c00d05911436283850c85ef0bdc4c7489b909a226a1b5c41506d5248e76b8ed90ace248a388c4130e21220e4418ab08557207c15542a9903e2a9c15445a78afa169a4d6c85310a2091a24cc149093126ae40e8a0510e926a65408598934f10444d2c4130459268e3af84f09343298455d4991881e2ae24c7c411100d263673783569317018431b4989891a152a4c3c6f9100d2616505859310e9260e4ba8a610b99260644a8a8111fd25fe44a8aba92e72abc2c388c491db1b04316489b8b42226a306c5a10c191d66533875911d90f561fe83d48e7b207439e49718ab227c24b7c6ad0dc125b628088ce92d71f94429895c928b25144a38ac48b4b0c0c18f849f0fea3342033c0670b4a) (ReplayFast.packedGroup 6 0xf5606983d497db22ac6f94b9b8092067a0facb9b1401033e0fa80ce8237140c08d4b47968e11aa5cfc5ff07a90f5e1ef838707ae2e7a0d6ca17091226744ca81ad03c52ebe2ee8bae97d7177448688de93b705f44ed4be99bce2ad46ee8b071bde374c1a28b76864f141c5308450861b0c3419347878ebe1f343c34be78eae1f943e14be58baa23525bcc3e901ea2de25f1c1b113252a0e2838a8297c316842ac44278e8a2cac2134bdf965611422e9c7cd0ba52f76145857297b738244d64bd986ca2b861ee8ae097af1fbc1174bd5873a0e9a213c365084d0d6e6f98e090da21b541ad4bd38a0a027c107411b89fe046a58ec51116392f4645a88d48d9f25e43b286bb0d9e18b21adcdef135a2ddc722835a979f3acc3554bcd9ba62c1a02cc05900f92e366858d130b722e325a4ce471cb5197e2b5865e904b20945bb4603950e180a0efcce503be339a583c59d15d6379c34d4ae99a16152454f8adb11750e560fa839495cf14144544ae5921a240253ec51109fe13ca126ca7d049a218256cc02300f702a403d4395956609dc1ca4acb8c2a2c1a12dcd351a6e096c5654abd86ba0f12294c52919c929365268edc948f3b5c46c8ed88e8f33943a38ce68ddb38b43764a378b3e19e2403c36f100d1826125839b0c11270630d81ed15b11af63e889c086431af419042cd859a0c82361c6bd0d85109616686c28637109418d430d884a0c32368cae50da128be5728e32935b2b9471842d785ae2ba206ac0d515d10c166ac830492d733c457349339692291a410c9ad104114c613385308a27144c55d48a1942e2af2443c101145d20de428896a8cc30384330448d8022221a1f1c0e1106d096624683e2824f049c12c46f191421bc20a1c14102850b5616282d48d0f28dc49942d98d0e0b621e7c365079d2f2e54289f293a714144e94bc983e2024c1054bc78126033a5e2c6c117692f0e17e83cc978305045da4bbf8a0e176a5dec36507c21de22dacab30bea16d25ddce5b1c72391256fc2f315bd02ae04b80aa92a71f9c40540a581b6024605280909297254c4a54bb982f205dc11648bb91760b62376ce5b1c821bb2554c2e707ca2aa45dbcb27152d2b7e0bc8ade967b25bc72d8b3c974708bc0388234973f287c1064afb9a7e1a5a55bc365173d28de5d18a36923338e4720464f89ee099c57d89190c9d15d60778ab685a30d9416842dd8aea0b725daca05103a26525b3c87b16ce21ca27bc4f70a0a01b25d9c95f16612ec62f58608955b04745568162975f243446d4699893e16e2343c68709361a624d9c36513651306424895f09812a3649f861115190a9e1538ae6938b27145734bad8f822d343dd4aeb9c0e2baa5d5c60f0fce2e0a5d4c7ef0f812e9e3078b28974b1f944a04ba3973234fa5d0c3e506392e7e1ee83d08ad304742b48654973b25d41f846b993961ae203ac075048d2e6e13d8a30973317246904b95972a0b620d2c1a5028226522d7c7e70b5d2e5e1928ece972b14ac34c4b9385ce2ad25c8c7e7171f186c3dc4b8d9266126c69f4b8b8c361ee25c4c4b512ea17e2309c84d11950346309831101a230ea1ffcab304e60ffa1adce5b1c5a2634720835911720d6a5c3cd5706092e1676b8a3b1db12e0e3ab87cd0f7d0f8e29d83e314652e0646587e712812dfe37c88a896fb1f944658940926f214449b45619412158249bc93712d52dce6778ae693df27cc5b989ee96f715644fb498f957625d44c74b79943e083a376c98d1cae247c23786ec8a5314a46734b779c0a2baa5b8c09906b92db62b9849e96d707bc0f8822c96cb38b4720442d8ece10b25b1c769128108361068afb041d2a8624f8d148bcf1774304452b893e16f2233c52b0bce119a34fcaa10d3d2d866ee8dee96bf39045aece0515d638b25abcdfb069637f2420c84115d52bce5308af296ab207453f4b5395da00141614b5199ca339c0ed82710e8d24ce68a8932969f07b40f58ab315a71f944a0483f923e3c5c41f49339a3e24cc6948ad2968b390445c4b4394c229625a0cd5305b90246048864c967f30ec627886f0d0d2cf64c686e5123e20fe7678ee10af620fa519c265146515e62bc82d88f1717dc21d46df8dca247c3c586de967720745308166966f3b5c38a8ed8966b1fbc3dc43f784d20fdc5194b3396361a82598c93b109224e2597c39d07912cb64e58b288be3091c2ebc5f10bad2ca63f485b116b21ef2592c81d140a29cc4ca4b23909a108a34ec69d06261a7c590c3451ba5144e2898b1d89fe19d258dc69b0d3d299e2c586249117243444549a39576299c4d14b198152092258bc58d0d1606824e0c76913812c5636c862c9627258c4af85b2961f1d745294b0d823a06822f6c90d0bd92c1e3b38b0695eb334457a8ab09613255c49f83ca960f17cc03a4b0184ce1f0a57ac58115e92bfe1cd85dd0a31051e0a3824695fb15bc41f47418bc21d0257cc59715ef253c40e887495eb127c41585a49083379c55a8ddd1bde2102301c9610c0510b62ea842c95e7207446a4af1936e07ea3a3c7470e92092a4edc13d13b525a63cf851b0b991f8e7708e2d08f239042128e570fc611bc2338eb912d12bb669a82551a6d2ade08e87b10b3e2ab65a28684951b26b44af89388cb704f432d474595760d943a24a3584e2092a447cb6911a51aa6354846690c7)))) (q (q (ReplayFast.packedGroup 6 0xd9450380f70bea1f9c26a881f05520acc24981430366050c61685451572103c17c816506e60d942568a0701ee17d43f384d5103e0ff403280d30bfa0b844e482c5091601cc48683a30cea0e0c4bc87e28707141c2fe881f051a24ac35f8383105e1c1443941b3836629544fc82c5091601cc191879112f225dc35c41b38a8a2ae42078373140e17d43f3817307462a1c53c86750a0e140c26282c50916241c191897912ee272c53886c51326275c0d881b3032228b423583f30e2d13162568ab9081e151417c8a6b08fe244c262815701820e743cc848e91832ae42078675120a140c060848e8ea723f448582d50b221e34314875314590b5647e890902da0e6c3b382d486bf14741af48a586de0e7439a80610c6e1c1c2ca86a6905b19d448989050a0e0b14479848b121a208a412c797020e18a23f1c9770eeb232c35c43f38b16232a191c507051a24ac35f839b14e21e143ba8847139505ce55c840f0bea01cc47f81730bea1f9c3b2876718220e6c36282d482e705240b942d59856159460e82b985c215620a4c5f511fe01cc3f38393114a063430e861f073615642c88785182221cc07488c105a9050e616816506de0d9415482b309260ae40a48dd3095a2ae4207854505f229ac23f8e2306e6281c76380f70bea1f9c75985c71c72398c26a8f17103e07b458881ef03d6137c6a5839d0e6a347c03080270e0e18dc65e85951186231406a8d0b0016345c35a8d2d084a05cc5438a7902860b14051848b15da243448386a71a860ff41918b87189e1f8c76b8ed910d2276408383f28fc737ec6f387dd05161b2c6f9829308e2382468986d5135a34a44b78e451a7e1b9472d8b41131a376c48f88251d9e1f8a0a1ca23122613140a1815f0176030423582550492123c04c826904111a9e1e685fd07d221cc24786a7066520961918dfb10490fce516855682e701cc2da82c51439059655c840f185a0be42a280f70bea1f9c26a84ad057616cc1d1896300e60b140b283e50ef2186c33d83090521059661682f90a8a135455c840f05760e8c07b85f50b66258c03983fd0a36281c3f3881f105a30b42a282f90b660ff426a8ab9081e0aec1d180f70bea258c03982c50a3612b450387e7103e309c0f685b5031a0e4c0af844507e61afc0b989990c1e0592613cc2d05f2151426a8ab9081e0aec1d180f70bea16cc4b1807307fa146c503881f08a20c9c1428a07103e0b4a416c8ff105a07b43b2832718220e6c611c6c51856264a608c5910f0a202c3b781d3139520b647f88a5031a186c1cd87790b221e141f5887282cb202c0b2882287e7224c2fa87e7071e272c2c582c70cf6059408782910a3a1dba16ac99511ae1afc0fc89cb10163042169c8970ab2253c1704285912617d43f3828d11ae24ac35f81f9071e272c40582c70d020b542d083f3105a19ac14282d2982305941254383942a207c1e685fd0bb60e0c17088470922272c3e240b9814602e414840f79822103c55c40f380c21c1c31b80f301ee309a608cc11142a2acc0f5854505f213542568c23157227e42d68a550752056c044850306e229ac154847f05660304249848f0f321c6201fc099007d304661682f9008a30bc2a2809b083a3042617c54505f212b46178a6b062e11fa617c545156613540f583a9157130b64488bee985706440d9866a9853265424888d4984f02040a1820a8cf7019c032867a984b16444394c2387120de42284c219046307260fcab30a36056c1174c1d91820e6c3628992913f2acc28d889e8e0307b40f587010f71306e05180b90a3d24c6689893116813066244830087ef12141fb42938b4e2dcc149896a858f1f9c1634c17858a23e260acab302b608d456e83ae98271fcc46c4add80b6140226ac4d5081e2ae24f2c3fd15b91af607881010d8a20d44c944d58a8a0be425684d506ca0dcc5358c1308fd135635e8ab309aa151430787d1103e2c5c5308a0712ea24ac4f24c13942e13543e8881f0c1e2c5c5308975101224ac1cd4c0d830208b243ac59314162a1443a49e583d6207c44a839b10120e243ff8ab8808b0184022487b8e220e7226ac4d5112a2fba1c1c81f07060c540b344d5912a13545598a6109db25d447844d590f613a417c84ad14d6282c26a84ed06de0dc440f8a6112ea24d44ca88d702820ad409b870d047a1cd40138a3b0b5921ee2a282f9112a207c2d9896307fa30345598a810ed217d43f3818d0fe607dc452824b0c3616443c28779062a254443d89e510e530360f5854505f216cc1fc83fb112a207c6068ab90a36056c3ff850709fe140c4ba8a7f11e20ffc562844f1209197e3a9803d026204d4230865e98231cd41d04c0f8ebe1f2c6054c0d881e2ae2605c7bb169a1f02604c7cd0c321eea603cd3f060930163d48a2904a92b464a78ad0980706ac2b24c018c1e2e0a5b4c5f50cdd2a265b48a8897ff38243684b3f9876313c59f886f17fb2a7c2e48ae897f7207443a4bf98f9e2fde440852897eb2ddc5f9ca3104e22802376ceb3135a391436d896f0dd92fc62fa88fe902f205c0fd4ae187162b82403c2f5100d205e40b88088637128c52942ef86360bba4f9c84913e52fbe3118bb2974307ac49745df94e6177a445c48911152e6634b8b9905b9222e0278ba08bbf177c445416782ce078c46e457581da15d21abce5706ad) (q (ReplayFast.packedGroup 6 0x285419384510bea207414280728c4f209438a45f18f961b24313424d849e09322f7c2c50a3d17a63f781b481ff2ddc5f48b5701fe2bb454f414d912229a4485814c8bcf1fdc57f88688ba32aec1d182ba807b242c40e86bd00790f9e39f862886ff0be43bc8b0906fe0f9c4db81fb0d8a20d42b2440d903a10322c1cc2302cd159e4a7873c881322f445b84088a430be402283a08a2b2acc46585b488e7183c3e8843508b511ae15f824882db05b453c8a2c88bb0dbc383819916d621ea22dc7d11619006617c801888ab07b4278440d88ba164c0d043b18a0200fc12443af8d062d3433e435f8fa20ec2158ca150d7e25f41f841a795761da44d440a393aa1a3204dc60f0fa2253c51f843d118e198c32e88fe80d7095c1168061075d006615880191572056c55d8a6100d60d7c44a881f095a0c541bc841910ee1734278896903da1dc43b9822f0136018c02b80a3096202ea04dc09b034e095c03084b100510ec625187ba83a3074412440bb8986056c11a823f07fe00242808c1500b611cc44183cb03aa26d2051c0bb01450de655d83150c1e1f4458b8ab902b6298444a86f303da1da41bc879f14862064147822f11ae09042fb8823121a1a242f34379957622541b043158fde0aaa183c05b0665069e04d89a481173b5c76c856708aa0c1a044c583184101ae1af831506120c5c1588ab902b6006455d8895103e12b4022806b0a7a150c60780890832026c239841310ee1544505822d0e6a0fc4530826d0126050436286bf11ae17344b487d1098629d453d83ff034e022c01e83b107a20de402b8865045e1fbc42a870f058a0ce21d8cab912c60fe41d8844f098e11042fb82c51201022e4a6845a8113285400c8abb14c20d7c022830905622254256840d011212b400c8abb112a0ac41af804500d6298420685430a7a207c1fc85150ed225d429f40898ba21dc43b987690986022c06b852101120ce2045ca1500322aec53084ad08d60c541848ab902b60f44045852100ae1f442f4897b10aa1fbc1998add071917a64b4822f0fde0aaa2e8cabb112a1bca29fcab902b6235c4b4828f07fe113e22a844f1589148638681411739145655d88950de5103655d81ed0aa21664044849c80d70d7c00c8abb008a0c541588ab902b6225420685150832026c209822d0e6a1de4530805700d621dc4b4822f0fde0aaa28ac019056210341af8045062a0c5c55c8a0b0bde060400c8abb02b6225440f84ad14c21bcc1b0898f12ea25a44ca81ed0ee212740a082c501121c34378873513961de43e887bd00ae2f5a261c62312be130a01ec9070736164401e4379903e173c46e837907a1069e55c815b04c62a6429981a7049228ec051c0a3088113562ff83d08987130c44e44c588de2d7c72b44939bb628f46fa89ad0d8e391436886dd1679123e39a83d089031b144c981b10e2d11ae05d80a30565117e4a7889507e229843628beb049511762c9894f14c2285446b892b10e6085c08e445b94be182a1afca0b00322aec44a835f0832207c1f886f30d7e1dcc1c1440d957622545f74383929e21d21b0c98315750d7e2568a0b0032207c15b4307958a287c12f820e856f2aec530889512ea1bcc53f85cd0ee21dcc24e8a7514f62a14162870f0e16108c4e5821d05c21c242b540098a4209e4004420981060822154c7cb0d92299c15442b39572056c22242b19566006455d88951502006455d876914c21662155c7d10c1e1ef2154c38f0be1095e0c18c0c84a71f2c3e0424f84ae094c12441b38d7e18920b2c40f1639050e0f787128263223456341238b1a06840988664807b00f42ab40f78cd619c45ad8ab2819b256476b408d83e20232062c2f90f110066062837906e6022c00c860f0fa22c5c26a8a6b03662ae406285f506e6006421687e70a8a29ac50382f90c1e1f4458b84d5103e103c2f780cd01ee306418381650ab2048c4b18961078a238c03380610d0a0e7438881410a2a08944cc8995044629b434641238bea19ec0a1812283672acc0d9840f157106ce0f58545095a0be423f8513103e2ae42d688b50176030440482ab121a0e6c158882304f6117422d416584c2161c1ce8ac30c49050e2f483fd0789048e09188d70aca141c36284f30496148c0fb41238436092c362883481ef1f444a788750eca1f12062c0c5081e2ae2062c0c5157103360f687be818b13542a282bb0a362acc3f3860f0fa21ef2056c3fb0799006661682f90a8a135440f84ad01ee1f9c2fa8ab9081e281c0b2836506e20dbc1b98a6b08fe050c4b1895b1836258415582b1056600641b0845d092603141f280451552306418383cd073a20cc1e2861b03de1c4409d806700b61a141248123013206cc1388141081e2424487840d015a103c53e8201049e13cc28b853e815b033405688b511e61f4441a41b3892a0e8c33a8507101103164b184ad1572103c2a282f914d611fc1b98a07114a07bc0ab87130e2204ec53e81410366258c55c82c50ba2111419780c300b6123c22d8249018a2784138835e836723041d1851b0ea5050e2568ab9081e30b42a282f902ca29ac23f837306de0d9450380f70bea1f9c26a881f028601145548c1909020e740f781570e2204ec53e8141104a20b41d1851b00e623fc162839b088a30ac05d845b05560adc22f41439572103c0b2836f06e6) (ReplayFast.packedGroup 6 0x60e30787d103062d6c3dd41838fa2183c3de418183da1eea0b6c53907ed05ae1f2839d07a903ce19e8343049902d63f380b4818303042078ab8818315140448c19008a006455c880716d603cc060871102820ed2060c5450e6a148204dc80b02d5022604487d10c1e05b404d840f1571026e04480c10c1e1f4404d89750819026e2a2860f0e021f444a78a15103a164c43987370e8a060428386750746026c3de4181936e12040fd416d957625d420640c18112253c3e885930c1e285440e847d0812120422d81fd0572235a044c16d01122aec53088950562130c3b9822309e1022606084750111032615f8440818f029c03c40c18112150c29e816d1576298444a81a7142a207406080c700b601844ba8220818f0304044816d157608044a885430a7a25d455d8a61112a069c5598ab9142a207425689a3132a17342788141093a07b409b82c10e6a0f441e28ab9095a2aec53088950b9a1274160881d0302031c0648ab302b625a449684f103da28544ca834d02e6088415a800d06f60dd4286850f06ed00a60d38ab3157607b42a885990f72060c3f787e90051030604485430a7a05b455d8a61112a069c40e83f9018108060b68abb112a298440e80890a8614f40d38a15040205b455d889514c2207404485430a7a069c1fc80c08403080402d80610442088e4ba8aba84432ae4559815b157612b44ca85cd09e225a40c08141093a07b449683db026e0b042808735045a01e402b83d084032aec5308895034e2074234897515722acc0ad8a1511ae25a40c08905069e0d3461287148333069c5598ab91576288424e89690b321dcc37541819566115429f41738a020d3450f416d8a8a02220a4c17b028b1bdc0e0413b939a08b2044c08911222fba079c89117dd02260448abb14c2225415880f3083213c43b9881d070503ce50a881d095a0ada060cab315762984379897503da14fa05ac7670f7102c639a83ca811312b455c840f01122acc00485ad03d6146c0ad80b1018a034c54b88cf14d629941f4847f0182287a058cab9081e022455988b501e60064403881d12ea2acc0f58ab90a36056c1ff840f095a16b40048a1514aa29f41d4850314d60dc423f897712f203044e58ac50502299406c870d0e32265c10088c113b2277444f8079092e1fbc2fb80b50f7a02c4516801b12c2202c38a408981e625d40798ab9081e12b409d89f90b5a07ac162844313da25e44bb8a15103a272c35c87670f22232c15c84950bda022209dc0f31572103c50a881d095a04ec1fe80c501a62a5c1e785fd06e629ac4f689c905722fec3a882c50ece17cc0b6859500ba0e743f387110f7205040a282d5177e148c33a413b9572103c00c880701e608843a2814903321f9c2fa8a1513da27a44bb89790c060aa44e5813b142a20740c08a6b0e6a1de419385d107d6160a09dc22506e2089c3f38ab9081e285440e84ad02ae04ec388814104d21f9c2fa8ab9081e285440e84ad0746132c0b9896312b61d4c162883315221114033805b017a1c6c12488cb013213ac111839284d313cc2238507132e27844ec89dd02ce15ac3e387c507e61892113c22d04c2232c3dc42259572103c50a881d0c4d088e12a820e84432dac38082610c3a15620a4c0f3142a207416940f380322ae42078807142a207425680f314c20fc444a88d702821b244788ab3001227e42d681eb0a3604dc15f883d0e6a299429f850304d21ffc2d58227076103ce00c8ab9081e201c25680f31572103c50a881d095a22d40048a550b5a07ac4ca88d70a061ce41d4814114d60dc437d870d0e6a009c5328a3b089e097c42e40f3956603cc03283fd018a034c2fe837314d611fc4e4845d058a05b440e8a1505c229ac1b98ab3081e05240a086bf0e220e7402e859517f6211c3ba414995661f9c2fa8a15103a0a3433a83a300e625844ad875281e70a140cc81491572103c50a881d095a08840c1806101b2009c23f86370b2a03cc2798507114224ac1118963079a17f42e78873101a0e6a111c81d051a1afc3f385f51572103c50a81730646122c1628c1104450886142819902922ae4207881d0442148c15d84f3073a2b0c14642218fce17d455c840f142a2074256817312c625844ad85b3073a055c38881410aca08943a982c51522111402d8220844f29ac013416d895a272416283fd00ca2acc00c840f100e285440e81ed16d601742ca8bfb10e627ac40688e31112223444285f50fce13f4301816c84471c5422440f39572060c06c80610c6e165446284ad081e11fc0078a15103a0e8c0b989630b660f3435384cb093203ca110c71513b228b43c641498fce17d400c8ab9081e201c40e84ad03da07c45b589c118161ee412b8061004e1f4c3e3861d0c6e165411081ed142a207426f83a315560522110c22114d229e446b82270cdd088650a881d0442258c4b0895b0bfa11a4563888d10e508863f385f51572103c50a881d02e62a1c1108a850d7e20942b2862904461c54230865d0891088650a881d0e162fec43c82210ad51976162848a8333006455c840f100e285440e830103321e645b58711073a189e15d85b30746258c0b942858fce17d400c8ab9081e201c50a84ad06e6224c15d85b30746258c03982c5050a07b40f88b6b138216d435c825700c2009c0af816f0e0e11143138564850b))) (q (ReplayFast.packedGroup 6 0x122417488308d1b298c2784687855e2aea342c2f1026119f620e839c8ce717dc2fa82308ce3217c124466f8032189c557406f80de01e2082c5f502090aa62a282f9055119a63f7845a8ccb2a0433244f595762f7c27a4665912a25d45a141cb839619a2331c7e50f85182e4a78a6d14221f5c30542a986ca0aa232fcab1094e216224bc49710f90e8e18883a28b4b1e842d28aae8a47148c55c465d89361f3c55946598c1e17744a786890b261f4432c412b848e168409542d785ae339406a88c3197e32f45858ce687af0f6c5bc4385870a0f5a063c015018d0a26144822482d70b9c0b5447388e62aba329c94f102d01ae0358ab0863f22445464091802a0242169c31f05a5193655c8ab302a6233c043828e81ff03fc55a462991222eca126c24d15610a060f8828085ab0be416a422792aa089a0b2c1651575189e1748c18884f109c55d460594fa2aea301c505177d17ce5738aba89df105c0f988b288db2aec23684ee89e32aec3028b6f09e117be49e8ab28bdb295c55d409586da02522f4cab3168e19ca02bc96300ad179617d879881831f6c06045d78f5a30120f4c1e9178d174617f89cc8b9f105440345ab912e2b2a2ccc8970bad0a4e14989c48b2b007c00d81d08b07009401081d08abb1d7c3e68c0a8aa31fbc3f3822e8a9725d41e74547867200dc197407b9412088c559807b0ab5066e0cd8aae8a7f07b42838a4108a109a61348aba85471b14151453d94d229b45634535896a27da1d1caf5074507ee0fd8aba8a4306f401a8a4e830b2ad419b8ae30671051e0c2814688ef24444ad84768a3b1b3435d879c8a1f1fa421189408a1b1d7c52944fd9dba3c5457e44eb95721124581844489ab0be422744c3812e07a41054437955e282c2c9843682eb08ec0e181748983150c1fd83d28957168430f855c893f05ec5574499956a0be425689c8853f14f42a5429b853e0a6a24bcb3910f1122e4268724890b019c19740918bfe0242240c89117dd11f655981eb07fd117e3e6875d181510362068ab888bb0ff426a4035837a00d40da445b8f7a2d643dc4457960a06da22ac61b0c320f42227c3e11529033e0678aba888f07b43b4875f0a662aca21fc975159d10a655787d10a6908de11b8ab2834f2aec45380cf834e2dd443b4095812a033a209cab90df2103615f89f888130d7407983f7813a08321f9c0eb01da14721f5cab512c6147c571833687ab1fbc13b887112810f3e50289f0874733445588aaf197a17ec5b6407f80fe10fa1c9c8ff0bde23f21bfc915123a2b1a14ec29d0535097e12f8251041d075e0eb81b686f32ad4504837784920d7415f8a02868f0d1c50f4375857e05ca1b4cb9b04910d5613189b88277180409d41a5942e0692121ca31048625121a7cab102f612b4126425d84ba0842191c2630a020ec409f84da818b031455d42dd9a261dac69787d485ab0bf455f42d3862215f466d8b731a2a151c34382248573104c2088734856f285c1f842b38b26285438b42a987c20f52146ca0713e1069655781c700920692063cab30aa2140406342898a922e62143cd2111750a164a7847c850300341b480970c99076e4af8bf083a3339467381db155e17ec55887fb03a109a63b485e484af250c45384c0849b071c02d81b8844f1f5c52e8288844b0c442be8cdb16e615cc24f8b8d1a16152416e8adb0d2d088e00d801d003e156a110c96307fa1d2a100ca850cc2091a0d0c56f03332f3c76f41498b221992098c71d091211fa091c18d0f29006617c8018818b146c1dc40bb911204c205bc5450189028e1aa880081130ccc057832e80af0b14197404581321aba01ec39d13c900a64af809a803300f405b8abb14c2006420c80290b9a29ec53a860f0fa203042c981a10d1a283c58b8a610b2620740d088d70146117a01ec315016e2aec5308019083200a43718ab309622ae4208841301120114116873509e207b42e6879f02b61dcc3b884ad045e015c05d82bf0882115c40e88d6805302dc44a8aba803302dc55d84ad003200f4091836114f629d455c82bf14c2183c01481a71566056c3e880c10de60de418a87710ee6205440d8819048e08f4280858700b6068422d81490d1a283c21a4123816e00f455d84ad093a0d8201ec0b7112a2aea00cc221024602dc55d8a610402069c5598ab902b6022430787d101820064256823d048208ec280835d000a24b415f888b0a460664159845705561c243f685870cca207450a894f0d7a00f45f5851f04960a1c32f4221816e2aec4ba80b715762984100860f157200a42e683151031048e30780b71576298410081a7156612c455c80090052056c04483e50fa2006425680030036007402d83430096048c445831d103a2854242842908d2258c1fc853f148621fc35e839a840302dc44a8aba83f7108c2784029834e2acc25681fb0022018401441fb957607b42a88599058212720c1c4710da9048e2558122816f151405b41238bd21ee2060ca13129502de06080b7127e2244307895f1272194c3e88b1703062acc0f584ad1572103c28d88b5140e16b44978af110461b144f6899a816f02dc2078ab8816f07ec3f487ef01821f440448c190c1e12b40918a0703062acc0f58019157216b41d68c1f100e110c28d88b5016e302c60a8a6b04ae0aec0298a4906fd07ee3e8860f0f79) (q (ReplayFast.packedGroup 6 0x3b1c0c48ab5157607ac28285f3082e10542ff80ab0f561be41e8805f070e0e141e2820d06a20d2428041899c46124c0f486ec82d72ad45a583fd0c522acc3e68abb03d6099c0c48ee902d62ae455a82f9129e2aec0f583a914aa10044ed840f094a0dcc5068a5b073a141c28185ff103a11fc02f863711aa120c0cb83c5065e178c1ba82128313171c71c810d15662aec3e681eb1a42010c54d80d118760c442be80d51a321dac00586b51572146c50484271d66388c6a583051ba61f74190815d1bce2ad478b8b411bb63b1c1ad8189092507a63fb8bf483cb103c4f841898fee2fca0b5c2f915761d141b2841d083627920aecde7156a1b1c3658b210fb9046e17e83ce821b398c5a5862881f32ad408680a9157903d6559851b0a5903463178629156a0ff455d8ab301a61f3413386490c96191c55480f906e62c9c068811b15762c9c1b78ab515520ff40f580f5075614cc413820d007a08f440e8a0500be21cc0ae8ab882370f3417e89aa81f32acc6f38d4b1a42010c3e68a9b16822aec55a8aa91ba6376c6f7849b1a161acc35b87d1197e230c06a8d190ed62e1c19088ab0d8e37cc42786d115762acc3e682670b8e2aa40f586490c96191c71c811b04de23840b580f91016180c44b8a8482d72a5417e89aa82372aec05b8ee9156607a473183fd01a607ac78b87ab0f2a0f2454a8e2301ea14cc08d8b770dd9057605183c482370f6c2a08ab303d6251c51883d70152132429b404380861f4465f410386920d1a021c7cd156a0a4c1888c3b055e2aec325862f0516313c0218373164e040c400895f109224e2081c2af1576010c593837305260a2c62783fd11860c4461d864b0c921f4455782a701a6191c24080d1020603d41e682fd1355040e1b783111876040c1b98365110e0c4461d85e519a2336c5b98747103a2eba081c7ff073903463018bc31015010e149828b189e0ff413388c3062230ec31782af15761f4455782a701a605ac2a0853b169e16c402180d30c92192c136808d03d2024c0818ab30eca11a444d84a1048d010e0ae80430bca0bec0688cd119b62dcc6728ce703be06240f2811b062230ec07a83d10901046e105811b09fe0af20aec293062230ec325864902ba0bf417389aa82bb0a4c1888c3b055e2aec3e8864b0c920a9c3178b4f0b62191c1dd826f11c20a2c62780d307fa0574240411b8416046c07d446987ca14c20aecaa907a203e444d860302ba128412343bb854e0a4c1458c4f07fa0c4461d80d3045a1eac00086290b860f4444d88cb15662ae455d86f9115212342838603103e223a0b5c2af15761f44153816b05260a2c62783fd062230ec31782fb0b6618a20b5cb4f05260a2c62783111876192c32482af0fa20a9c40684691576034c009816b0776202a234c3fd1576034c55c86f9074e2acc2d58765063e15fc23483c8901b0ff4069856d0afe0f24234480b940a2fea234c2fd13550abe44a846905260abc3e882a7155e0a2c6278311187618bc325864715e6202c55a80d307fa0be42e885c313b62ae2405c7e915661da43dc480795022da2157c7d1054e1fa44a087730ee22a141498311187619243e882a70fd225043b9860d055e28144f8480187ca0b9c54b47119136143a310cab507fa1c42234c8a712be0a4c1888c3b0c921884234862f0c9624e4428850e822f045c51346218fa20a9a234c8530c4102be55a849905f20ff403280af08d11ffe5b588268ff72ac466885fb0ea51f8e16e8b868943281440984a08fb72be431b47d592ae1de23e9c17b12351f1e3b2862c80db006c011806c87470e8c2de47c5917e29ba1bec5930fa2159c142c285150901c60388ab086f71f243eb8ac686a70df41bd820a806302ec0038352805700c401545a982be16a426b47a18a8e09221bfc37f1c99050e20b81428f3f0f8405846c78d8e379c6f9479d8db214523c4c3fd01a61e223ccc7990fce183c0f687b88f3307ac5594573862215ca3cac36504311e460ad86388f1b14ec2a08ac48f131eac2f28b2e8457148c11542079562056c103475399b62dca3a5c41913e2103c55c4743912a25a228ec0df01c603a43b8851c84331eac22741c1843208540e041e583ca1d0c557473d8fce1efa082c0e10fe220844af81048e731cfc2df47379a5a350a38dc55905191c6642483ce805700ac197433794c21ed20e1cab5066e0cc425a81c28e2f2a1455f46a78eaa1a9a290c81d0d7508966698ab1155e32fc11242e994c22d520e1c2fd05d227ba038c14f038606f201acab302b600d444f8c1f00e21482388cab5058227f2115c15f045616d231cc711156100a63f385f50051146631c86310a31063655987e70bea0632389cab102ae1c4625981b48e1f2aec28d846c8e1b142c4c4416997aa2aea0aac15502d11c2e2c48af685671b141594307956a0d7425983070ce11c162ee87048973083c109850717810b7e25c82de8e132a142a547078d1e256c340468d8d1a2aea1bfc37f1c9d08963fa82248e0b1a244868bb08e03148c54086748df716244d546e392c617d44e146dd881e1a5a366cab50492028c15f851e8d7b1fbc0db419f955e12240e1819e8d7728ec53f41bf8fca25720decab1037a2b8c0df42538fce1d5c12946af8bea257c3f386230d011a9e3a78a3503a11a364ba868c8a4314840a882488d2f) (ReplayFast.packedGroup 6 0x84e0bd8212828b2e8c0a2472380ce057c39181ba917f1a644384219855e38b204ac0950431180666d860091571d7c55d48759a4221d4559489d8afe20ec55047298c1e1ca422d41699576103c2a281688e53019c3f7872911561d5c5598ab9156a228444e48bd85f20c0200bc017002a0bb457048bb96ee18da45bc735177922ce502855913e122c61fe84a091571f3460548a787ba0b9c5cf48a597da21fa3eecddb0fb921d6550887491472a8434c46959a261a52450c15b0966034244ecaaf0d920ed2447cb3306751f762e487dc911b1f9c5d1488b96fe2aea40ccab30a022062444cab300362b62443cab1093e081a217c65b085d221644a8a58885f33445588c4f187621bc2c0842e91072acc690849b172911be2378eb890ff2f6c422864a90f7126c49848759a5221c624d8a5090cb342c3a4485f8a2e14445624149955e28544df87fd0292092a1e0ca85135501de1e08e6280df01dc037450b8a16342c16e45b99bb616e21a3c067068d216655d8b6b084d21560f6842690a717dc140485192ae0f32427c75f0ba504de00786ff026d20d66ee859c90672914605482d957211045958444904b151405848218fce273a40dc0190bca2aba104c0870411205e437858a9027008c0128ab505ce0ff4183480d95662c6411b41638c1e058a226c94f15e510be627844d085d202e76b89dd1db1084e2448212900328c455a47ff957622b443b47fb8fb618ba1e5c73107950cbe18887fb197d0446088832e87ef08f41fb47e38ee61dc45428abe8cb7334432d47dd8c961f6e6f38dee86630a4458f83308fa7098c3db8aae8867228c5f2442f954220ac2bf435f857e10cc217896c81cf038c073877306bd188655a8017002a1eac310431186222dcc4b589e70ae503460688ab08f5f14ac57d47a98fde227a3a4c69914a216a4376c49b0d4d11be23785c71cad1b8e627886f0b0118065b9883b051517c6295883b0b15104620882c11051155655c84a509d50d462f58ae4868f019426b42758be22aba0b9c17306a21402122cb8702b905ce1a3817284672ad43008555045902a613a8245015208ca368c86114051b1e28d81eb067d1a9e68f852a8d372acc690849b0d2b34a4603428b85162dcc4b589e717b919c665e8bdc8cb714bc66d896b0ff632fc5ee43858afe2a8465f85fb070a32f232ac81d14e62a243a045378d6614da2a1c5a10b4a1ad43b585428ca31a543ed42eb8a5e0baa325ce0b135918de7058a2e8c5f382c368460391561b1a2e4c8ab1be916f63ee86c68b731f746fa43059a820c122d4cd4116810b5e16b8d168b4f0b5c68c400b85ae002a06ac0d51a2d169606a8d188b43035400545958b4a16e22c5c5a50b7915fe2d28d1486230c442d3457d862215f2145c28b0b4d00d601a8ab085a719c455a412b939604aa063c01b018d0a26169828888572124215411b85f2046a28ec7d3156107a60be81e882af055c2d4406d804201b206dc3fd0dc502ae06d80aa83cf25f428e415583ce05522a4c95f0f5e24e229bc6b50a6d150e5c382cc8a6f1f8c16645339566348424d86b68a5f0a2c2be44e99a961094297800b09d21ad468b8d0b0fce3002297c0d505ae230c6698cbf0fd2183c3e887bc8a5b2acc690849b0e6d142e5598d1f0b921cda274cd211566002c24d86b689b70b6c1e644d18fce3002266c2d71a16002c68b86b4893f006424f42878a920a1a055c36701550a060098280898f1f945b144a185ce2ada249c733060d123650c82f68807027c282846885bf09fc20182de88d307bc4134457950a1eda143cbfd050d0f2e27084e90795113e17883a088570bf42278ab487bf179411643d7810e136a135c1410bc61e0c13543c99396254a1ddcab10966056c103827700ca115a1d5cabb112a2a042f640ad85f2150c056405180a2013c312438d8b421fa433f43879dae3b644ef890319ca339c2ca86a7166e2abc3a483858fea2ac20d8c1a9036215921bac76302cd0d6e55888fb02f623221a4c8b115750cfe28282bd8a8a103c27d42af95d6379c34d429f813e0202103cab100ca12cc103429395720b044fc427d8962006455842318a1609941ef829e845f232c2d7421385e2151423f41e9883a196a0dac61912c9065e04f852e8313194432a416b8ee216c2086caaf142a162c31240f98c361ee207ac7a904822aca068c457036901ee068807b02d5024604b822c80f72ae455a82e715762c9c29d854107fa2acc0f5851b141203e40488ab3156a0b9c1fe851b03d6282407c8b27099a04341e2810900be044403d80f5071a0a740c4822c812313cc0cb841715662ad417383fd0a3607ac50480f90446017c08886f9045e02442158670832f0f141a0833d02e608c4219842b065d062610184c682d72ad40688ab3157607ac5a58ab905ce05ac5598ab507fa2aec28d81eb14120b9c07c8a0d06e20624268810d078a017c08880f502d1062655d81eb156a0b9c1fe851b0cea105c37c85ff00be0f141878629079905ae1d38417082a18a44f2410d9566146c55a81eb06820cfc19e853704fa01ea068cde70086034461d83110afa035468c876b1a422acc3e68a9b060a374c3ee8df300161ad4190815d156a38e40868abb03d62d2c78b85c70c520ff40b585450a822c9c7748d4b1682376c4278def0da22ae428d8a091d66))))) (q (q (q (ReplayFast.packedGroup 6 0x20ac11245dd8bba234a1becaaf076a1afc1be495b85f220c2020c20d008201e239ec60f0e792566307893892ab30ec62786e30be1251630787d1162d0a7614e822c849f23241278944900f0f741c583d08bd3201c559433186860cc227ec77109f9007600d801d060d0b96559824711961b642f440a79566029c1244291956a0b04172829092a70d34198494b8fce2d8a1bbc377156924fe6858cbd0622344c5578293060624fa4a3c0f304190f1e03d83c692870b9c56f803c927f29444408d0b0e92294432e859c850b342c5bb884111922d4c2bc403b8b261f443db803b050924f6308862881ff379c2d487f901fd1d6658d8759082524e63e889488ddb342c34c86ec89fb38e42e3831f0d521e6c7208e6309f924c644487e3175124ae06a8584923f019c044431d808e218418e410184ea04045ed45eb8bd610ea1e6c3f9079924760f681eb0b6924566ed8de71bde24521bdc37b12cd246e5ed887f11ae23245768a5091c330ec47044139876313c20949159a1630ec07f886f07451b8e61d86e2908727fc50d89f28f5f2ffc3fd83451085040668588d7119204045768b510f5d244e44d86f1048d1b6e35286da911f2bfc12547cb917211bc75c86ff1d961f2c35588c9111d244630787e900f61ef2470cc4f10de0e8a376cc070dda0c121d5ca6107551b2676385c711722e5c75986e908de1b22446c88d11c1194e1cd8652921f1e9c50049058a0a146c1b28ac091c333444708ab083433aec0d040179576005c5ec48f3980e220460383050f9e14a4295441390de0c4a0d0cec70dd23b2c771841305de068420848e58ed22e9240bcab3093634846858c3b102e2a7a470cb3f17ee2a7a462cd0b19a22ac457d8bf7051122ce685838710d214ac446c65d153d20ae44688a1117e20ac14948a58dd23b1a450c871111913f64b7898d09f9223668f8d29156629445fc8748865f15f419744fd954a22e427e483f8b4e1daa27ecee11d723b2c35b84fc9077282c54289f08d9311e436446e788220bba36dc6d7117225bc75c86e91d963b8c36d43258d6e3ae41d683250dcd19ee3f7867a8e531ca418848239dd215ea40dc3e50ef120561af8ee10add00ce01980fa90172fcc5ae46b192ee1ac237fc56f0dfd1f2e59b85c714991d7e75987ea8dff0e5437f439f9c7209d43cd898d06b238b41cf47598b062002146c419051916b655c815b0a3616b44968a76873f3acc71c8ec71c821acc4c68aa50dd211bc36d439987320e7c562446f9d8e3b8c765846e8e9f12cc41c46c98d920bba394c83b0ea51b6e1d686da8dff0d7c18646eb8d5239044b786b30dd51bbe72080ed16b904e6145883b02711bae372898d107d1b7e36a879b12de1b7a36dc6db06191b9e77082ef0db715ec1af46b59d721ad2364c57b08211aae3558ede864b0c9476846b7923e1b9a35ac91f1da11ace7238e5c8d53391436d45df9c8a39722d0c5a10d6d165635986b68b0b168435a457f8d661ad223ccf150ddd104e78a847888233c5435443ad9e2e1bba1cacf1708f10d7e78b86a8806b12cc01a43298a462b32179c35f156505ce4508ab08207040c0b941058196037c08240c7801a031a054c0a915650bae2088ab88527075c2ca4231890e08c20f4c1ef03d109d64528ab483af0c442bf401785e6005a09cc2eb16e504365db8a94810f166413a8087156a04343468293065204e43a78599164e19541f081d686530a4c3468655156a120409c8bbc8527134455941d7940a2ae434688b313e2038430f841903ae0f4422d89f90fde0ca445080df165909d64268a850ab21b045924139810e1794346810b0dfe2ae40ad851b01ae186c398873508262ee459488e10272092422d82538fde22320ebcab90d1a10644bb897913f2272c596832b08b61fbc450413788e21b5a085cab9082a0a4a043c68d156a2ae42598aaf140e09d43e581d71566146c0ad810b083225dc4bc85ad081a07ac59689cb010e1ef2085c10d14e62abc4628a070d921f2c146810b026e2eb20ebc253155d04de3ae88151329021e3f78ba3113e021c124805b03ad043608685450d190436346810d081e2ae2086c81d0b3204340bd83951572129c5028ab510361a341d685ad0526103416281370ebe25d43ac86f1130e22bc01a86eb166904de34686ff08861ca440e859914e61c3c0b485df04de04dc542820111e6187c2c288228dd7187c4e586eb130d1e462f28236821b2abc40e859914e61f2c364810d142a15644ca439589a22aca099c1330f2e1dba066c0cd10162394491414580ca2acc13b8ab9028a07ce559815b072905162098ab3157208dc0ad851b096605dc0f98144846f2ae437c8293045900d65598791006a018437f40a7814e08da481c623058d238602d88a10fde116a3aac06111411d3e2cc88e1063d14ce55d80ab0a0a222a005c00b0a6519c6338852a8b3b1d3c3aa859c91fb25dc26e47db8fb618da470c75b1811005e00b885881eb34dc07a8d3491af0094011880081db03ac0768a00820303f40808a009193006c00e880087571bac1d5468d95761d7c346459d94520742092cdd3179a167431b4115824a045443946939dae3b64066886913ba1a4a36fc98d1e2e1b7a463c735011d2306253840f04251cae39589f68bfb0bf42fe489d913a34a2236c41912ea11b23acc9750eb1) (q (ReplayFast.packedGroup 6 0x37f446b88c910b6040c42b864e82df38e435440dd827e05d205fc6d7117225bc192409d80622134423802b06fa02742a28b89109a211c287860f02b6108c270851b0f722e0437e8253113e05cc02d85ac813b143c55840318056151450289f080572ad4018894f103a00ac55c81b1157200ac1be8031013a02fc06e884d108e0eec30787e902f103760158ab906fa02fc1dd83fd00620274759894f103a388c5028c3b0afa342c49580d51ba6159c3b0849704a232fc1b9837106de0c4471c8baf06ea179c68982dd0a0e352c3618a5511162e1c774871905f6037402f85bd1cc63b1c328882f08e225945dc87a702de1d220d8c41912be22d42218be482f32e0403d87bc82df33442b940bf83620dcc0b787e9017e21344238ab9005600c44a7881d140a05e4774840f116a30a44a041799a160df4217816f006202fc30787e90aea06c41b981791a4234a4015849b1a96294455c8e391c46374c61d857d125603542db86c30d3616f4238894f0bce1204731809d1d66259476341b18c1e05bc3f48575017e21340188ab90056146c4a7881d140a1cb42ee876316aa2bc4125839b071e07f44698ad70c861efa0b7c0bf109a211c3078ab900560df4018809d129e20745028ab1028605bc20783a9116a110c1b8836f185206c20b7c0311c46374c61d857d1a1624ac06a837d085e16dc3618c4f10de334c2c08ab10fea1bb42de84710b8e00ac6a588bf0fba1b5c05f8de71bb637bc55c84b302862134423809d1dd205bc77487f50902398c28d8eb30b8e253c40e8e23140a374c39685dd0ec628045bb8e2d169226345c08ec711062a9458d86da83631bf4035416f8902398c7118dd31bb61fd46f3884d0b8e342c1b9837106de0e745dc80610362220c5e6839e817f0df40188ab9005602744a7881d140a09441b983750a0e295450289f0813b253c40e8975044e0d6c53088950baa2374485805d07760274423884d150a108c18581e7128229ec57887df0b1e0b2c5b3409d903a28141ba405d912a253c40e8a6111ba26dc4ba8a0500ba211c426830b11ce23ac3b18af1023a04541d7405d912a253c40e8a6112ea28141ba4031956a2ae42138031108e213402e881d06fa2ae4015851b08da0d942138031109a211c211860f0a0a2814287872d14de1bf443184c302e60184482405d8a1e2ac2018cab90056146c2368365067e28144f8402b956a02744a7881d15720df455980bf006205bc1b98baf06de0dc42d58a0500ba050c259839d17721eac13080610362125c32883b3005620bc16286cf040101766f38031013a12047318ec7156616ac4af85f50b8e374c61d857d1a1624ac06a837d085e16dc3618d1f1a521f9c307886f189e2ae405f894f103a388c5028ab119a223842ba86e3060a16f4545810108e21b5c02e83731c722ebc2f3879b131a0d6437281790ace125c65f851d1bb637bc0dd8de71ba6376c6f78e390b8e20747118d0b081e3acc1ba8aa50a0e1c0440282c30e8e15e41428b650f9506ee774839f16ee243c142405d95661f9c3078575113616ac4af85f5129e207450284f504a2141c4238a850bba2d543b186d900b906c64a7881d175e1f9c30785f50e0e16ac4af8a05108e2a1446586cf160222f41cd865304961d340bc850714d229b42f1820d041605042b2862d043627540fe815f12c22b1c28c864303761e940e5416f956616ac4af85f50fce183c4a7881d140a13d41288507108e213454285dd16aa2ed43b1816f117a01720bcc94f103a2ebc44d85ab0fce183c4238a8511961b3c5808b150ca6245c3a6405d8736194c125851511a607f447786310d0100c61be8ab91566027405f80310c420172018cdd3187615f4685892b01aa0cbc16e86c31a3e344c6948ab315621f946688de706fa2ae404e80bf129e388c2d585c712be00c45598ab1108e21344658ad28063159c3b08cbf0ae623cc2de8a8b020211c40bc8a0515ee162440e8497129e1d844af8ab107fa103c17c8165038e0dcc52d8baf10620dd4243850714d213cc28b81b114da289401882f9094a0ff41e28a0300be10e40f4839c83632ac450281e10362249a0f0c82f04960d1c0f083810401071e40e8a05064e085a0bccee90e32398c763825106e638e42f38eb30dbd01760a18a050b56257c0bc8af704a2165c1b8839d0f562ee402e41798b5617fc03283fd129e207417e8849150a00f454986cf02f201745d78597038d094640e8a0509ea141c10bc763042e2d520e3c82f16cd02fe3b48664813b2ae4213809d157e2acc423884d1701027655c837d156a103c1b2833f0a22145c11884270a0a129404e8427098e2aca04ecab10286027455882f907fa126431088e308722e7c05f827e813b2ac40bd860f0a462acc3b485b504ae08ac3f3818d0bd212f419a81c7038a094439189b1041a2ab409f809d0b7506a60d48be28bbb24342ee47b789ba1edc59184ba8a3b2bec32e88c4889b342c562825b03be2e5213fc27f1561071e0e38ab086b72254226427f895a019428e827f06b525ae00c8cbe92cb374c3ee85c70dbd0ace39d82b2922f05045414217929e2074502876110fa0e6c10b891711a5257e4a7897712f2091c37dca850df5071e0e3805b037522f6077811515590cd617c83350a4a22f2217c86f189e30ec6898139085d257665f81d71a16) (ReplayFast.packedGroup 6 0xe24284831d0459040e3b48ab303da0c54081431b95762252189cabb12ea13c45304311957622b44bd85ec860b0b9c1ec83cc85f712cc24e41fd9a162ac461d857d19a61ca46898c4f0dc607f217bcab1096620e433d857085970b9c503854f04460dda150c97514c22254015894f0a961ed45da881d1136219c42381710922237c484856885272abc3ec8972850b0b0436841278b3e049a13fc2a1038d073e0e78934827304e41974251808e262a02ec54500b9093e5588ab90eaa08da10bc2171119089e4ba8718842f30ec627886f0b15081e6698ab110de25520fec8650fea24fa0fdc2571575049636c847a805700ac09281eb1566183c0f687e70f7107a60f384a2824b00ac55d81ed12ea13c453040ed966e2e1407688810d3d00ae092802b0d1906560338172824b00ac55d819512ea1c640158abb032a25d45028175024a152c42384230c1e16c2092cab500562aec092819512ea28140ba87ff1701079e55786bf076904763f3860f000a047455680db123d04960158abb12ea04942788a60824b00ac0ca8abb1ba630ec2be8d0b125603545588cd30e520b743618d130d3616f46908d291566126c7318ee90ee61dc4542843f1bce2ae45578cbf1516352c3fa83bb0ae621c444184131bb61ebc0928b071c5e05bc04e898d06b238e472086c8829f053c06e41b192962aea0cac02b036206542638aba83972ad476b8869166e10841108546832b2ae455a802b03ce00ac0d88abb032a22b438841958056065455781b103d22acc55d80ab07fa12944ed87110002211c0e541e79576253c44a8189103a298421981e683d300ac0d881e18c1e1fa455d8a61112a25d444d836103f629ec53a88470de227ec47b88f5126610ea0d8c02b157606c43b4860f0fce1ee20d8cab5032a2abc5588ab302f606c41038ab883632ae4015868d1ba606545578ab10fea30ec65f831119a615cc6a588751bb615f42d28aa10b6e2e1c2e48d211566313c43782d9024a2f34685849b062638bc2c286c30b7a1fec0ad834f00562aec7638975140a253c530881d0e8606c475981e1112a1bca0f3ca050de60d843b888e9150a1c2c10041e195761dcc27e41cb87c60b1411941958962072a081cab5069e2ac4004823102f60be4253865f0ae206540e48193153a26c415f8103143e0fe40c241cb95622ad400c41c786c60bda0c4ca610b95049e34583f30e71040646b824e81ff28dc1cd40bf9172171a03dc5e106b500ae015860f0b322074539894f0bc2281403d895f132a1d8c360839b150a237c4d58589071d01ee2c781270311017647e8a050f9a017430b848b109a27bc39387bc80bb1f343ae8b0f0f820c6c30a897911da1c7c5bd402b80562ad2018c06d12ee06fa015ce39006200ac1be805d1ba630ec2be8d0b1256035419782dd0d86344c6688ab10b8e388c437893d113602cc2a28d4b1cc632fc774860f038e1fa45c385731bce01b426e85bd15163b1c5598d210a1e11c424d8d29020205e436a8eb314a21e6c627896f122a263471686eb070e03fa02ec03100560df42a281c700f62ae40188e23187615f4685892b1ba600ac6a5842501aa334c39482dd170e16f42388d1306fa28142a281c702ea3ba449e8e630a7615043fa85c7129e20746f38a8b03961b8c34c874912361e6c4c681e105fa211c5c08ab31106056c28d805d10820ffc7168eb31c8202fc0d8892300b60fe41a683c483c300c40158a050a8a071c4f8407b940a05d4307860b129e20741e7872b00da1fa442389f70f7a143c50d8a250f9201ec230867f0d1e18cc29e88d2839728140ba83bb156613745c041c7929e207420c895f157216ac2ea889703772f445594175909a27c2018cab5006225dc55c8505083225d4279851b15662e04065895e806300c455c406d879e2b4c26e8612806300ac5028545006201b44f840ff9ba62a9445283ad05de0d7c2bd8ee108de3b5c76c87f7065a20f45f9409d92321aca036cab3108e21345c04031987615f4685892b1ba600ac6a584250a8a281406a849b00622124423884d1cc6379c04e8eb300da0df43fa809d1d6600c46f388491cc621344238c3b0afa342c4958dd30056352c21285451dd214ec2a08a0501aa21bc307817503761b2c3f4872b016627dc5be87bd02f23b1c33f8cbf144a348429687d7189e10bc2ba8693151e0a4c2958b871142220c07f8a8b1bb6049458d87af1c5e38e437541bb86fa00ac2a0853b0062183c0ba87f51bce21344238d4b1a16374c66983bb085e1b8c3a48ddb1bde2ddc0dd8e2f16362e0444141bb806221247318dd306fa00ac423884d013a150429d860f02ea171c68583bb085e352c3fa8cd30dc61d246ed8de7187615f406a872905ba1bb45458def16ee1f6c5a4898d1d6624ac21285bd0f5e05bc4b7894f189e21bc24d85451dd22e046908ec7154a1ba41d682ef06be15ec770846f1dae3b643fb832d13be047421e8cbe80db2ac4668832f1a260b744fb8b7d1d8e1a6c50d8a251a4216f45458d2914a2376c3d78def00562df4690849b0a8a3ba46a5853b0a8214141be8d0b1ba630ec437860f0fd202cc0ba87bd02f232fc5bb82670f921f5c62787db00da0dfc40b816f0eb225bc7178b49131a2a9437483ad05de0d7c2bd8ee108de0e1c19641b18fee183c59b8b8504a622f20bac5051bf6))) (q (ReplayFast.packedGroup 6 0x2400b803d0076089c023408592c6305a032c02b001200f401d8ab5008e002401e8365002e131c5588ab9156a06d45578009005600f40a1836b0076229a023c3fd136500ee55a8017001200f4015803b0f0e143430d88b08077002400b84d909c22ad4272854500ca131c3268ab3099e00f455c802b07fa0b9c111803b155e0fdc0234065956a005c00484e509b2138455c802b1562021455880170ed20192042cab30c9a1ccc206855a80cb2ad4032803d15720024015836b002e139427184cf0a7615041ee83fd05ce11541e284bb01e62abc106814315be024200bc03d00120d9400b405f8e3a1b7200bc03d157200ac02f80170c32002428284f503da2d3c25d8ab1155e2ad41b58adf16d5017e02f8ba700be025c5588ab500ca2ae4259803d001200ac1b283dd10260ff41738455127212ec3348ab303da146c0ad889f174606dc042855a812f017c5578ab9156a0eec5598757007a002401587cd06ca0f741fe82e708aa1eea02fc009012e2d3c0848ab900122acc28d8a09156a00f4282802b06ca14ec2a083dd04460ff417388a90a66115420c82f300be02ac0e18409155d05164bc86d90f8d04260048097007a2ae40158ab5169e14141b285450a7615041ee83fd05ce115449c854d155e05141e28109157200ac55a82e707fa00f40048505169e0d941ee84550a9a24e45578145078a019c49b87250061042608484a0828b03cc204813f0421049628281eb018a1b1c1464097812e2abc5588009007a2ae401583650a7615041ee87d1156a12cc03283fd05ce1154199893903021ef407987a8812f2ae45588009028600f4282802b0a76150456f8ab50c4212cc03283fd05ce2dac1168333012e251a036c9250cf101ae7638ebb1d963b8c0cc86fe807b01ac0a68145024a183c0158ab500d62b4c3b282e70b5601b40048ab9140a2a1444d874b16fa00c4000869702fe05f401e414d955e183c49c414580d6049456987650b560c7a092c06b024a2ae45588009028601b455a802b0c4212044a14125955e183c49c40dd881e19ba036c00900d603742a285ab00da226c06e406d8ab201b206ec02b001201ac55c8481164e0374557860f1271037655a8ab100ca0ff417383c50c42050c187845c8153049412340a5912a25d453088f080eb128c03a406b956a02945598ab9005600241fe82e70a3607ac03540a5814a2abc0598ab0814b002401580a515be0512052c0a515662ae45d383ba814b2acc00480dd1572334461d832f107e342c689869b1a4234a424d8d4b14a2388c00583210c0611c40548eb30056171c7638de70446029413a8ee90dae05345598ab9078e0eea0a6ce631c720e7c36f8841070e2cdc0a6888282df1b7452d83a8829b15cc4a28cbe81532ae40048ab30a3607ac01582e701ba088c05280a9169624c45c4837881532ae40048ab30a360eec0f58a0900560374052822312ea2254173894f171206242fc83771216241c5128a1b06f502961118ab30a3607ac504825905ce103c25286dd08020ddc52d80a9014a0af434284ff050903765598ab9077603744884103912218643058843029a0e9459840e78fbe1f243de40dd95722acc1dd860f0012151415085b0807725d401d802a815700ac3e88967059501c66728ce703be158a01ccaaf08521f44159865280132aec0048a61112a26dc0388039155e281c2c9847280e32aec004889506c21bcc3b88773112a253c0c488e9122501ae504849280771f4449882ca80732ae455d8895019e2acc01c83bb156900e60048e230d1a2aec44a80cf187615f468580d50a5a2ac466987291a261a6c49583211a4234a4559849b040e2bec30184710c1e1fd42e389750de61dcc3b8831f1cc62ad46f382750dae352c54f88411c5a2d244c68359007232fc00c803a807321bc627868d157622540678ab3093634842e38e231a163b1c61d869d0d4a22e45cb81a1067638e43504009801200e455d88fd0e21011e5c482d280732aec004802b07ba2ae45588047156a188417380391562019455d897507762acc5408769034e27d422e817707aa1c4a01ccaaf01ce00e2023cab510de334c3718c4f0d1a342c5588c3b0afa1ca468980d505ba0024774892b00560d140358aaf197e08943fa86ed0642180c6a581b1050e2acc6908ddd093617243fd829916ee1f6c0b78de70d3a38bc04e81fb1cc626341ac80470d9101ae3078abb001225d43db40479c72390201cc1e70e2d002655a8039155e12c400440398012011c559802b157209fc4ed806b01561c7401c406b80120782029c561049100e60558038808f239455d4009956200245578018801300ac178868d156205ec55d897506261da4559834f1572276c13f87710ee607b425281030012037423a889514c21d0c18f806b00fe067c3a7823b0656011c03c822d00a6201a035cabb12ea2ae43b48ab313b6056c25285cd12d20bec49682c50492031c11682610846211c1f14009956205ec4ba8ab3069e276c118815b001209fc03881bd00d607240e280a70732008c19e82bf054a2984171852081bb2aec18987690d1a2ac4559802b157209fc1a7831b0c4e0bc40bd848912ea276c118860f02b600240f684a507ba09cc530874306c2037401182bf06522d5206ec501063a19cc06e845305ee108443083ea863b2acc12483f7018e) (q (ReplayFast.packedGroup 6 0xd601a8a4b0a0a0d941e8896300a5010602083b715662ae418380bf029d01062828ab303d6146c0548041042a0a0205fcab902862acc28d815b08fa07ac183823b08a60104430823700c20f12031cab303d62ae4558815b0a3608d40a1847d09660b9c0b9824f00c2016c03188070a020fe4195809d855a20b2042cab500120344017853b0a822ac455c80311566146c0ad847d03d6005c3078aaf0fa21ef43f78235020208fc25d8cbd187615f44378c4f027216943b58d4b170e07f46908cd31a1602ac24d8a9f03ae150c3018e631d8e00ac173809d15722acc28d815b03d615442fb84e1149629144fc8085014d02766f380a71d662d8471c83f9117606d43c6892312de23343728177038a05f4139402f956a342c00b8c4f187600c4559849b1a96334c690886f15622ae400480d1005e0c5465f8aaf0fea0994015822704f23acc28d857d027216943b58b8703fa02ac54f81d70a86180c0ad847d1cc63b1c1a289b31c720fe4491809d1bce05da04ec8bb02fa0272017c009157200c4559851b01a207ac497841700560f741b280bf156607ac558815b0a3604240318ab5029a018401740bf955e047455a409d813a263455281e1036a39044b786e5037a0c340e48edd017e1faa08ecab915662ac40ad851b049e018c3bc402f805e18e2084c2d1084e0bf421f40d18c2218a2054c2e711162ee412840a79566056c3f7825309520c1a029cab303d62ac428d83f7006a014c5228bb910a623e2029cab10dee12cc55981b9049a019c0294035956212cc55981eb02b6146c01a894117721fbc25480d100b6029a01acab109662acc0f58035049a1fbc39084f6812304e444e404d842206f417781c91d661aaa018c94b006100f655787fd0546092a01dc559015100c60158ab5009a2ae4004840f006200ec0488ab10eae174a01dc03b0e8a0dac14281f1021100ee3f3803b03da250201dc03b0c1e24e201dc02b156a0d1400b8091156200c4026803b1bce30ec627886f1a963344371803d0afa04e42d28d0b05ba2e1c5f685c71c7214dc36581b11c4609d43cd8e63131a0d643f3860f0aea2ae4004840f1d8e2abc65f86dd02de296c68f8327042e3acc5b08aa516ba1ba472088b90fd6253c40e82230bba0c34434827e8213017c557409180562ad40268ab90012103c018866e8077005c01d809081bb3b741034091809a00ac0188ab51572002455880dc80fb38e40da404d957201f40188285002e13443078ab50fce2ae4004803100fa00ac08e89b30442258c4108869084e07ac68f83fb1c72398c6a58c3b0afa21bc62781390b4a342c16e8b870a6e0d147638aaf197e0c0c08486030b8e379c5f681b10312005c6278c3b10de0c0c0488a9f009a085a0c4cb6111761e6c4c683590dca0714186835f03c23acc552411d884e07b42d7407d8c1e01f2054c8cb01510136004802b04b2013203ec9390c1e01f2082c0f101fa0884447895107a501f600b8ab5006201f4015822f1c72398c3f88575187615f44378c4f0272169465f81990606379c2e38e23068a16147638d4b09a22e1c084832102ba09d40c1879b01ea26341ac81050dca0714186835f03c23acc552410580560b9c00b886f189e2ae461d838710d22cdc5748221003a334207ac1d717b61e6c4c6835916c22d7472088b9172e1ba40e282a1061901f603e8959155d01f600b8cd30dc630ec4378c4f027215f42d28ab10fea062411785c71cc62ad4711802b068a16147638d4b1756183c5c381fd12720c843018cbf0512075c5ed81371c721e6c4c68359054a22e47208b5d1bce2d82018c0310a8a002201dc60f020a1abc41b803a80630abc0158ab5068a171c71c8d4b187615f400b886f189e04e42d280091756342c16e8b870a6e183c49c8cbf060604243018de717da06c41178e630a8214ec55780310a0a3b1c55c8ab119a60a243fa8b6111761e6c4c68359054a22e4720817d140a01340bb8d1f115210640ba88fd1701013655c84b300560b9c00b8d3501ea26bc44080f3023a0c1c12486f701b6016c026869100f909ce04e827285672a940f0403180121514711802b156a0d1461d857d002e21bc62781390b4a3b1c71c85c71a962eac3078d0b12720b7429b8aaf197e2e1c6f3830302ba04240c182750f3608bc731898d0d5a0a9445c8e4116ba2d8401882899562334c14442af8c1e00c644d8030854b2e5c37481c505de0a861af875f042108be2d5831f01be03a411742998f360a360e28273931a09cc17742898fea2ba201ecd0b007a24fa143ced7083e072a142c7e70c1e1f4442a87c284ff3b7440a4273954a07841af426585120a1c6ee8298824f1634093422787de099438642258cb614bc30042239dc60e52108cee31045081e771856e83f73b841ca41e19dc2208a0efcebb1d95075e6ee85c883933ba423341c59dd20eb20e1cee908f106f67748576836f2ffc35441b58c5e1aa20d8cbff0da9069e31786d483432ffc36b419f8c5e1b5a0ccc1d70b6d062655085b683030abc31b417d96ee38ba0bbc69d156900f601e882a829b07ac4824035806a2ac2084c95d155d031e1d58aba815725544704097881e0a32048c5f107450196568802a808f008c063403d82720e1201dc611129216bc31e87650a91005e0328ab3007a002455c801706ca1b1a00bc02b156a) (ReplayFast.packedGroup 6 0x25d4004881d14c20be428d840f14320d9452d8831056e29fc0a084ef073a1cd4013810500f62a62126c5d10739090655a801909622ac211dca490b6108d6004800d0026035c227422b8a46146c1b0402995660634014422788462aea111c50506ca148c5d084f91565009e0bf802683572ac43f286d3185603dc0d781ab0cce278c4c9422182fe03644074219890e28ca10bc69101f5069637b826302f606940d1c26302f6068c1b4420785d608b2010c01b0042008c1d841e5883207920c4cabb12ea06220dbc5f50736260209acabb0b9a127415f8ab8822b04542ec8135036d015655a8ed7170a107c2108055066108162fa83c91196048a0fec76f0bfa21ca0fdc03b01be07c6542812a83bf0dcc448877883b72acc074879c82571db409541d787ca06f20e7c1e311a5072617e82e70acd06f65c989bc830f17d40ed89bb11fd051e4bb814680c706a43b189e900c606440c3899283772acc2fa81bb09560fd20ddcab30bea12ac28a41b7825a21ca0dac94f113628140d08559085a17540dd41a1866e1ecc28388b50cea2acc29185f50da630ac601866a833f2acc28d8a08833309c4183418995762a04134416f9566126c6908d0b0a5e0354296816e82fb08ac2224087810e0022068c28b156233442fd80d082ef1f943dc416f85161a520b5c95707c2054e40e8374829b342c06a411781a6045a041c08307ad04e640e8b3b11b2267208ec94f111d046607880fd111d037655280dc821306c442281a681bb07ec3f580dd06be0bba017cb61005e2c845ae40a98c4600a2042c39b101101f645d807d01520212082ca3b15720a3c2aa810382a611aa080cab10e7e28da02cc11900960d0c02c40ff95621fc449480fe81cf388c3ee87f91c461e6c2ef86ef09cd03465ee80aa8183030455740cd817a1e82060c59107cd02fe11285a68157228c43886a70b5102a63cd85c6814f28144fb4091931a024204ec7ef02e5025e6908ab309361682048c359054902164b7898d002d018e25f8ab080a722ec0db896f0dca171c14c40318d1217aa017c8350431005e55286b7038607843734009805e00242a2802f001200c455c840f1566146c5d08009005e15140188ab9001200bc207802b156a19bc5588ab30a36005c0f586750a0e0e9c1b9816f0071005e00b8aaf005e09f455a40178012225401785451572103c00b802b11820bc45588ab514c21a5c52d87e90c1e25040b58773136e15d418f81050f6a092a026cde716c101064418b60805f010401787e90c1e1f343de40418062348461d801710de313c09c8d0b0eee15f42d2876b1566126c6038d4b14a200bc0598cbf102e075c2c283210c0601047598ec700562ad46f3834516c222ec0268e6300a60134731802b156a0d140188d211876005c4378c4f0272342c3bb857d0b4a1dac559849b180e352c528802f016632fc40b81d71bce2d8445d82e70b0a0c84301860f0fd22ae40208eb30aea3b1c2f982870b8e06844b786e5038a0bbc1af81e1154a263471c879a80a7388c2e38b5d026e2d244b7898d054a22e471c8e40809b00bc307804101ce040c0188ab3157217cc20c8718808300bc3f4860f128205ac3b98708806b2abc503803c805f00c4559800903d600d43f7802f0f9a183c3de4035957200240188ab30a362ac40ad8ba31876005c4378c4f027215f46a585430b4a1dac5c38d2119a61b8c04880410fea21c43018035005e1f3430780d11cc63b1c0158ab51bce0d140b98bed00b62e147598e39009a2ae45598ab102b605cc03084b30a3608d45d1805b0b5a1be413687bb012e1d6c542404d997e0b645b088bb036a25bc37281c505de0d7c0f08aa5131a1e6c2e34041805e1f3430780410fde1ef2020c02f156200c45598aaf157200240ad851b046a281c3e68293006a183c10284f308321eec22f89f10ef6073a01ac55d005f2ac401a87f5005e171c7118c3b0afa005c4378c4f02721694018876b1a962e1c0fe8d2119a6342c0558ab309362a7c0eb85430c06010418a8cbf04ca192c0cf8017189e30ec66980311a4221bc13280d11cc63b1c0158ab51bce0d140bb8e3916ba1a943cd86a106ae22e419d8359172e077c374804c808300240158035156200c45598ab90a36056c23e81eb046a2e8c254825915722ac40ad8ab509660b9c0b9830700b60cac1fc83fb013a140201ac02f0b8e388c61d857d002e21bc62781390b4a00c43b58d4b170e07f46908cd31a1602ac559849b153e075c2a186031562002455c851b02b611f40f5860f01a2398c7638aaf197a1f4401a80410a7615043de8eb301821fbc3f687e104a608d4066824102021c145ed859d026e09944b78b5d00a5010601a802f002e171c7118c3b0afa21bc62781390b4a00c43b58d4b170e07f46908cd31a1602ac559849b153e150c30180d11d8e010401540538dca2d24146404183ae398c55a8de7068a21fc09b8e3901e900d655787d1140e00bc0048031156607ac3078ab11572146c01584bb087e0c54530889510660aac17e80a7183e26dc4b185f708e601cc2c381d3084500be55a800900622acc0f58505010a0fdc068802f0a8214ec0158ab11572042c1738063008200ac06882e700622acc0048ab1021607ac282808507ee00bc2a0853b07ba183c55c815b0a361384147840d13f20b1401a83b7017d)))) (q (q (ReplayFast.packedGroup 6 0x2e1c190815d030625bc6f38345155e32f4503828b0eee294413a80f50f362634552816d1db20e1c4ef845911062f7466981c9085200f41d9819880672ae40048087156607ac55a8d4b1bce070c28d82530a063acc1588e2302b60ffc763849b1a42171c71c8d0b0066099c13181ff197a227c46788c30fde09e462780d5051605bc0be87770306294413a879b063207547318305131a248c0bb403395662ad42068ab90a3607ac0ad83ff04a60024128803305be09dc0cf8733119e20341018059038a0e42019cab303d62ae40048273156a01e42fb84430a36094c206837113f20b1425983e5035a075c1a88073120224245578a070bee2acc0ad81eb0c1e1f440fe82030a020854001804b006a00ca0fec89f0fde1a04538863b0869075631187bc838b07541f640799572002455981eb04e6110c28d8253156a10341b889f9058a141c15880790a02000c0d681d706a226dc21b824a838719bc55a41a580120fa410c408d8012035c046402b83fa00aa094caaf0036069203ec129038a070a029c93b10a1003603e800d00a508161028ab2835b06b4004416b87ca05aa0d1c1a3155d077e0ef897e823303ac08c41db81be076a084c109156909ee28d87431575086629c8218804f0bfc013426985520022128c1eb001a144a122c36d001a1c0a017c02f156907de3988008836b0dcc1a440839446049c26584df010505f616e8537048901461338050824f05f4224410182020dbc1df80c70de5040609383650201049e08080e5877a1f9c0638069024e039430d81b50f79034665e80d083df07d40f0c6e517b607143cd82ef131a0acc17441b78b560e0a0dac7d1155d01ee19d800300f506267638ab91c463acc55286e9038a0bbc17481e104223b5c76c87f70fd61164405813081cb2ae400487350286036437c87e70c362e0c40e8ab101a61f9c30d81b5156203942ba86530a0e209a0bbcaa502db1b940e281e102530ba4177412782020dbc00481ef0e6904060c480c786e60d22050c5f51572129430782f100e60b1405080d30766121416340a1818e17d403982c506e607dc0508aaf00322ac43f987fd15720594252860f02da1f941f282f1020209ec40186d3052a12bc1a0835d07fa0fec04c843b025214c43de4101818e2ae417885f506e602845578019156207dc3f98073058a129430787e50136092c0938a02818f028406383bf155e0064558861b02ed031e15080a1155e006455887e510ee27a449481d7020206da050c899018e0284128837100be2ae2128c41904a209a2063c62715620bc41f28481152e17d414982b704da035c11a81d70956031a15bc2f109121c744188ab8852722641b78293056d0bce6698ab1010e1332175ccd31562021c68582d685d31044006835e836f06dc55d40dd801a0372171ca8115750246006809081eb003407a4125801a0492035c00d00d5071600681c482f300340bc42d992962aea16ac00d0f950b4e21f8aba82d300340b442d1801a2162165c00d11150af64ba8aba85770ba455d42b789da2aea158c00d0e1d0abe3848aba855b003427a42ab912a2aea152caa715750a8e2238aba84af095c55d40c5801a03120b2c00d02c90a8644a8aba85330034213429394c22aea146c00d0c090a2600685f2850f00343a2428594c22aea140c00d14a909fe00688a884fb0fc455d4273801a0e9a135c00d0575099600684f284a7003433a425195022aea127c8ad157509063b98aba847725d455d422194c62aea0bfc00d08a1055600683b8829f1dc455d41158a462c4c2fa814f1206019c03982c50229053e58985f50fce1de41e980730c360b1416d806708622ae208ac4311571032620e8154814b2d74098400d801a2acc3b48a810149003655c8ab5022a2ac40bf800d00b6088455781730fde08ea006c17f001a00244ba8a0502ea03243e988470846302a064c115029e03245574221801a282c25b8c0b149205d4211417f84ce04540a787d1155d03260068a0b096e0454558815b156a12cc44a851b03d625d4530881d02ea05fc211830b0562272c3dc86fd04a6206435d80c8829f2ad455884b30a3608840f580090bca0cdc4ba8a61140a2074537885d13a6053c40e8a61112a000c1cd8808829f1aec0a78249057e112c2698bc90df108ee00687e30f81045611d800d0bf212d444a851b044207ac55a8009066e0ba45308a0511fa0b5440e8bb502ea2a9c0a0842304ce217445782b1155e274c12081150012134c1e5826b0bb509060818003010908ee370823a8443021c4278ab080df026403780fa835b05543c8417f95021da44424139918e08b2081cab914760a3c0818448826338e42e38b44822b00344248abe81db274455940a594c225d4442400d801a0294559407b81da1a82014c623005100360068ab880231f943dc400d83d6090455789db0a8a103c28d8ab50012120417c889504822abc03d800d162613ec4ba881d14c229fc19b8bb5140a050400880010582042c246855515620e243f48aa7022a225430d8b8f08b6291454c8c12822b1de43ea85db02721e0c54c401185f202c439a822d0cae023c1cd80030209003617c85b312ea207453084a5001a004406c822102fe17943cf813101621f5419588311562195c59d8829142e1fa419b839b035a057c4f5811480f709045578ab50a8a) (q (ReplayFast.packedGroup 6 0x10c414a802d031619dc4ad89e9032228e2057c1110a8a002455a8025014a2aa455882f907ca03644de87e900460d740028ab9094a0afc14a8162814b002455a8019155e179405281eb019205a455c40a580122ad400c8aaf0bca0be40888545022602bc55987e712c60294033840a814b352c0438d0b015e313c29780d5156a006465f828b02fa008c00f8b8505f212b40888de70b8e235c05c8019197e313c14580871a16347c3bb8d4b0a5e035416e8b87014a103c55c40a587f20fec00c8aaf034a3acc2a28e39093e12b417c8e631a9619bc23f8dd309062a2c12d819914a225bc3fc88bb0f36263435b80a4822716cc1ce814315710296731800915723b1c0a185cf01ba22dc05241118c4618a207ac8fd0ee903ce089811081df106c256801904262aba074c2670cc5038617680e081c7141414f40e18df20a7202cc5c7026d006e00d8aaf00b226840b9823b09e1016602c8ab88183002427485bd11861d4c7318aa9189e2f74055802080b30164559801b12b22aba02cc60f00362abc0f5823d00b21f443de40598fd2016455840bf81de2abc060814904ce21b203cc1e7036d01be55781e91271011640e8a0505c216ac4c288470075006e00d897f008a002413186f3001202640f683bf156608f411d84b8808b25fc04388ab1346166455884050d0d00865f6819c803708bc0378d4b15720024685888104c6008458885030a0a01e4069861b01ae07dc0808c4f0a5e03542bf8ab50b56006c29780d50e6e0b7468f81ad0cb5006e5c38321017e006c0048263013208f40d684b91562226c2ac401b9a3e1ddc6f384811a9622045288d0b189e14bc06a8e231d66398c7638e390b8e2fb413a879b131a2a940228009013212047318ec71c72171c00d83450d96060c4b7816d05ce16ac3f38ab900123b5c76c87f7166e277c55688210b36019c4b18b130ab20f142a080f3097101160be8dd3008902fe00480d3189e2ae432d82250516050c6698cbf0e6a226c000803a80f300842828b110a0e01bc2fa87e70b5601e455a800904c602642fa804f07ca045c0fe82e7042e2c9c4de89c280f3253c40e8a050012098c04c82710046006c4af8a6f176a1ecc25c885d04aa101c1e08a850c8a073a022c18312de01067118e3914a2246c11c402180120264234826300de2ae4502881d00422c9c02285ab13de12d402080e112e101065c0804109160f0c1db8735156a0b042d140418fce01040fe8ab480eb1f4439e404580de211c4268b808043008455c879905590086004809908d201bc1ce8261004223f4465402191fa00241318021156a0264234839d0bca01bc0da8261156201142fa8074808b002407180e9028a03d40a0804480df0024559806f045e098c010406f8a0e2acc55c801b00120264131823d03d601bc11780c71126225c502881d09722a6420c89790ab204f44cb89cb150a2f2c1308ac9096a1c542758ab5058204e2037c5071566002404c8263047a07ac282821915662ae440e8e2303d608f400482630132146c02783e5022e083c0378ab9090207dc00480d70c36313c5598eb31a96398c7638e390b8e09c455a8de7035a2ac4668865b0fd206c405f883f0cfe342c0be8b870b3e05dc0c1886900f101be0378741129e183c55884b911aa080c0a385b084731fe43cd898d031108be04381b11561086640e8741129e12e446a85d512bd083e320863511a902467638090811b0e74046822c840702640378217071a2ac20ffc7e7171507f6173800907ca013c10b822f01b60f420eecb6b0bca2d3c558402183d6008208bc009009e098c1f2811680f309d403c41d780121f1403841d58b8e2eea0ccce390331070e65e88c3155e070c3a94171955e212c3e88bad02e218920e4c2270de507160db82a6838719642ce414b85b6136c08085b280e314141aa406990c203cc12e820d027e2dc2032c8d711920c8a020c60f00ca1ef2006c89b155e00242018069155e28146f388fd1d660024201809f0a0a32fc4618d0b01aa098c4b8824705fa212455c8ec71cc60d941f08d4b0856313c1458bdd05ba05f45c381c303da1d9410782ad156605dc11e8239047e150429d828917da090c20a848f07f238e4491807100820032034c26d01c623f428280090fd2187455c836507c21eac45781bf03da052c559807705121c6420a879500d1070e3f4894083632ca430f861d11fa29cc2ac8bc51659069e55985f509561f940ed8073071e0774102415982b22daa07ac0f51565029671180a4830316f42dc87f90302069c03c419f955e05ec2598143034a09fc2f284810a8a0be4559839d0b6605fc13584f907f20fec288891d0fce23ec391860f05b506763fc800c8017021c66884d1001506660d885c682ef2acc690887a80f325bc03c417385a6053c1208a8482df2fcc2e384c480ef106403b415995720b0441640f58fca0b92062cab515622ae400485e5010e141404f840300b603143f388cb1281031655981eb021608dc0b9820d0e6a08541644069891e258c0344079938e05b203bc0c5157101a63de863f0d0101663f787e7113d00f655c851b02b224b201acaaf04c604f40ce4033801200cc0698ab303d62ae4139803300d22ad46a5815b0a360a3c0e182b11c463b1c0d680771566021c7598e390b8e342c627852f01aa14b4690849b0b2a) (ReplayFast.packedGroup 6 0x1fa4008860f0ae9004655c8005140a001c40e82810a0e103c2a281eb0886018c3294007800a07ac0144005957200145588007162200242078ab50032067a003cab51bce00145588019155e12b42a2849f05f200ac23f8483010e3acc2408e630012171c0148e231c72352c17980111ba6109417582a70a162e1c2de818312de342c68f8777034a17943fa8cbf19a62a2c48d879b131a001c00c8aaf02862ae2003c025073a313c2d9817f17ba0fec1fc84ff0a5602ac226802f02621ad445280068057103c55c40298a8a00241438ab5083a106c24088b6802300145588ab505e21514004801901de2abc01a8735090217941d040059566001455c840f0a8a148c1358ab5005207b401e802b018e1d9c38085070fca2a1c53c810100221d9428180390a8a05941b78371018e0be420780090902296c02f881d14ca256c50b8483150a00b450d89e902d6054c0568ad50ad500b650b80c70cce135c0d481210ca500a65698ab280232acc002878f0c1e004455940079d8e2a9471c8e410b8e04c416a80dd00f601aa002cab9156a2acc2fa81db005a00143ab80370bde1dfc3be878117ce1ac44e54005805a0dbc1b880c703b62acc2fa8ab505f212942a2840f005600f43f28009000a07b43b38029006e00fc4ab805704c61c74542895b090620743b0887d00a600241f483db081e151451289e902d606842838a6d14d20e6c132839310be001c05d405380a6062c5f081a080af00b455a80090a8a2acc00281ed00521d9c0ed8aaf03e220440db405390fa20141cd816704960e4c46d850704e2178c04080a2807f2ad401680090a8a2acc00281ed005200dc0b28767007a04041b78371018e0be40c3890d1212241c4858053121a151455a82f9137a076c55985f5081e00f43f2800909021c74532810d015a2a144ad81a70a4a20740d0800703c60e6c4a6803e80a72abc3fe80ff155e286c5128a2d029100fe2cf810700d900de207854500a500a608083e5037a0282002c02d156a15142078009005202241f28957000a00dc0ed8ab30bea00fc33689cb03a601ca01fcab30fca1ee201bc0530ea1001601485b502be2acc2fa85ef031a00b40638ab5094a103c17c87e5000a00241cd8123092a0e4c33682c500ae00dc07480831052095412484cb09be00fa044c2f9001215b408640298b6a057c0c68ab3005a040406381db0bea2ad417c84a50a8a103c01e87e5001202240168ab5081e151401481db1566211c35c402980a62ad4002800907ca00b4063802907d2255c2a28ab302020be453285b502be17d42f7818d03b6129420787e501361d441cd849507260b1402b80370106049c41482490186132c26f809904be217a04dc18d156617d43f988ff0246078c40883c88113061c4de839b00e60f2408387850f2e167c0e985530b7e0e5c26f80a10265014e50b8a0b12b6296c557402d83b62acc2fa8ab505f2151401e87e500122c4c039802d15662ad42a2840f00121d9c29f8053016e1202029cab30bea2ad417c80090a8a2c4c03981db007a1f940d384ab03760e3c0e681d311fe06ac1cd809b0152167c083861b072e05ac3bc402d805a2ad4004856d016d00b6255838f040a048c01480ed039a074c2cf81070f0a1e5c30d8397103621e2015cab505f22acc3f2854500120d9413485f5162612ac015859f005a076c1c7812303da0a6455c403d807a103c55c403d95662ad42fa800900322abc2f2848105f21f942a28301142e00f400c8aaf090200940a18ab8807b2ae40a1839d04d62c4c29184ab034e076c1c782050002211c4128b6b064e05aa016c5451322088a015c7e50012157c0118792804b002412680b68047186c577814a800b00242a28ab505f200b405c837106de001440e83fd01a6014c55a83fd05f22ae425282bf140a022419c823300ce0d2c05e887d105a27ac0ab4005805a02e440e80a5156200143f4803d140a008c05c8365018e0014064402381a200b450280a5007a258c05c8365103a0dbc55a82f90046009400f85451572103c25282bf0d9a0ce405e8555105a2acc0af80e500561702068c24b12c60d941b78ab505f2008c012801f0a8a2ae420784a5057e1b3419c8089017a019c2aa818b156627ac072805310f900ae096802a819303ac078811c807b02e41b28655007a2ae2057c0d1155d00f655a80a515621fa440e82f9081e129415f8a05007a146c45a8023003e2ac42aa8829020a02f40af899d052a27a426b403d956a0be420780a51562129405c8a05057e207455980af017a00f419c40af95622acc2fa87e9018e007c0028009089220b429184df0996057c0d387f311fe03dc05785d704960ad461581af0f46267c3338a6d124902be55887e9015d02e6088854500122ad417c80a5156200142d980b712c61fa455c840f094a0afc135881d0a46146c0ed8ab30bea12ac1c787f3007a20b4093815f0a7e06ac12580af820e170201ec2bf0fd2258c05e8295081500b655c802d0a8a044411a800907ca2ad43bc80d90a4e09ac012802306ba2aa417c851b022a2aca016cab502220024554802500460d7417c80a5156200b41ce867d1572129415f803d052a147c559860f058d00b61b78ab50222151411a802d00be2ae2016c0a515622abc05786c50e762ae455a8ab10fd20b3c012802306ba0be42a2840f057e))) (q (ReplayFast.packedGroup 6 0x1455a800700120b9c3f3802f0c3627bc55c84b502861cd42e782c106120614148806705b500de0c2802d099201a201ac02f0c362ac42d889490eca1d9c542800500122ac43248a050c1a25c2018c02f0c3624e2015c8fd005500be0048ab5000e12042e38e391c462aa4627852f004a342c06a800b1cc6352c01780310a5a2e1c1908eb3006a379c0ae818312de00dc0128ab915663acc6a5800509022ad400480071552313c2978d0b01aa14b45c3851b1d8e0b9c1f28b2707a20fe429d85411cc6056c23e892302da2a944c681d504ea05dc11280b319a500de0598ab0806b00bc0188ab3156a001c173800907ca120459383d112c62ae45548aaf197e013c13180350bca050c0858237011a024c2fb860f042e0ebc340843b00ce027201ac0251d6600142408e630b8e388c71c8d4b156a00240038aa9189e14bc68580d50a5a2e1c0058321051605dc301818312de3b1c6688bdd1bce09d45f681d5007e26344418b61031100c60028ab5000e0b9c00483e509022c9c1e8896315722aa42fa8959155e098c0fe80310012024c5578263000e013c0028ab5003612cc2f2814301c208b42e783170612066c09f824900b60a42018cab1095623f45c0402f956a0024003848107ca2aa43bc8c4f0a5e009468580d51a962ae401882dd170e00d40028481156a002400383e50ef22ae401881df155200946858c4f0036352c0bb803700122ad400382e709022aa40128d0b1a960f943bc8ab9006205dc2fa87e703be26f40178aaf129e102c4e184370cb2047c31a874c806f2ac466880af0b5600dc55888fd03f500de65f8bdd0156253c08c8528806b379c2408ab50012001c55485c71c72388c627852f004a342c06a800b1cc6352c166860317da09d40c181d5131a0d647598007156a00241f281df0b8e38e4711803701fa0322017c36f06e22ad4017800880630dbc1b88481156a00240038aa9189e196c1458cbd005f050c1ef4025800a021c0d88ab0800f379c0178007004900a655a848100120b4400788b6804b2abc40e8078800f001c558802506ca00c455a80051572006c01480350002105417a829b018a092201ac005103a001c01780351562021c68580250a0a00e455c8143156a042c01d40399a3e1ddc55c800904c62ad42f28143013e00c450284811a962dac39a808d045a082c2fb826d028215644ca886b0aca075c0538a6d0072294401e821d00060b0c23b821b0452171201ecb53025e0a5c17e80db0b8500e60128005140a2ae40038ab1103a00c40048ab50bca050c116826d0ab2021c04f82630a0a2dac1058141132a234404685f7041a1cd4759801b005220041f08d4b05d6342c017803505ba2e1c0be8e391d8e374c2408e63007200f401080eb01fa1eb45c2860900921a8c07d40298012021c1318ab50bca027c2828ab909660544071820902b100966a5800705d62ac40438d0b103a00bc01a82dd170e3acc711802f0062001c55880871a16352c6e982f3084a171c71c881d0902398c2de8a8b030625bc01b80f10f9e00a452880350eee347c07e8ab1103a2ae455a810b01920094449838f0a0e01bc137803b810e07ac55a80090bca0b2c0468093043e083201ac1c5054e1d9403a402f800e2ac40438d0b1a96374c179842505d6334c00285c71c722ae455a84811cc6006c5598d210a5a2e1c75985bd151600bc6a58dd3000e0bcc2128ab1010e0bac2968b870b7a001455c8ab31d6607ac0ad851b07fe126c6908d0b19a6171c71c8ec7156a1204731801b00120d9428282990512150429d8417012a313c1128177006a12cc76b8b851246108402d8952806b00840c088d700ca2a7c0e88670805f388c0c1896f005e1ddc0e182250776313a018c0cb0075001e00380cb0075001e0028ab9000e146c559852311fa06fc30e81db048d00be71180050b8e38e46e98ab50902398c6a58eb30082197401b40079a96374c017800b084a00d45c385bd1d66001a005c57f0016342a003c007006100de0028ec7156a1204731801b148e07ba003c007000a23f462780b31a9632fc14581b11a1600dc0bb4007800a23f405987e9155e226c003403f800a1204731801b0b060e1c40081e0807b00142408e631c72374c01c8ec70036291c01e40319bce352c01a8b87000a120473185c71c72374c545810912de00e4014836500120f845028ec715722ad42828b4f04ca10640fb81e5023614d421583d112c61fa430787b10062072c01eca01004100a66e987f91c723b1c2408e631c46039c49080051d8e2ad42408e6302da00a476b8ed90fee1fac41e816e8077253c06f86fa8073001471c8ec71ba62ad42408e63003603c43fb81f5004100d60178ab90a5a00d416e850b1a1607ac02e82990ca900d63f2860f00861ef2015c1fb005602d2017cab9156a1204004894f005e00d402e814c805f00bc32a8d0b01aa0b5c461852f19a232f465f8c4f02861e2402281f2806f226c5c04035918602cc65f402f956a12040048365048a2ef4397826a805b112403f80cd067100ae30f861d007500a6374821100f900964a785dc802300142408e630121001e3078178800b00142a28ab9081e146c003826b06e200440d68ab480232abc00c8ab4800f001455c840f000e151455881eb0502110c28380390022120455c800513b6009455a40119562) (q (ReplayFast.packedGroup 6 0x640038aaf0046016c0294007805200140048015010e126c68584ad0032352c65f801d103a004c4618d2101aa025c39b8b87064200ac0168023189e2ae4003815b02ee180c00580090032207400e801f004204a2005c00d0086002c01c82bf0a461aec220400d809e001471c85c71c46060c759896f1572008c00e84891ba600344c6802116aa08ac00b402b800a0024009801d0bca008c55c89db0056148c01080388057001455c815b008e081a014ca050042007401d8011004a2a144f84015802a008400e803b004a004402540158086005401d801c802b002404385e503da00040148ab9001200141b1801505f2098c4d381c70536281440f83231546141c537402980ba0024002808704c617940f6819700220094118817b095a0be41f0802f00ba002400280870bca000413181ed032e027c01e8029046212b417c83e1005601841c5822d0e6a02c4260848f011e0fe412488fb00b2014402b8ab90a46118c0ad828307fe2b12017c9cb005e00dc030838b0982123c2c483f911f606e40338a8502c100de004802f0022272c01b838d0c7e00fa000c05d000a002401b82f9013e0f84131834f009201040008061071608b439a848f0dea085c30789630f1501060048011139600bc1c6863f007d00de004805d09aa0d9c1b18040805b00b401b40418012018409d4037804600c40088025009500b617c8023006200940088ab900aa008400e8065008200dc29181ed094a0ff401682c511360802016c0f3111200b201ac023006200940088a85003a008401a406580ba002417c8475152e2a1401a4061800a0182031c0090c8e18ac3de406193b62ae202ac8870009013e02e8e62802f001408184651d662e147638016806b0024502816a800b2acc00282d8802700a402a801d009e00d4009405f800a072202ec00504ad016e002817280b300141424057800a04d202ac00505c5014e00286f2802f001400b4051800a0c42027c0050579013600282ba809700141574045800a0aaa021c00512ea2aea020c005019d00fe00282a4807b0014151403b800a13c201cc0050bd900de0028360806b00141504033800a09f2018c0050de500be0028226805700141274029800a0efa012c0050481008e002897e8043001411d401d800a268200dc0050441004e0028606802300140a7400f800a22aa006ce230fba0752005caaf0dee068a003c65b12d60a2a002c00f000e002c2408ab505ce004455b896315720dac0048025013e14141b28aa907ca00345b5808d0bee004c00289591565004e557804f04c6183c10681fd042e2acc21d8683042a0652002c00b000e2ad455c836b001a2dac503801d0046003c046821f000a2ae4003800b09022ad41b58025001e0034282836516d601dc7638eb3024a352c68580091552313c29780d5003a013c65e828b05ba2e1c0be801b00962e14116826d1c72379c1a28e6302ee00843e88012804700940058505000e00245e982b500a100760058007156a2ae41b58025001e003404685f716d612041738011156e258c004809f0a0a0d9455483e5003a098c307820d00e207f410b80b3031e064c55986831562019c25981c0803b001c008800b0fa2001455a8ab906d60094007800d045a09b45b5848105ce2adc1fc8e39005214ec2a08de70012027c28283651552313c2978d0b01aa0d147318d4b197a0a2c16e817d170e007400287d1175a1d944a4861f01e90076559817700ee049475980131d8e022c0104013940e212c0d98456801b002c0038ab515720dac004800d03da077455787d117590036004800704c22ad4005800509020b9c0088ab707f2009455c836b005214ec2a08505002610640068a070fa22b3c29a801d0046018401580b3001900ae50388670c4a155c35f88fd01ea2acc4e58a2b02b61ef40ec86bc8047352c0128d0b000a120455a8009000e2aa4627852f01aa2ae4006801d197a0a2c16e8b870026106456787d1140e3acc00d80551c72379c1a28ab119a21fa42fd8ec70f7a030430e8171107500762f280b3156100360058025156a00240028aaf0bca2ac4668800c8027001c0058481156a0b9c0088ab712c62ae4004809f0a0a0d9413f81551566148c2fa80730026098400287d1175a1d9c46581d30e35004e557826303f9003e0058025157200242828013001e100c1658aaf12b22aca008c00b004a001c55a8ab906d600a4282800500120b9c00d861b01b2035c1db873516d60b2c2018ab3155e1534071830700562ac2005c0051c46352c0128481156a00240038aa9189e14bc68580d5004614b45c3801d0062196c0bb803300160c843018cd1005e186c3f487bd1d8e348475983451cc638e42e3818312de07544c68011154a04c40b68b5d0fa215d40268cbf17ba22ca019cde704e900c6017801d157207dc55a800900462acc06b81ad01662aba00ec02f00620edc75980050902398c6a58025156a00240038aa9189e14bc68580d5004614b45c3800b0642334c11281770c06379c711827500b225bc55882e7003607544c68ab91d8e00745528b8502d900c60038023156200bc55c81f70065008e017802303da07fa011c031155e00d401c8035155e00bc003802504b200142408ab500121f9c30d82e700362ae40fb828d0966050c39a800105822e44465810f00460b6c2a080368073) (ReplayFast.packedGroup 3 0x55a8001103a0074010800500061ecc0118084800300240038ab10fd2000400384b115610006557800101b2003407c4001800a001c55887e90016009c0008940801b002c0028001155d002e0108a0511fa05d4011805e800b00140118031004a00440254005800a002402e80210016001c558800f04c628140068ab90fd200740118033103a0134018827b028204140f682b908ea00d43bc8353129e008c03188d4801f001c55884b1155d00360048005000e00840058ab1140a08f404c8271008a007401987b3009a00c40a081ed004a004454c80bf150a2abc125812b03f21982005c00f003600ea003c007155e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400086000a0600008000400a000000000000010084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400086000a0600008000400a000000000000010084000000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400086000a0600008000400a000000000000010084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 100, 157, 159, 170, 187, 205, 206, 213, 215, 229, 230, 235, 250] 0x400086000a0600008000400a000000000000010084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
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
    exact (j9.mp hpred)
