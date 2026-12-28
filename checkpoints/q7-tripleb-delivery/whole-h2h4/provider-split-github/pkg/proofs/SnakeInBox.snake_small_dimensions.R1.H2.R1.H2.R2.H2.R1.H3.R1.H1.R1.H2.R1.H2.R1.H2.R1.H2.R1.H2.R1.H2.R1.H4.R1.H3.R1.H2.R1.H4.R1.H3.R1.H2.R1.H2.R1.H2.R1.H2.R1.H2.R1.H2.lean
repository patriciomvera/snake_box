import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x161ebc296)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x101153) (leaf 0x7))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x18bf102ae)) (leaf 0x1e62d459893)) (.fork (leaf 0x1be17c2d81f) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3746d89d)) (.fork (leaf 0x12223c46889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d479875)) (.fork (leaf 0x1822844f891) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x172ede2a0)) (leaf 0x1de2fc5788f)) (.fork (leaf 0x1b616c2984b) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18628c41803) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b43584d) (leaf 0x121812))) (.fork (.fork (leaf 0x103145) (leaf 0x2023c4768d1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xda1a432845) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21d42a835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 50 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(bitC h 40 0 0 (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 62 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 55 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x168eca29a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x12222408809))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2844e895) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea2e45a835)) (.fork (leaf 0xe619431843) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1141df)) (.fork (leaf 0x1a62cc49883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba334658c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e6f52a6)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xba16c2681d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2744688b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ca354648c5)) (.fork (leaf 0x10216d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1be27c4781f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1822e45a899)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1722644a889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x104177) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x110a1f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 52 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x164ec2582)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x1aa1642a845) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea35462895)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21a433829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2bd)) (leaf 0x1e62ec59893)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x104139) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a228448889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b63346588b)) (.fork (leaf 0xee1cc29833) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1776e75cc)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c23646a899)) (.fork (leaf 0x13623445883) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c632c61883)) (.fork (leaf 0xe21b43284d) (leaf 0x122894))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63d479873)) (.fork (leaf 0x1be2844f88f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xda19422825) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da39462865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e234466851)) (.fork (leaf 0xf21dc33837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22a453889) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 51 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(start h 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 56 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x16ced229c)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xf61742d84b) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x2022043c841) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61b43582b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x16e2cc53897)) (.fork (leaf 0x1c61cc33863) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x19a3144684d)) (.fork (leaf 0xf21d439835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1857032aa)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x10c15d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13e2444788b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1131c7)) (.fork (leaf 0xde1ac3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1762cc5583b)) (.fork (leaf 0xee19c31847) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17627c4e89b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e43a869) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 53 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14c868)) (leaf 0x17a2c4568a5)) (.fork (leaf 0x1aa15429845) (leaf 0x6704e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3646a855)) (.fork (leaf 0xf61cc3583b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219c32849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x10613f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2b5)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1021842f821) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba3546689d)) (.fork (leaf 0x14224446889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1d439853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844f821) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1518f2)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15226444809) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x19631c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0xce595242))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ca1d434865) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1a233464851)) (.fork (leaf 0xea1942a835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e2bc53827) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14e86c)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1b617c2e85b) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be3646b897)) (.fork (leaf 0x2022043f841) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2e45b8b3)) (.fork (leaf 0xd619c31843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16a2744a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba3346584d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x112a23)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x181efc2a8)) (leaf 0x1622bc48831)) (.fork (leaf 0xba1542681d) (leaf 0x20230440841))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ae31c61847)) (.fork (leaf 0xe21bc3382f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xee1bc34867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021e43b875) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e2b45582b) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 59 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x165ec4586)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021f43d86d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21e434867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xce19431823) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13625449883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e61ec39833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x10e1f5)) (.fork (leaf 0x16629451883) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17aeee2a4)) (leaf 0x1622bc56891)) (.fork (leaf 0xba16c2a84d) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1be3746d85b)) (.fork (leaf 0x13a2444688b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be27c4d897) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1722dc54839)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1722c454889) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(prev h 51 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 57 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x16fed829e)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1b617c2d853) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x14622c41803) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d61ec3582b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1ba2744681d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ca1d432863) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1aa2744a815) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc32835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1887092ac)) (leaf 0x1762d4598a3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e23c4580f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1762744d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12c828))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f460881)) (.fork (leaf 0x1762bc5588b) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 54 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 61 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1626bd296)) (leaf 0x17a2c4568ab)) (.fork (leaf 0x1aa1642a853) (leaf 0x4e01c))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1b235462855)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe21a433865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18ff1862e)) (leaf 0x1762dc59893)) (.fork (leaf 0x1be17c2781f) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1c23746689d)) (.fork (leaf 0x16224447889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d234464889)) (.fork (leaf 0x1021c434851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c48821) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x173ee02a0)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235c6a899)) (.fork (leaf 0x15224444809) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a631461883)) (.fork (leaf 0xfa1b435865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x107145) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ae2644b893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d432835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 50 7 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 63 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 55 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1696cb29a)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xbe1742d853) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b235c69897)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432849) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1422744a81d) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea2d452835)) (.fork (leaf 0x1c619431843) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023846c8d1)) (.fork (leaf 0x13a2644a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12789e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1548f8)) (leaf 0x1822c457891)) (.fork (leaf 0xfa1742d81d) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15a2744888d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1aa33462845)) (.fork (leaf 0xe21bc3584f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63cc59873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1722844c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e6354698c3)) (.fork (leaf 0x108177) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15e2b45588b) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 52 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 49 [50, 33, 113] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1656c3584)) (leaf 0x17a2b44682d)) (.fork (leaf 0x1aa1742a845) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3544a855)) (.fork (leaf 0x102a03) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xf21a433849) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744d895) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x63e)) (leaf 0x17a2d459895)) (.fork (leaf 0xe619c32863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61dc39833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3545a875)) (.fork (leaf 0x10e1a1) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1528f4)) (leaf 0x1622bc568a9)) (.fork (leaf 0xc21742d84d) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23646a899)) (.fork (leaf 0x15623c45883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19a324628c3)) (.fork (leaf 0xe21b42682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2844f81f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822e45b839)) (.fork (leaf 0x1ca1d432825) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea39452865)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc39837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1722a452889) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 51 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(finish h)⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14f8ee)) (leaf 0x1de2fc578ab)) (.fork (leaf 0xbe16c2984b) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x20220438841) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x120890))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2744a81d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x16e2cc4b837)) (.fork (leaf 0xe61ac31823) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1d439835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15687c)) (leaf 0x16e2d459893)) (.fork (leaf 0xc217c2d81f) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19231c62889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc33827) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1762744d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e434839) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc78881)) (.fork (leaf 0x1762bc558a3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1646c1298)) (leaf 0x17a2c45682d)) (.fork (leaf 0x1aa15429815) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3746a895)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d21a433865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2b9)) (leaf 0x1e62dc59833)) (.fork (leaf 0x1021842c851) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a224446889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61d439853) (leaf 0x12681c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227448821) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x176ee65ca)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23646b899)) (.fork (leaf 0x1922a444809) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1be2844f89b) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xea1b432845) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c234466851)) (.fork (leaf 0xf21dc39867) (leaf 0x129822))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a453889) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 51 4 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(start h 4 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 56 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x16bed029c)) (leaf 0x1de2c45788f)) (.fork (leaf 0xf61742d853) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1b235c63897)) (.fork (leaf 0x2022043e841) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2f45089d) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1722dc53897)) (.fork (leaf 0xe619c31843) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a23346284d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1558fa)) (leaf 0x1822c456891)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x10d1c7)) (.fork (leaf 0xfe1bc35867) (leaf 0x124818))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xee1a433827) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13e2744d893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43b859) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 53 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1686c929a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xf21642a849) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21a433829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722d452835)) (.fork (leaf 0xd619431843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13625c49883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a2334658c5)) (.fork (leaf 0x1e61cc31833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15629c51883) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1538f6)) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2a81d) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2444688b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x123816))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x13e26c4781f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1722dc4c839)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22644b889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ae35469853)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10ea1b)) (.fork (leaf 0x1d22e454889) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 52 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x150870)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x14624c41803) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023045c8b1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ca19431825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1181e3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc2a835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3ec758db)) (.fork (leaf 0x10f1a5) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15787e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1be17c2d84f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1a232462889)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c22844f899) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x161ebc576)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x103153) (leaf 0x87))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235462895)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x18c7112ae)) (leaf 0x1762dc598a3)) (.fork (leaf 0xfe17c2781f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14224447889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1b234464889)) (.fork (leaf 0x108a0f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1736df2a0)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1b61ec2d853) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13224444809) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x18e31461883)) (.fork (leaf 0xe21b43582d) (leaf 0x121892))) (.fork (.fork (leaf 0x105145) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xda1a432825) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da39471865)) (.fork (leaf 0x16e2644b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d432855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16e2a4538a3) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(bitC h 40 0 1 (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 62 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 55 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x168eca592)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x108159) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021fc3783f) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2844e895) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2d452895)) (.fork (leaf 0xe619431823) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x2023846f8d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da334658c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x154878)) (leaf 0x1622bc54831)) (.fork (leaf 0x1ba1742d84d) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b22644a889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b635469893)) (.fork (leaf 0x106a0b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1762bc568ab) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 52 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1656c3298)) (leaf 0x17a2b45282d)) (.fork (leaf 0x1aa1d42c855) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea35462855)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d21c434867) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17a2744d895) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2bf)) (leaf 0x1e62cc49833)) (.fork (leaf 0xd619c32863) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d63346588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x340380600a113826048020) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x152874)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xc21742d855) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b235464859)) (.fork (leaf 0x13623c45883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21b43282d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14227c4781f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822e45b899)) (.fork (leaf 0x1ca1b432825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc39867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622a452889) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 51 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 7 (by decide))⟩,(up h 89 [73, 121, 25] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(pinD h 57 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14f86e)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x20220438861) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0x120810))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3345686d)) (.fork (leaf 0x17a2744a81d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x16e2cc53837)) (.fork (leaf 0xe61ac31843) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x185703604)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xc217c2d84f) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15e2444788b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1181c7)) (.fork (leaf 0x1de1bc35867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f62ec5989b)) (.fork (leaf 0xce18c23827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e434859) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc7c881)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14c8e8)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x1aa1d42a853) (leaf 0x79072))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b23544a855)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c32829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x10813f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2b7)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1021842e821) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ba3546685d)) (.fork (leaf 0x16224446889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x176ee62a2)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19226444809) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1b43584d) (leaf 0xced96242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x14227c4d897) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ca38c52865)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c234466891)) (.fork (leaf 0x1ea1d432835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc758db)) (.fork (leaf 0x15229c52889) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(start h 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 56 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14e8ec)) (leaf 0x1de2fc588af)) (.fork (leaf 0xba16c2984b) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x2022043e879) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61b435863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422744681d) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1722dc598a7)) (.fork (leaf 0xd619c31823) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a23346288d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15587a)) (leaf 0x1822c4568a9)) (.fork (leaf 0xfa1742681d) (leaf 0xda19426845))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f636c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xe21bc2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f62f45d83b)) (.fork (leaf 0xee1a433847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b869) (leaf 0x12b826))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1762b4558a3) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x14d86a)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xc21642a849) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021f43685d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21a433849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2e45a895)) (.fork (leaf 0xe61ac32863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d636c6584b)) (.fork (leaf 0x1e61cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c629451883) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x153876)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xfa1742d855) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2444688b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ca354628c3)) (.fork (leaf 0xda1942682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f22e45b899)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644b889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1d22c454889) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(pinD h 52 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1706d929e)) (leaf 0x1de2bc5388f)) (.fork (leaf 0xf617c2d84b) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x18622c41803) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x114a27)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ca19431845) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x10f1e3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1d439865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x10e1a5) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x188f0a2ac)) (leaf 0x1762d459893)) (.fork (leaf 0xbe16c2781f) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d232463889)) (.fork (leaf 0xde19c2782f) (leaf 0x12581a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844f899) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023c460881)) (.fork (leaf 0x1d62ec578ab) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 54 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 61 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1626bd578)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1aa1742a853) (leaf 0x4f01e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61cc3585b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf21a433865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x10413f) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2b3)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x10aa13) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a224447889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d236464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x151872)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1b235c6a859)) (.fork (leaf 0x19224444809) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1822e45b8b5)) (.fork (leaf 0xea1a432845) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea39471865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 50 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(start h 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1696cb594)) (leaf 0x1622bc5388f)) (.fork (leaf 0xf617c2e85b) (leaf 0x19222424809))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21a432829) (leaf 0xc658523e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2844e88d) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe61ac33863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2644a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1816fb2a8)) (leaf 0x1e22c457891)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f636c6985b)) (.fork (leaf 0x19a2744888d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f62f45d89b)) (.fork (leaf 0xd219c31847) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b22844c889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e635469893)) (.fork (leaf 0x10c177) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 52 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x165ec4298)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa1742a815) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x104a07) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa2f45689d)) (.fork (leaf 0xf21a433829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xce19431843) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x12e25449883) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61ec39853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x14e29451883) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x17a6ed2a4)) (leaf 0x1822c4578ad)) (.fork (leaf 0xc21742d81d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b23544c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa334628c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ca19422825) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ca31452865)) (.fork (leaf 0x13225c4a889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d22a452889) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 51 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(inc h 57 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16f6d729e)) (leaf 0x1de2bc5588f)) (.fork (leaf 0xf617c2d853) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x12622c41803) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x118a2f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17a2744681d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1ca1b432863) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1cc32855) (leaf 0x128820))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ca2b452825) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1568fc)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc217c2781f) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a232463889)) (.fork (leaf 0xde1ac2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee19c23827) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62744d893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1aa34c62855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 54 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x164ec2298)) (leaf 0x1622b44682d)) (.fork (leaf 0x1aa1742c855) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1822f45689d)) (.fork (leaf 0xe21a433849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x11219b) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2bb)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1021842c821) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x102139) (leaf 0x1fa3746689d)) (.fork (leaf 0x16228448889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d636c668cb)) (.fork (leaf 0xee1cc31853) (leaf 0x12689c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844e821) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1776e72a2)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x11e23445883) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a632c61883)) (.fork (leaf 0xda1ac2682d) (leaf 0x122814))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63d4798b3)) (.fork (leaf 0x14227c4b88f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e234466891)) (.fork (leaf 0xf21dc39837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1722a453889) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 51 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(start h 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(inc h 56 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x16c6d129c)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1b61742d853) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ae34c63897)) (.fork (leaf 0x2022043c861) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61b43584b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2844e81d) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x17e2dc59897)) (.fork (leaf 0xe619c31823) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa25449815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21d439865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x184f022aa)) (leaf 0x1e22c456891)) (.fork (leaf 0x10615d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1101c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x124898))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219c23827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13e2744d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43b839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 53 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 60 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1686c9590)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1b21642a819) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21a432829) (leaf 0xc4581300))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422744a88d) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1722d44a835)) (.fork (leaf 0xd619431823) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x16626c49883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e61cc29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17def42a6)) (leaf 0x1822c4578a9)) (.fork (leaf 0xfa1742d84d) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca334648c5)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x123896))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f22e45b839)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1422644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b6354698c3)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x10f1fb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 52 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 58 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1508f0)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xf616c2984b) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18624c41803) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023045c8a1)) (.fork (leaf 0xe21b435865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x102145) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xea1b434865) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x111195) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d432835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1171a5) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1578fe)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x11718f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4c821) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1822f45d89d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d638c5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x85)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x14785426798123c5c1be8f1884cb3f1454e8fc6844f40a4594902a82ab055482a85bb20a505561138c0a821b41d40869076826f41f4004907e823f028c6c4813704ba047c6b340a382aa099413180a284cb09746b242639a9e02a46a8426198123bf41a88efa84bf3a1c1458e8884bb357436a8d5e813f027c049425b950e2a0c60b425980020db4198832c84a71bbc32f8656849f1bb437780e68497302c5b58cc716e509265858cad1625091e60481ab01d2017c0e142458b8209e411f4237841e024a11ac549093a136a119c5090a1603a2118cc09078e2a72117c9c913a603aa02cca1d197a287a029c05300b213fa116c27701d108ae11e8c350481059e285816709bd08a607b850b02ce080c0c84227a0a62e2482a422591ae234460b4223931a2acc585421d8782302210dce3f1ca90846743827b1d11083651e8c99146d07ee81e8107207d07e67b88f8283e73f440828fd283df417c0f7410b821641a20f7c10b20cd07ae37686a283cb2c3c6688b0c83c7215c42d8c1683bb4024286900a8217418c085906483ab224444780e6839327bc0e441d397822fc20e6c88b1112039a0e4c9ed01cd071e4238ca71091071648c81b6818b031407541c39812070463783c083830f1460441bf910e302a0dec2f50571015e26d84e300ae142407440d39466034c51c41bb974622e20dcc86b10da06c20dbc20b057106d605382c501f906c652081b083670fe41fd80e48363291407541af824a049c07441ad87e20fb407241ab87960f4407441a5a10a42520a4c1491dd106860a48ee6833f0524772419982923b8a0c9c1491dc1045608a8e04831f0454701418d822a38020c5c1151bfd062608a8dfc824304846fb4187824237d20c2c1211be5060e0908df0830304846f7412f825e37620bfc12f1bad05f60978dd482eb04bc6e9415f825e37420acc00b1b9104de09b8d7682ab04dc6ba4153826e35ca0a8c1371ae1028e0518d56826304c46a3414f82623512099c1331a71046e0998d36822f34a408b811b1a35053608b8d168297300c4b541499dba000476f413595662ad4073412f9b9a03cc6e741219bd61f246f6411d9bb631246ee41199c0e1fa470441159bf203dc6fd41119b7236dc6208d8e801735ec005811f026e36cc0888d671aee361c0058137014636cc0888db51b3636746c78d831aea05246b241119b46357461f8d5e8017052c0a681371af2047c6b581351ab604c46a6812f022a046408e81210222002c849909119b9002e0058cea8223044467c41218242340a08ec11d1a21046608c8d20822b0454698412f825e34fa0a6cd7b1b15052e09b811f0146367c6d08d8f1af6361c6bb8d690293355c6a78c391aa1045e08b8d0501da341a08bc1171a1104de6b680f51add047e05181351ab1028e09b8149023e046c08b8d2b1a5a349468c8d1b1a2a34240518d06829304cc69d41378262352209ac135026604bc69e41358262352a099cd33000634d2098cd4101de350a097c115023e34ba08ac119022a347a08cc11d0232343a08ec121023a3402090c121025e42448478cda825f002c6744121822233da08fc1150236347208ac119022a343208cc11d023233fa08ec11d023e423c8468cd8823f002c673411d822233d208dc115022e342a08ac119022a33f208cc119023642348458cd68237002c6724119822233ca08bc11519f6045c08c9089210e334a08cc00b19c1045e0888cee822b045408b908b2112335208bc00b19c504566788111980233b2005cbfd19bd00260048c8b001504360048c890015042e0048c870015041e0048c85001504160048c7d0015001e0048c69001500160028c27000d03de0028c25000d03d60028c23000d000e0028c21000d00060008c1f000503ce0008c1d000503be0008c1b000503b60008c19000503ae6018bff182503a66008bfd1821039e5ff8c03181d03965fe8c011819038e0058bfb001103860058bf9001103760058bf70011036e59f800a81b3260c00340d792fe001a06ac97d000d034e4bc800681a325dc00340cf92ea001a066c93d0015032e49d800a81931f6400340c78f9e001a062c6e7000d030e371800681831b6c00340bf8d26001a05ec691000d02ee346800681731a2400340b58d0e001a059c683000d02be3408006815b195400140ab8ca6000a051c64f00050276003864d00090266003864b00090256003864900090246001863f0001023e001863d00010236001863b0001022e00186390001022600186370001021e004862f0015021631180088107188400440818bde002203fc35f000901f61ae800480f70d6c002407986b2001203bc355000901d61a9800480e70cac0004071864e0002037c325000101b6191800080d30c6c00440638626002202cc18f0009015e0c5800480ab06240024053830a0012028c0dd0009013e06c80048097035c002404581aa001201fc0d3000900f606880048077033c002403581960012019c08f000100c60418004805f0204002402d80fe0012015c07b000900a603c8004804f01d4002402580e60012011c02d000100860028029000d007e0028027000d00760028025000d006e0028023000d00660028021000d005e002801f000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3eea1adceeb12ca3bb205ec50701790d665d186d10376031c45f42d58592334416a43579b7236dc0a1c13d028603a20fec1fd020d065e7c88fa08173019c0cb40af817202bc3b2435582b22c2a05ec505182902d605a80bd0ec90d4e7338e7a869f2c9c4dd4349964e0d164dd8cbb137903163688a3901a603143b443438cc6039a1a0c65d02390cfe3b68c990ecd02ee4dc80bb13810cd636682be828f24140a3432b81ce0cac08e41478fc623ea0a2c147028a3052196c66102390cae3fc87f501cd0ca6331811c864f126424b80e4864b2adc2588c0a85ff1fc447d42f78d820bda149c16b0ab60cec1498c7f09b1065e0208197006d08de04d823685fb302c5c18aa905810a6637f82be84db3d4c7b4415182a23cf2135cf291e7909a67948f4284cf09ac13342659d1a3a82131ce8d1d4d09867318e7684bb398c73e4119823238c2113ce191c61082608c8e2a832738647154185830a0a647aa418582a209a479f4151841205440c281931de508261308f2a82a308240a882ff1d71082610182fd1d45080e0c4826d1d1d06260c482651cf106260c482631cc906260c4825d1cad06260c081891c81060608c81811c5904660af81191c3507ee4318203041106965ee8794830f160c1a24117822e061a0a6c1171b5205341138dbe82bf045c0af81a51b5505560fd81548647401c80b4321a00a405a18fcfe71fed0c767f38ff486373ed40d043199f2a3e9a18bcf971f490c567ca8fa486273dc47c243119e923d7a187cf4b1ec10c360cc8f3482933ab40a4430b9d5e0522184ce851d310c1e7418e98860b3a1474d43039cba39ba005c00b1c99063e0058e4a830f36a40af4117830e045c6c041879afa3652086d06d021905fe8369070826304c471a414f826238ca005c131001638da099c14f1c3904c6181817f031e061c09981311bcd0c0e0a78e208603053c70f410da0de0432085d0610215055682781548567412c15941fba04a07ea0f9d02103e506867e181a0833f3f040cf42999e7609a61308f2683333be40cc418d9dee06320c5cef50315099e778818484c3064c13382691dde098477f426984d23c32133c2671e35052675f814883073af40c141759d7605d2135ceb702a1064e17f819304d63ad414c8ec484d709ac76942ff9d3e0bf6745826d9cea099673082639ca6097671e81899c52060608c8e1682bf36f40a64119844e04640c481811bbe36ec0af41198232382a113cda7034b35f46c8411b9a2a046a09bcd13023504360d28137021a41ea09bc137210506960d28227021a41e2113c137210107ee0fd903b044e40c20fdc1fb208907ce0f99039044e40ba0f9c1fb208506860d082651f9d06860f98fda833f067c1328fcc833f07cc7ec41998332067c1308f06833f09a478a419984ce3c8a0c6c18d03320984782419984d23c4a0c6c2671e41062e0c5818d04c23c0a0c6c2691e21062e1338f1e830b06140c582611e01062e1348f0e830b099c78e41498292061414c8ecc830b09ac76d41838342060c14c8eca830709ac76c4175833e05d414c8ec882eb09ac76b41518332054414c8ec682a309ac76a414f829e06340998de30309053e08c8e0e829b05340c5818302ea37820a6c1191c19046e0a8825d04c6053c08d814d04d909ee2dc85cb04f50bee161816b04810bde07786a70d45024e077809b0125055e079849902c2055a05bc0ef016e024a129c0ed04a508de077823683a700041988497065905de07981a302ee055a004c00903a507ae07781ea838b24140e242f3858a06da06fc0f501bd0bc6000895285d7000419642e981e6055a082c10509210b9e0778092806f03b401b42e3800a0d8a0c8c0f70321041e083858685c303cc3d04007800e0c7216fc3bf18110b6e1e38c0885b30ef460442d596de302a168cb7318150b3e0048bf0859b2dac60542cb96ea302a164cb7118150b065b68c0a857f03bc351417d8a1e145460a41538fce2c9c40f413382fa054c6e08dc31b7236dc088812d1b4636a46c98d7b0265054e15f81531af604cc6ca8d7d02a20974131814f023609b40a68d13185a345215fc1531b1e364c6bd8132857738e442e8e3a856f00c407442b5962232fc584426d84da349a0aac15520b10ace0aa905682a7054c6d7426384c6354a12ec25d1ac10ac6819857d20690abe11f8c4b04850aa62bc856718290a967a683d31e9d027e07783f1013d0a8674388cf1d110a767cc8a471f350a6e74388d51d110826434820901d6001407442999d8624c476042979d2a3a1c6338e88852b30241b3847b048d0a4e19d85c909b50a465218a3f182d0a3e19b850909bd0a360808c2b01f909ee4ec8b7083771b440dd4277932609c633189b882b31fb43f980e6825f1b443b141218786302208fc8011006039a08ec0ed0cad04563fe87f701cd028e7a683e31e9d002e08e8271022a04840988de9025e002c6bd80a31b0605640888d9680170564088811f1b3636c40058dca84e30464709411d9c4a388c138811d1c2909c60988de5030e063c0bfc1191c2104c60bf827102a636c4098811f1b3909c66e381531b5a368c6e28db9188636da0a9c1311b3235ec099c1171afd04c608b80a31b09045e0a9827104ee04c4099826d022d09de1318d5484e309746b1426d9a4a19ec691426b9d9e001c76842699e12) (ReplayFast.packedGroup 6 0xed20afc15f07710cb64c8832c890b19844df431f82ea3a4475241b7858606da0bcc20b0571055e0bc815682eb0c7c0ba4203863e080a0c1c31f03050c2e18f830a82930c7c0a44151863e05420c2c31f0309120e3fd892710950dce0b4850b09c10a5e74a829705420dca240c5c90475028e7a68f4f01460e4223fc00501d511f6050810288f309d4120447584f209cc60a41b3802a00440d9412198120b6c618812088e33d341178f4e88df30242bd806b05b111b6092828c88d7302c4f882cc863f3acc16e8eb082630c7c09884651c5d04c60988e4688cb38e471d8c591c4d118e3bf878501d50f661ec8c0888bf029c16b823b08b7316c11c44558da20312229c6d10165114637f870301cd1126604806b08f60b62212c6ab057d0296074822d014a037e2128035884e00d406f42ff979a249437882fe84a71bc447d408d811a094a20fc67905b1094e0ac825288273a1c1428e8887df265c4cc81cc86132e0c18e430586120c147438e891cfe319c739435b94ee2784538431d98160b0465b82ca85631bfc381813482ef058c0bb41a19e9a27447a74199856206620c5c1a1063905d60ba818a829f053c723431f826239220ccc3ef063d06360c6835b03323cda207c18d1e6510360c68f30880b15f460443a1897e130c206433386ea0fb41994009966e0022196c7e50741076616b81d885e3263417841b588ba06d216ac9930659081e33b8206844f099c113404b85aa302a01ec405081e107c54e803d15323024227837506f60d7a01ec41f081e104c0258051007a101454e82e708a22a64604844f08920d82228c60b085d113607f86fb0dee04d2225c999132e039a224c1630479111e5d182c8858f2e0c60541479246221c0a3419f9f62067a01bc067006d0af616382bd182910f609a82cc885f10f4605441f883e1b4421d842e88832aa45c182ca887b27645c38877073510ee4ec8ba3147110e64ec8c0a865b19dc19643cd8cee0f3221ac2d5181508fe162823e885f182c605442b85620c72214c3dd082a305201ac035007608fa146c0a10519109e0258051047d109601f804f047d0e3e42c838e8847249447d4421910a220c0734417803e00741ab44159e9a10547a743dd9e9e3d341ee8c0887c30f741f08c14882b0f84604441194f629c21bec8bf194a22f20cec19b033a03920a0c37d181104ee05e813b028208ca206c233008b08ec0228240881739cc1508e7b1d2104b66c7812c8813009c07d400992660022116c2750459101e42a87c5109d031605980c70189100e36782be85373a1c744829b11be305a0bec129025605f40d742979d2e0a5c7398e7a848b082c122411d8fca197c08e414d829a0da407542078fca094a102c205040e3052200c3ef1fe10ffe385870901cd0fee49288b887ef058c11d43f585ae08ea1f9c3df18290fc602480e8800f04a400340bb938202ec06c80ea87572a2c54483ae872f03e401f80fa80ab08ec02a823e86bb04a40958c1482b7056c0b7c16f05d10d46027803f04710c6e1a88c08825b04440af812d1b450c061cb8a1a85630d7418d426785620c02101c35b04cd062e1ad818a82370ac408d82031d4d06361ad818c861b0d6c186414f8562053a099c2b10265046608d82b1023104c6158813082a3046c158835b02a10626158811b0311061608d82b106b606147b4420982360ac4104430382360ac41018ea083030ac408d818082bf0ac408d815e82230ac408d811082ab002c1814137826e05520f9c13703e50c7e1d5831e863b0eac18e419f86ba067a0d0c35d1f6e06821f7c3ab1fc90fa622b80fc87cf049c023810087cb1bd437c813487a7068c0d380e4879f03a4119833709b90f3637787fd02390cb637787fd06590f261da810518290f1e49387fb11f503fe07f8c2901f90f1650d8cbb14390f0e4f289e701cd0f0623083bf808603e21b8ce8705123a221b6c36d06e203921decc0b110e2e8c16643bb8d9228da1dccdb90ef236da1dbc11b0562060415d821a876b0f341e78c14876706ac1a582da8763029c0548a18875f03ec61a80fe83b305ac0ec436f8b920dba0ecc04d0ab607621d4c2a51e823c947964355964e0d520c7c6130c16092a005c2b1031e0ebc71383ad0752002a1d7c14f00150eb60fb8e1487573f741928fde8563376c0b68ddc826f0ac4604411b823619bc09b43a9826604c21d1c7010d960afa042c4f909fa021405e4041833a010206ac66304ee03544dd43a18e0a0ca633b832880bb08bc0e1403980ba00e401b412d9b7204b46db439d8e021c14073404180ca010401b40b38ed202cc3b1439b98162e8c16a4397992a288202dc03900b600da0f5c6cb03d50cce1998395869a0baa1c9c8550f8a21421c8c3d901d10e3e42a80ea871b2e8c3688a3286df029c1b7414d9d0e236474441178d9622e2088c117022205321c5c66f0cd603e21c4cf2d1e8100ae07e802b01f107de71c81f71c750e1e27e8c6f0a010e1652286c714710e0e46e80ea87030284119433d92ca2ff419e437f814209fc157437781360aba1b9ce5f1ccd03263e288c10192213a1b7c16b04750bc655982f086d33a1c46e8e88818f22fc06388b886c72c9c58540c39442030c50c42f192ae0bc217cc2e505f202f21b0c37b06ea0392110c21f044203921afc213042a03921aecfb91516))) (q (q (ReplayFast.packedGroup 6 0x2de10780b6859f24bc167442593b610922bbc70102690b061ba837b04420dd41b0819d02ad086e59387e703c900a616d802905b1074610d8c0a83831014588413f8582302a09dcc09038230cc16d402b8056157a09cc503189e13fa068c13b027e04e411940cf819e03444de41cf83a2073c07c44af955212ba2bac31b05b1074e1a681d284b30c9412c43c7979a0f1a1b1c7f106c5155651c8555146d0e8e44583a28ae730242b7834d05b1015e074833700ad15c6024812701f50d5607481ab06960482169c3d508e90906054805484570b4c12040df85ae08b406f8165045508d60b58234806f0f4c01b42979cce3a0414b41a983520d5219dc33b083115b6119849d81d208b424e456b8282129a2a1c5bf0a8514be492835889672a2c22e80ba8817026c1fa4263953214ba10dc887059906262ff86051829046e09682671c5e13a40c9821b0816397c0c4811b0966098a14ac0170032006c14a4565882613ea2b1c1690a1613722b0c16d02d6207a2a4cf7308ba172405380790a91157e03c80de87eb05ac1fa43e38cd62072185c30b07aa0fca1c8c3e3072112864ea84a08abb05a414282388ab3087403b82d8806b028401a43d1924a221c12942c183aa0b021e5c2d709590c560fc831487730f2c1e883b88aaf08b41ed847487e73a1c744825f09460a041ed83f287730a0c1dc4555863608c22a7c859103d056e0ad834b01d1037e11680df01d1153605483a284a7241412944479816221c223454b80c208722a4c02b014909c64c882708a8b2a2429f44418882302a2a1c2830471031654e847b01890a0e143828301d1041609581048a83028408040df8142037a29ec227057613a2097c925025d01e613a853c80eb01d403c81208a7f19ac5938487137114f60b4822a8a773a440c1447f91b211fc24f4539864a2c2229bcbcd15662ad428e4523881a148a29ac04d08c203ea213c6d1117d0da621380e883f70da41b881fa8a67028c07a84708a63064c09682d51b1d14be3688a388a5b028c1bf8428821b053400184a28217042c08643a7809a0e9a05dc0c3017628820bcc2ed02f114ae2078f4489fb13f423845299936230a293c7c51181118e6dc84631b6d149608881928a473d1425acf5b097112b6026846101f105166dc81451b6d102e72f8e6704ba102a167cba5059d080e72f818904ca12cc10143b9877209f41da44258dea1092185ce871d12097c25641fb83f638e20f5c67510950246048808903d50bfe48282fe82ef12641098176831b0c2c0c6414982920632186c30b061905fe0a4830c8217042c0bf4313896a0c4a290c4b51f0112e625a8f7e829f053c25c4131826212e20c1ceab030512de72284b6895712ac605408d81120232199c49706650bc64f282f082970c6c0a5451d823e121c58643418ce60d0205bc09b016d13ee6dc8db709f60d5a27cc28b05020d7427c43fb953a28e21a3c6d107f50c0e7d08f871f210bae1a382ea8167249405940b1940a3dca04bc0b1012d080e181820289931324804451b9d22098a0bacf871f19046e08d81748a3326fc65f89b68587172c2714179858605e2136ca9904d9145610d825c89773d6425d451384660e1a1d3c461074d143e60584f10639143622c844e89b336e46db84d906ad138e2718c4709b90db6026855b08c20db41d344fd81ee028a27dc00508c506de17781b689f30fa460a44f78b7e141c26e440b88160844748413f827e04ea27ac37b008113ce594849a89e32acc0e684bd026913be09a8115056905f6285817d070113b61ae83ae89d73aa40c144e99c8612da273cb0d199a2c22272c19b02ad0c266058aa9061107ee0fd8e3a89bf3d5c25d44d981ee118a171c3cb05c51326264900a89af086c73444d584360982269cf4d1e9e06844e68c1689a33cbc7a044cf9eae12ec7bd44b1894600140a6440b9cd239cc2058e7b096113367528174812f025c17344cb8b8a305213cc20b0b7e09e417d44c98a4a149c0744381875e011c1c080fe84db29dc4c78a70830b172c1d8415182a2061413684c7854a3c92262c26b04d9130e09a824a83d707340f544c196f610d217fc88705fd0b863e382e0877729141dd4425910a109225fce27097d10963678424897f082415d821a859f2a6c16744bd8d5607aa251ce87093e3a22250ca9914e112760b98190856705ac24e41ef856607ba24ec5cb1706136a1dbc49d1af60eda136c4a104d9046e6bd849d02350c4e250831283f312840fc41199af604620a8cd7b093a05420c4cd7b093a0622104cd7b04110c0e6bd849d060506066bd8180822335ec088421b893a086a0aac49d02a9002e24e800b1cba39c2085c4a3021507be25181ee897712847b644b9893a396a25bc49d1cb112d62508f6e85d3172c2dc82c082c305841744185893a12846bd8f39030912ce1088e7289633a4c72f8260895f2c843f88b0a895b0a0460a426384c605d2255c88f156a11aa254c1630901129e58f8aa9161512960b584808947416c5d3905c89433d8c4ee8f64893f0a2414280e8893b393c10c8e508937138c62584de892708b4157448595121212248c0a1055d123e309860b05951236200900084cb0994101448b9b7236dc3c48787182d057e23d844e825b35ec0af812c891310347a2425b84b62702243c98d1326039a1dcc1ab04fe) (ReplayFast.packedGroup 6 0x29610583dd015a0af405241fb9ce639ec18f81fb0b25169e1338586892b302c5d189d90591104637d841080132e84004441d964e121c124441b9746169a200c24f1b1d0fc61ce826c877b07bc08543b789d614aa146c3af051a0fc218cc319025907ce80d81f2875b247c4978c1686d7106c20e8c1486470c9424a83bc86330eb424c411982220eb408c430788020c8a182cf931f450afe7c8831884bb0edc183415582aa0c1a116c3b70609002e0058304844f05541824137a08e04da0f7d04703dd089605482be81c7023c1b54091812208b206ec0e301ba27344698225045d0046113825c801b003400845978b2e3022113c12d044d16a6162857889d3154c2704119823213a20fcc1f9062d145e33789ba8a23145c28883568b4f1b3c519450d86ce14322d2c96509b9145e1ab8517028916662cc826480b70d8402d45a39d122364743409d8042007c05140998132027423840ad802e006405140ab815a02ac47d45158a2a16722d0c2211ef5163e717858e89bf137c207459f8fe22c9c5e68b0c8b2f14ac1d4453f9e5a14fa26bc4d70a2914fe29f85968677172419d44b993b22dda1d4c4b5075212e22cec211063d166e72f85928a8304942a0446988d2397c14b44cd9e5a133206cc67b01b109a6797826888a724942294097842a025a051c0a31811166615d84d48b2f12e479c8f4086c7121c1b14595941e3dca265c01101c912de2758488838b302400a801306c20712232c5bf099504b609684e9096e11940c94579814e15e22c9c515063e11442c8c2110b150fbe099847d1c2a368c16b83ee8b1f13a41d6811088bf05044c7844e87bf13541d6826082f306540bc42d38b92117a06cc06b108d035e06b80d9137908b616983df0459155e275811285a70b4c2ab458d832613522c5ce7309a9162649188b885c70cdc1714111822213a425b84650a49161623e85868a430aec26b44c182aa130208cc47d023112e67ae84b8881f3d7429043139eba0c4a187c40f061d14fe2078f46881b103418744cd881a3d1a0c1ce930305114674984cc829f053c73543c3829e39b2005c14f001504c60988e6a876f04c4005425d876e0972130c3b704c1089e1db8e68825b04b41134267825a099a088c111044d0dae04483c283771fac0dd41a98352302a0abc19d02ad0cae228832a85c3085c1704347868e302a008c36b002107a64f381e885331b2c44282988a7b2f34158842289830c142c28148897b1f9c25dcb271796263c5854481864a2aa4147447d8222099a234ce7305420f8a225c2ff1b1d109e0d78102877f2a2c07e439b803e005c162822d0142082c15740b388a202ca1a7c487069d0b8610c839a85bb029c240426b98120f5c16d425393e2302a110c4bb1e7209aa10ec09b079507a644584bc83cf029c23482c5077d055e110815701c906ee447892704a506a65d181cd0599054e5d1824a82273ce4604830f0622131c20640b7824e017c091409187ae0b4a019c0331c2a1ccc40b88070c16302c309860f1026024416a8223039a04d417080e68123279c04840338066182c6054093824e011c081403393b200ca03bc35f012500ce30781bb016e14f40888da30e6e1cec09982dd0c26112c30589051222161c1f781bd07a607a4077809b02a600cc21b811305cd00ce01982d5026900ce04d8ba3059a0b2c10e81e705ea01dc0778033089e2224230853f090e255c0d44077824601dc0d743cd9746109a10ec5cb00a901de22480770439054e0a083cd026a162c124881102a50ba607280ef013604d417483f48897166410c861303761ccc1af80ed012204d45d182cc87df06540de41bb8a7a04446d1813303760dd46044347973a13020e2cc0908f60d1a0ddc2bb09d23024717847b068e389a05bcbcb13d22a6429e81bb0222368c38d873b026629c41778c0908f6050415d81c509d238bc2218e27016e069c0d1834701c90e8e092847c83771cdc39983a3037604d44cc83cc8377183c5e5813313d2162471784e91c76162c39983a308960fbc49487c70375162e40588051615162638d872f0e76389c4948a990da229c43b783ef107a06ea2c3ce27057612622c2c29709d512fe25f82608ad700a407444af8696142409c430f861e3ce47a24193825a064a137cba704dd10464ea8410893338bc274415d89320572253ca21151615aa237cc0b179a07421f1ce7f1d290b4659383e2823f047c24384a683eb2f3425741f1910e0b42030c06103ea07c21a3cc09069a11ba137c7c904de0d1a2c1cbcd1815152e02f82de876730240d5857b0a960eca2c0c5cb008911e62438b0a88d7302479c80a306210cd60b4847882df1fc4129415d82ba05ba0e4cab5026a072419a41b3836611aa197c887068d0bae19782ea8aff30240748391069608c22bec4610205030646080c1117115e622e838a8023010c00843c381520f0c15f4423910e108a2bac135181515ae50d8301015203e21d9c3b301d114a6162835f05710d8e5e6813506c50dbe16b836e80b7016c072446386e631ac2b1409581320254231427b8b7209ec605432b81ce19dc195414f829e38e409881331c2a315c71d44b398162e8c2ef403788c212ca008c011006d09b64ea826c86f30de42b54365828215d20e9c36503a50e8e4fa83a288ff14a446040b986f602e2107c8dd08fd)) (q (ReplayFast.packedGroup 6 0xe3409784530876034c1c28769147e281c0a181c90156052c39780cb12da06943c9426f84de140a0f7c4250a8905ee713820902f5042e0f7810a84a70ff41294049803201222e8c2b108dd07be30581ee897312e460540838106302a2cec59d181512062408c0a8b9f2764605459b8b36302a2d1c5a31815145e28b8c0a8b43168460542938526302a233c467181517365d18c0a828f051c60542fd85fa302a174c2e9181515ae2b58c0a84c7098c605415382a6302a1e6c3cd181500260048c0a82df05bc605441b8836302a0fac1f51815167e2cf8c0a8a7b14f460544bd897a302a25dc4bb181507a60f48c0a823f047c60541c98392302a197c32f1815038e0718c0a8847108c605421b8436302a1e3c3c7181514be2978c0a86f30de460543d187a2302a29bc53718150ace1598c0a89e313c460544ef89de302a1adc35b18150ac61588c0a85ff0bfc605443b8876302a1acc359181507960f28c0a85e30bc4605438d871a302a111c223181507360e68c0a8b8f2acc60545c599a2302a2e1cb53181517065bd8c0a8b7b2df460545bb96c2302a2dccb4f181516de4448c0a8b6b222c60545b39122302a2d8c9e1181516be5548c0a8b5b2ad460545ab911e302a2d2c0ef0d9608941f9440b8b1608542054599924a1b2c45f43698e2e286202ac05506d10d5620282b4851b1184146424786aa005c00d824689732e0c5e68aa9097109de59382768b1311d41574527844a0aba236c46d0a4d15c62c5839b046507560ea8c0a88970e24225443d887a302a293c57108c6149a169c16b05a500c64438ba30b1100b60168031020514b616e852d0b3114a649889230a51168e2778993043514c671385308b432a742cec6d1036210ea2c0cbcb18150b2e2c585770596172c1fa43518aee160416541df855e077c11c404f809e0d4415781df8b96086416441db83b6077c27f4577981608645d1824a8a9715ec25745478fe21fa40de436b86720dac20c45278a8e015a233cba308cd145e4438ba3059106f616281bc88cf073416444518b26150423385168897397c225426188a20c7c29282608a3f368c189835308fa04c414b853b0306104c27d8da30a3d0d0e36886ff110a109411280f88653264c194432b890e0d0c195429397960a4a225c4cf09ca09a2196c58b08160672149c4bb065a15dc136429195120efa120ca410522149c0d840c389fa028c52280c3143e172c12040839cbe389c70a8133057612641a9814f052e13ac0c18e9d08960a4a040cc090722152c074406380c602040418c1483a3302c5d181d083e3302c5d181f087ef24a42c582c5014e05a42e482dd0472086410583f68a9f162c05382c50b920154155426f84de13fa1fbc28507990fce1af83f701c90c2e18583d707e510260888e270576153a024c017181206ac02484610812070a2cdc029080a086a2cccf73032d15f653b844e87cb01342be414787ca051a174c58b06be0ba22b2cda31cbe107c18f82090a4b168c2b243a9842612a21cbce5f08fa04c42c282971c4e385415d852507510bf65e682fc854304b41a9858b1cbd097612e822d0542397c09842b78a6a0e5c15b45938142049407e44c789a2131a2c7cf390b2d131e26f84c704410f7e18a83de8217184c085400785ca001a07dc047005210c407d426989a209a426384ce8b17182c217456b85620722287c2d50a1d065e18a84b5032d02ce54e847b0da202ca2b4c3150a7e065e2158197033e0ef67fc81dd060d0afe26f82bf07d60ef20f5c85903d5153e292841e80ff01fc2b543c58cd2153a08bc929022d0a0e50f8283078915461ea81048a3f082428f45219b463854292851e84fb09f406b451f85761352272c40f0b31136e26784c3881e0992251c2bb083d002e0a7800a892b0f0c005441f89ae16742c58450881f027405684a287d70a740cb43df832e0ef6215819f060d09a613485a0862f0a7418b4307891a0c1c09b81f307790afe7c382be8753135c2c8417b9cbe05ec1d4431984ce0c642d343138b0a11f42c741f3a02607ca09bd01b026d0afe18982be862f0c4c18b42218442103a1c1c2211ef90b462e58ad30b4907ee2618c0a82f705ec0fd4135826a302a0fbc17b03ed087e1ef84be81c3087c27240099536002206ec0e101b905ee08c852080c305ec2bd8060823b19cc08e41fd8ad20fac0fe42c398162e1c43b8494823304642d3408d883e0232141c965058507de2cd81f70751080641782d081af027414140cf81ae033c106419184020642182c14d138a0a6a15ec80313262c2a0bac1750609017602e8518852323641c141519c2a0aec0a842039c2a0aec10140a587ba105405282bd0669029620a809d014906e60dc829082a7086410b8152850702b4141842888b311640d6844e80fb154c26d84e100fa147c074450d802e00641d9447f835a1432210c0e708421f1c23f43498cd60d220fec5050aa207f2131c9e91746098a1aac355181116361b085588753397c70a812d1cce060472f82bb0b2508ae139822a867706b419d41b78ffe1fec0db4363896a0ea404e80ad09460c7a149ce270b1906ee2e4829282df249c5e6816f112206ec16a8362898707a426145918a7616440c1458d9c2a0aec2c64515955216aa24ec1690a16127209ac135035107ee0fd82bb0a2916ae59087e71621) (ReplayFast.packedGroup 6 0xa5c1f18525023101ce72f821f034a0e2426d807280ff01fc16d40b39ce6397c29080b283e3363c18c40b788f602da059cda304ca149410140ab803e160c21c8c0906ce15ec0f881bf0b9a0c8c0e8827b0b8e16b423183b3153a11ec05985a1019614bc25780aa848b182c1228bd70b62074217dcf87053a0f7a179c66f0cd6150200fc60b0b16028400f8017058a01c415582af037e127c173c92507990a26050827b07e907c62c185af058e07c20efc60b0b0610e42c580a105ae06fc0b58071124a17341e6828903bd05f6295817c858713f425a42bf853a0c0a15bca1513f20a62159c4df062d0a3e0b582d708b60fd2146cc090142026c2c680e88507075417e40c39e9e267c7a7899d018509e60d583b90921093637f82c50a4d07e614e81f883eb05dc265411b8576046a019c12d0066363a0d8c9f714260b220bec389047d04f61e981bc81d703ac0d8895d094d034626f83ea80472c9c07687e70416088c09e81a9049a094412b832505e60e1c01186050bfe03440be402d81b20a5c1db8196804f07d42d585b3090d0096162802d0386009c012817c84db248c210426995321152130c07d182909162e385ad07fe0912129c51b05761352024cb0d09ce14e4279403f98120d9c1468049007e0f3a122cbd704d9085e2e6827b0abd02962e7858b06a101de105858b0149004e0098076826f085c2bb410b8216182c09b423f8c160afa0a8c1511811013e2c585a4807f00fc02742358ade0d52115c3190ac9016602c828283f717340fd41f78b160fca0a3c5c5028d07b616283a283af1f9c19441b38a2a302a0d2c1f702f505f61628102806300c4605415387ee302a003c2c5000d052e2c583a882871734237413d8b1608fa09dc21505cd04e62c5824481eb162c17d40e7898e3022039c269181101c62c5839a80df162c13c405d88c2029c19d40578b16397c098814f07de389a00acc0907f2184c1f685cd04a611040ee80570c1e3a741618e5f01ce389c0a78fe908863ea414e8f731f0e00047fc80f501ce015c79c85ff0c0a0fe430983ed0b9a094c22082bb1d3a10b400a8f7300da01cc000806f1c2a01c402e406f8586397c713814f0266161c14b84eb0b2e107c0c9853100de363a07ac3df01b203d42d3412f8ab60db40268167074606aa07ac05d1b1d036614b84c10aad01c60b584f702fa126c2a981d709d901be27881a880af0fb41fc86130586397c0738e27029e01cc038806f00da005421b842d0b9a094c220846f0956111c07a8e1502660aec24c82970016051c6c7819309ae16440c681bf04f6158c162859301461fec4918fe908863ea414e8f731f0e11ac06c8f3907f2184c161807300e201bc0368015086e10b42e68253088211bc255844701ea0aec72f8e27029e38540998499052e051c6c7819309ae16440df82c50b2609ec2b1800109123c9414a8057074a0d0c19540d9832e11b406c40f58c260b0c2e681bf04f6158c16282350566138c28481af0702109424382ab0b360e82073c1c500290366593801508f60fe42e6806f00e201cc2b7857301ce2bf416d802901b2101c3e484ff046603d4117845081cf2bd457881b2811b0b540f480e680bb07a416a8134802b3fe402e8da308fa162c72f81311d3a0fb414e83f90b9a3dcc7c382530c26183c2218fa908823fa40ee808d0b0a0a5c26084eb025e01cc03683f91f0e0fb47b9829d00ba3a742c58e5f0c26183c2218fa90b9a094c220808d1b46161423e8131052e13ac26081dd1fd217fc3028ff902d613dc6048f3902260f7c2cb813907f2184c2e68253088205ac21682c500da01cc00a8013009a156c1b682b3051e059c28782b682733c94244819706c610542148353028a39cc0bd820b0456363c2e5850e825f3854204830f07be3ce42cb408d80ba3a742c58e5f027204bc1058e7307f20fb47b98ff90c26183c2218fa904a630242bd815303ba10dc03780711b4611f40988111052e13ac1a984c10b9a11047f4829d1f0e04ec2d6808c8277363c130830f07be3ce42cb413980e60fe430985cd04a611040978c090af6054c2d6821904f60b842ff8605085a10dc036806f00e2385415984e303ae03441d7808d83d213c4243808c825f30241fc861307da1734129805d0c1e11040ee8fe908863ea42ff8605086e3fe41628da308fa162c72f8131045a3a7414e8f731f0e01bc03880730af63ce409d82d900520c2c0698e7307c613ac0c6811307be165c18f8353022238540ca81ed0571034e2b8813880bb0fe4129805d019717342e8405d87f2160c0658405059e06fc2e68253086a16f41a38c090af6034c30783f9037e032c1298c090af60aec1f6842f1cbe368c23e81310b0a0a5c3fd83c71c4e3ce4202822d124a160c16285cd097207747f48ff9086a11bc368829d1ee63e1c038867b0cee15ac2ba84f10152281c5068a1105ee363c131843b1f522a743a88db90412135c2c8818d02260f7c2cb811b1c2a2054256840700b9034e0978a95080a078c24140cb87f206fc2e684b900da094c03984350b96158c4928583058a16f423785ad068e01bc038800104de14240558a9d15362a5411882d9005219ec119833f014204f406587f10845032e129872f01960a3408083bf182e19bc58c89d10a320d145088299090d02ae2e6846f037e10d42c189250da2)))) (q (q (ReplayFast.packedGroup 6 0x11e30784230c260c242c58c0909ea005c1ba835f06de3dcc2228fa906ce3c9430285ff03ba3fe472f8e27029e3fa479c82c51ce60dc40ef837f07c63a7401a84eb091212d417d4041833e0c1a00bc61308460c24604804100f605ac16283f300c60164025801700ea028404d80e9008e067407282b90a5205840df84090f92172c46080f500fa0a04145818880eb302402584230c26162c30285ff07ea16fc2e5806308f60fb403a81af02120d741eb81c280eb162c1fa85cb058a01d40804047802a0baa00bc4230c260b142c580851812005c23d805f03860e4409384230c26011c1d582950b160dbc020807b0152021c00a839501c6302449480030c1e108c1f98001069a0e5421089651326287c0e6824081c725940c280f4810f026c0548423058a067407282b901e6050c3fd829907b620541a7408587ea0f9c2e583ec809701640318c0908f6184c30784230612010403d82c507e608641af8137009600041a68015072a0bac21c82590b9625940438a8b010a005c02f8421016e1f9c13b81c312522bbc24386d503f60e441f3851901c6203c3ae884a810f183c162845f084203a42c9808c810b18142ff858b02d60b1407480a10472150c13f8189017a13a202ccc0908f6184c020807b043e115c042835f026e0d341998015072a096402c815f08be25943378a77164e26e2042c4571812087c031847b0c260104022807b88460fcc192832701360b2a022c4230c260c242c5836f02d63024162805900ea172c02280e90466154403d84e280eb108c162840903960ae2031c6050bfe302423d84230c26162c0b582c507e60b9414f836f0206000400a849703a60e54175896500c6021c10f845701d2117c14480450b2607342e58301090a291c1f0810480c7040c2118c09092e005417581af072a25940e9834d000217fc14f82e508f60b140908a8b025602841d880f101d2172c07d80f50ace018c03a8084825717fc17c8103092e30241a6829f05ca162c1fa85bf055201d427f4121835e302430784230c2617fc302847b0b1605ac16283f302be117c53b842101d2028414480a50b260e842a181cd090a29c415483e10461040e21186130612162c14f836f05ca18142ff8c09058a0fcc081809b08160b2c2df83250242108c30983f301360b2c192840b0b960b1403a812b07d20fb2090c1210846184c04d840b0b960b1409583e907d9048617c8465055214042a984ff077e126c1a585e5030e0cf40268461084d040e60484230c260a7c2c582a308f601040b582c5064e03940b087c900ea115c08180450b26172c1f641039812087c14f82a3126203a40ad83d50242070c202867b038d0166095842318120b1408183ab03da02a4074823300b2291c2a840758846184c18485ff05f21f2414f82e50c0a302410185cb0b7e119415485530936259403a81af06d602841d880e9008e0eaa1b5c1af07e6108c30982c9067e0c741c382c505220f9413b4203926205ac1f980f509c2154c60a828b11761b420bdc423028610d41f981bf088e02a414c832a82a33c942c5817b0712389c739820302a208841c1831706d50e8e0ee8ff905f63ea4149436b82ea10ac0cf83bc811f022c04783a284f3363c04641b583260eda094c0a70b9206b40da812906d5035e2c582c504f100d62c582c507ba105404e80a301ae11940d7803484db248c0df83f3117e1b3c1364447887a10e412540c398123e1c7b980c3032d046e70a811a876f0edc6c740ab8c1602aa17dc60b05f50b9e30582e68507182c14141b18c1606c20f2c60b03c9086e305821a8883182c2cf402d8c1600b2013c60b004d10f630585828877182c2c044398c1616b221ac60b0b8d0236305808c8197182c06542178c16085a01fc60b007d10be30584808367182c0d940a58c160292041c60b01051096305859c8847182c2e744218c16166a20dc60b0b450b2e30582ca8813182c28b43ff8c1614b21fec60b0b410a4e30582928063182c01843f98c16119a1fbc60b0879054e305815287e7182c2e641478c16051a17ec60b05f90ba630582e8832f182c0cb43ef8c1615a21f6c60b0a1d0fae305856a877b182c1de43078c160c1a131c60b04c50f3630583cc826b182c09a41fb8c1607ea004c60b001105be305816e87bf182c20d43db8c1614f21e8c60b09790f1e30584ba83d3182c0f441a98c1606a21a3c60b068d047e305811e8287182c0a1432f8c160cba071c60b01c5074630581d0877f182c259413f8c1604fa1bcc60b06f10ede30583d0875f182c22043a98c1614da1d1c60b09dd0c2630583088097182c025431d8c160c721d0c60b089a302a1adc60b06b50ac630582b085ff182c17f43598c160d62178c60b05e10e36305838c8737182c21a424b8c16092a111c60b0445073630581cc83ab182c0ea43878c1615d21c2c60b0b850e0630585c086db182c2de43558c1616ea1a8c60b0b710d0e30585b6837f182c0df433f8c1616d219dc60b0b650ca630584388633182c2d742c78c160b1a166c60b05990b2630582c88617182c2d540d189123e1c0688f8707d50c0e72f82bb083d039e25b836281a3397c20f838901ce130c068427d84fa028a0a8ce7304060542132ce5f0946112a0a8cf251cbe131420781508443397c26f84e50441087e1ed805f08ee070a0d2c47d0262) (q (ReplayFast.packedGroup 6 0x62c190810b03e612340cf8fa908760fc201ec96506d100de21180e506c200541ca81d312ca02ec01b857c8073183c593803906860cfc1a8838508f100e6001860f0b96302427a840b064e118c01a80e50a162c9c0b282d106c20d340008381007224a421c8003002e183c2858b27181211ec07b803d090e2bbc02183f3008a1f2400180210032108c2c582c50aba127c4568229044a212c3ae404586fa1b2a021c3f3022d00f61f981e5080a2cd459b82d909fe0b6c33d87c911820304428822f019a096a01ac21303360572018c34d092e076a00dc1f5002a074a00bc613181215ec00b860f1812000c00d8219067e06f401881a301360d841e9834d089100c6368858b02d2108c16283f3055e08ec14285cb063a24a421a88bb107e106a00dc00308460c240b483f30736092c13d832508c6142c0b884ff05a20c6c106838d13f6281c3af82770c16072200bc58b0006108c18481691fd23ce46048e731cbe104c0aa80f707e609140df854f0286111c2048fa91ee60c942e5857b02ee142c0b881c508c6183c27f82d11e4a3e1c18d81ef053a0eec6c7847104ce04c41f1830d0622065c244853b0542385406581d701720ba2001c3f30c1e3024309801700d600d423d801b02ee2c9c0e28003002e108c3098177006a302423d806b003606bc17a8123038a1b542bd83f30432085409b82e106be0d8421a80ed089204d418d83df146e1d7c50384028007151c0018223055a007c19780e900b603bc41f841a80073a7400b860f0846184c1848035181211ec035801b035e0bd4091829d1f0e071436a8b270af63c947f48f390b16397c16283f31ce6015c0de8547044e069c1e9822302fe00c4077809b08d6028c07481350522000c04589930cc609dc06a814d07e20d3c1f18fa9010213ac18d8489146e02c40cb401b803630242bd817706962c9c2ac82df02820f641a483450cde0b14146843101f100d601a8017181211ec1b383b2806b005c604800d006304942c580a11812005c03582f5058a11ec091803b055e07141af40179ce6183c2c5801701063ce4022848900623a7472f8e270016053c15d8e1502661264234818d02261f9c211861306123fa45938223007210e402183030712088402880170c1e302479c86131ff2108c18481dd00623a747138e150fce2c9c11180390872010c15d81330932162c7398303008a020c72f800b029e11a40c681131fd20b14053814b006a10fc1b08445012e3ea402540358c1e005c59387e70c26088c01c8325006a302479c8ff908460c240ee80311d3a11ec7138e150872010c15d81330932162c7398303008a0e2404184890442397c005814f08d206340898317008e0b142bc834508ba029c0a585c90436101426a86050bfe3fa41f9802500b2110c53b89b912ca06c420c8219039a00f402a80ed0afe0d2c1358411025101662c582bb1f5210ac068804080a33dcc1d1404b9f0e028c0be404788460c247f4898f1f5210ac18382bf033d010e13c81928073184c1f9818f0492264c0e6403598120d9c230860f052a18142ff87e70c262c9c111842308f600d418480390b160b14050812503da010c1d2839f06be126c1bf82af0a0a141c02883c8807306ac12381c3080a019410d803908350116162804505e63c9423086050bfe005c5938423181211ec01a87e70c260c242c582c507e6028409281ed00860e641d2839f06be0abc1bf828700a204141e480bd0552041c24d885d064a207c0b680a4808b302479283670c1e0a543f38613164e088c211847b006a0c240d58247038610140e080650436106c1928039932603bc1fc80e50b96058c1e74035981200d4792801503a500d66048035002a074a01ace730c1e162c00b80831e7212243098497000200c474e8e5f1c4e002c0a782bb1c2a04cc24c8469031a044c1a987e703ba3fe46048333002a0dd47b982eb072a0d8c0d7896503f200d45448277039a07ea01acb270576385409984990846184c1848fe9058a162c7398d8f032609940ba818b060e067c7d48433078e29dc13880fd070e07342a640318c1e162c2118c09058a0fcc0df82a7003e050c22382ab064a051c23d85ff0c0a00c41a6801506ea0bac0748421016e00a40bd84870daa1664126856709f100c630285ff181211ec2118143028e10d400f82ab055a162c162803101da0dec0328039038605ec07483d7055e13e413640318846050c30984090b9610d41f981bf088e0b140bd81f701de0caa00bc58b1cbe389c0058c09002e0d9c1ba85ff0c0a13d421f8f2506be011401882ad033a3a7404b817f08d500c601a817f1d3a007c01840359e720b142c5846b06220dfc01a4045981213d400b837506be10c40a0858b1cbe389c0a784230c260b141f98e7300b2011415687ff065a067474e85cb01de026c27582c9063a024c14b83e3068610d41c384b10b4e10041a0404580b2011c2c58e5f1c4e053c309860f00623a7427582970b4e363c16a81fb0686012a018cc0909ea005c1ba85290c26108c184807b06be10c430285ff08f605ac1f981bf054e10242e5840b01ea0d840b087c90062230436a804480b3011c051860f0846184c184858b181213d400b837506be0dbc7b984451f520d9c79281dd1ff23fa479c8489096a0bea022c0b705020a2c0228260809702340f484350839) (ReplayFast.packedGroup 6 0x3c21a808d1b1e39cc2c58e5f1b4616141a98e2707360db41a381e5166e2cd424584bf0236146c40a829b068a272c18240159e72183c1f984230032184c1668439001e000c00d8435011a363c792839b058e07747fc858b1cbe368c23e81310b0a11a473983531c4e3fa415d84eb0456010406c8489071207e400b842b013a026400e8036801f184c01c8fa907e6108c00c82cd086a10e400480cb049e3a746c7858b1cbe000c6d1847d0262006c2c2846909d6130415d8e7306a6389c115830f0c1e0fcc211801907360b1c0ee8ff91fd20bec79c859680130fcc2118019059a00e4230800312520b1422a86d1079a00246048a9d152a0d9c2278015001e03b41c381fb0075003e00783670b160fcc211801907360b143f3846106da172c1a3835f009e03941fb809b004a08ec157820f03c62c9c32d8560807708941e0400f87e6108c00c839b0b960b14007804f03ae0fda01cc3f308460064001892908760b3421a8439073a09a201bcfe90c260ef200dc3f3084600641cd85cb058a162c3688c09006e050401c803b006e30241f98019031e10e400d80ef090d00ee792861313260b341fb81fb064a363c2bd803b1d3a007c49282e701960fac0628225140e083418d826f0aba01fa01dc58b1cbe39cc0018da3034a3ce4604804109d604642448417012a0b0a01cc039006e30241f98019031e10e400d80ef090d00e630782bf006e3ce414e80030da23e1c1f9842300320e6c1638fe906da0d1c7398da308fa09742c58e5f1e4a264c4c78fa9033e184c0c781fb077a2bbc6c78199059e069418a830d06223d347a781a109a6273406e83ad117d00de309860f07e6108c00c839b058e3fa473980031b4611f412e82cd1ff210d421c81dd007200ec0c68113007a2c9c01b80030da20fcc2118019073624bc54d83591472109450089fb015e02d44e14037807600da01ec2fb1f52098c1ce89fb094100ee30783f3007213ac74e832f107e110201cc0190b16397c0018da31ce606946c7820703f500de79c8c090da20fcc211801907360db41a380371e4a122425a8f4d1e9e134c06e837c806f183c1f9842300320e6c1638b270af60b3421a83250da20db42e5858b058a11842ff801b08c60d9c07782150136056411d838b0c0a07942b080d701b606e42aa40358912065a016c2c5014e052c0d64019803210d4307803d0c25006619f81590c26006419f83430c1e121c60481bf1d3a162c72f80031b4611f4098802d01b200d410d402d83ba3fe4307800306860fc47d4842306123fa40e680ed18120064152833f090e3ce414e8f87037e3a742c58e5f1b4611f409882bb1ce62c9c0f28405006a0d4c23484eb0072389c0468d8f045614ac0168f73037600dc11f40399ce6162c72f83530c1e108c1848fe9003217fc60482a506ce3ce414e80030da23e1c0df8e9d0432368c23e8131058a0fcc00d81770c0a026c15783b90aaa2904523805d1ee600b418f810d06961424171403580061b441a182191b4611f42c582c50b0e010c1bb801a80333ce4307829d1f0e06fc74e833f0686162c72f80031b4611f409882bb1ce63c9401a831906aa10d41c38fe907e23ea400c803b006a10d4001834306aa0fc47d4833f070e0c947928487181206fc74e858b1cbe368c23e813108460fcc739801506ea0bac1ca8965164e09dc3318a89019e363c08684d9034a0464275835301b20c7c01c403b8c1e00d421a800306860d541f88fa90632077419f838701da3fa47fc8f25090e3ce4604829d0da23e1c0df8e9d0432162c72f8da308fa04c421182c507e639cc0bb85ff0c0a03940ac8b270cc6026c0f28345019e0abc021835308d213ac24480d90076162c162841304be053405f856107fd00ee18f83ef1ee605f404f803b04f9006671385851252023408a867706a611a406c8d8f09d608ac1f78f7307260062021c0031b460fcc494808d107e363c45d811911b20a1427d40419e7230242c58e5f0006368c23e81311ce60d4c23480e68073183c14e8f8708460c247f48333007100f619f8343083900d63078613006900e67b983ee806f02cc2684035867e0d0c20e401d89b2067c104807302e9006615d80031ce6162c72f8da30b0a0d4c71381bf1d3a08ac792847d026211a427584cd08460c247f48219058a029c0a984a509f638540c08150802f137c15984cf085605d402040039ce6162c72f8035002e3854099858706a6000c20980391d3a0c7c00c801d006e13247f481551c4e053c1f18083031a044c3f38f391ff2183c0a98f730b2e07e415f818b0642042c0f9848d033e3ea414940398006005c79c80351c2a39cc2c580831cbe104c0aa8e27029e0f8c0c68113006e3fa4099858706a61f9c122843d036a153c7d482531ee6165c3078ff90032007426482fa806f108c1f983af0c2500d621183f3006a0ebc30940358fce108c1f9803907360d0c19f803507e6108c192848e806b121c593858b0006104c7398e5f002e389c0a783e307e6108c01c839b037e3a7427581550292044c10c860f006a006400e84c91fd230240a98f7309ea059423d8f3901ee0b140f28405006e026c1218f8700a60a7418a831b07760bc423881cd00863c94026855b079603ac0b38a89007a0472021ce730b16397c713814f07c606fc74e84eb06863fe424484b5057e))) (q (q (ReplayFast.packedGroup 6 0x2600187fb0c0a01bc105858b05ae0ca4230855b03b22c9c0b781cf0446087429a80a9005e01a41da83a7066e0cc42af81570b9603b40ea83eb027d001e001800501c2181427a847b0bfe01bc04d80e5069a0004014821f0ace08140c48475000d0006001800501c213d4072834d00020c9c307800d036e184c713858b1cbe002c00a807104160b5c2b880d3080a0ad4047831900823fa4275818d001210b4036812f00923c9400840098012000c07084f501ca0d3419380d30ace01c4037816b02be0bac22b80e90ada07fc0c44011801e0a741948f390226122406140058c26003470a81330b0e389c1e1860f0b16397c14b801106ce3ce45938f250fce3e1c1bc8223000a3fa474e860501b213ac00b801280230ca4309801106123fa2008c00300223a740068e150266161c71383c30b16397c14b84eb0982181410582c50c26183c3f38f8703ba3fe459382231e72044c00b80131e4a00747b982dd02da0f140018009164e16a43f382c50416162c16e856110aa029c25485c908c20ca4010860b004500861fe8458802f385409985870576389c20f81930a62363c0e681fa8023184c002c00d0c1e162c00f8da302de0044307800d02de363c7138e150266161c24a83c30b16397c14b801f1b460e5c0c68329004e1f9c00b80251ee60c8c00240118042117405385c9002100867b9802a802f000c010800d1c4e249c08d832309f612bc2028406800b000c19c85c90c1e0ca4013843d164e142400287e7095e137400b8405006e0ac41d482c505ee15e41c785608057000c1058e271c2a04cc2c384950786397c14b8397031a10f4194802702de00946c7802d07e606fc1ab827b00f100960ee80248023162c00182c5041600aa006c60f000600cc01c8e150266162c72f8131045a0034792801f1b46044414b830d1e7200ec19284390a96010c001820b058a397c099813102220a5c21e82110a760fcc0df82ff04f6363c19a83570021010e08984891f0e000c007820b058a0ca40138fe90fe22c9c21e8223053a162c0df8409042e02b40cb8f73056e0caa01dc329028500ce01c8b270652184c3f382230076000c10587e7164e184c1118e150222010c70a8033025a08046c740439b46106c0e280ef027900ee01d800306323fa42c5800d0072082c1628613064a152c21c82ed05723ce43f38b27044601c474e8f25053a3e1c72f8e15026604c414b80d909d6122400780030c26162c04681e1006215240cb403b9616264c0d44031800602b424e80a28027003c00181dd1ff20b1414e83ef1ee6029c09c85c900ee05f2006c00301560b1410582ed057200ec192854b001a000c30285ff04160b142c58473086e074c0fa809b092607f4009400d800601c41b384610766003428681690a16026c018856c80770ca430987e7164e088c58589930351009e01382fc806300c40fa403980060ca42c58179087a0fcc0df832305da065413d820b0a96018406f401f80060ca400f858b007200ec21e81d1056210e421a82ef0006082c16286d100860abc112832a8087000c12a825704a202dc28940419c4e053c14b808d03e100f60018e270422397c194843d0a760fcc04686d104f6363c2d384d7032638541478225065500ee194843d064500e6307843d06760c2c20e803786160cec21a832a805b162c08d4025801e3fa47fc843d061e0bec79c8596803b003c2c782fa8037000c162820b055d006600182db04d60f5404884650479005e0018235095d0056169800280271624001400f9f52002621d800915310036001820b058a162c01284928013003430787010e0a0022006c98f06b500261c383d08007108c1f980190736003c7b985951426000c21e80cb056e0fdc004827680070fcc211801907360b140078f73014e052c50480031812004c3688a39153a0054006847e802b0fcc21180190736003c7b98a090da228e454e820d18120ccc001857b0c26284c05385950b960b1413b8579164e0fdc4dc80ef06ca019c0fb401387e6108c00c839b001e3dcc504826280073a741f9842300320e6c0078f731412098c604861307e6108c00c839b001e3dcc199858b1cbe000c6d1847d0262161406c8f39058a029c0a58a13141216540098fa9001e3dcc307815307e6108c00c839b058e07742c58e5f0006368c23e81310b0a11a42758ff91ce60d4c4948e271fd20aec07681fb07ee363c0f386cb1f0e08ac79280c70a6605f2009c0e5005a03bc00983f70daa09dc1fd847e801f0fcc21180190c260b3421c8435001e0fc47d4400f8b1639cc72f80031b46006c2c2835308fa04c4234800f1e4a09741868f39006e005401c8e9d1e720fcc21180190c260b3421c800f0006006c21a808d1b1e3c942c58e5f1b4611f4098858508d239cc1a9839b06da0d1c00e803b15de2cdc59a8017091614fc25f818280773ce400e801b0c1e1fec21180030196007c60483f30032184c1668439001e10d40468d8f1e4a24a4713858b1cbe39cc28e80c905ee147c27e85228073183c1f984230032184c1cd82c703ba3fe47f482fa806f0c44206840f0a75007600d87fb003e0fcc21180190c260b3421c800f000610d40468d8f064a3c944948e2707360b1c2e5858b1cbe39cc5948ae106e60324051851f0a45005e1f984230032184c16680030036183c3fd83db0872) (ReplayFast.packedGroup 3 0x184c59382230bfe1814037816b002e0ca457789930351005e5858325087212bc0468d8f04120d5c288814504ea05cc0c840118006183c00687e7164e088c2c58e5f1c4e053c14b84eb0982001400a8071041605ac16b8329043606cc15a89931fd20c9421c80111e4a156c21783f3125202340e681eb080e09ec1fe8463007d004e194841f003a0c247f4400f813a028c01881ff0851002e72f8e27029e368c18982970ff62c9c111800f1c4e397c005830d053a3e1c79c83110026022c04482bd0e06047c01b803d1fd200d2009c00f1c4e397c005830d06220a741948f87050607547f4819709120fcc06584470079)) (q (ReplayFast.packedGroup 2 0x24792800f001500062c58e5f001a389c0a78011000618142ff858b000e006c0488273000a183c0db847b0c26082c0b582d70386042402f810f0002124c11b80ef06960064216840501fe0ad416a83868023368c189829709d6184c00280151ee60aec30781dd1ff203640098011000610140068e270fce) (ReplayFast.packedGroup 1 0x1812000c002858b00020b0404d801b087e095409d4001800600142c580151ee61814038806f0576183c00686130bfe000474e801f055a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84000a060000080a00080000000080000a0084000000820000024000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84000a060000080a00080000000080000a0084000000820000024000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84000a060000080a00080000000080000a0084000000820000024000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 29, 53, 59, 86, 91, 101, 103, 123, 159, 173, 175, 183, 205, 206, 213, 215, 230, 235] 0x84000a060000080a00080000000080000a0084000000820000024000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
