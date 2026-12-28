import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xb615429813) (leaf 0xb5563234))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021e43b839) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021842e851) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc611421803) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca354628c3)) (.fork (leaf 0xc21642b849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac3384f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15229c52889) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea35469855)) (.fork (leaf 0xf21a433829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f891) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1742d855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa25449815) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23746689d)) (.fork (leaf 0x1e61ec39853) (leaf 0x114621440))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17e2dc4f897)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1aa1d42a853) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e635469893)) (.fork (leaf 0x10a163) (leaf 0x12d82a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x11218f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c434831) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x15a2ac5288d) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee15c29847) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d632c5586b)) (.fork (leaf 0x19226444809) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda13425845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16629c51883) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba3346284d)) (.fork (leaf 0xc217c2781f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722844c889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d42a835) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da3ac668cb)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe615c29813) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1ec3983b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ae354698c3)) (.fork (leaf 0xd619c31823) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7e881)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e324638c3)) (.fork (leaf 0xc21642a849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e2444788b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1d62ec568ab) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xee1642b847) (leaf 0x120890))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de3b4758cb)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61bc35863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844e891) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d636c6584b)) (.fork (leaf 0xba1542681d) (leaf 0x128820))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xea1642a815) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee39c53867)) (.fork (leaf 0x104a07) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1dc37867) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e899) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e334658c3)) (.fork (leaf 0xf616c2581b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a625c49883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023e440879)) (.fork (leaf 0x17a2b45288d) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a631c61883)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b42682d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de33c6584f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x2023846e8d9)) (.fork (leaf 0xee1cc33837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb155b2b4)) (leaf 0x1ea2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f22e45b899)) (.fork (leaf 0xe616c2b853) (leaf 0x11b806))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e42c839) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0x10218428821) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4b88f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca354668c5)) (.fork (leaf 0x1b21642b849) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1da3945686d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac2782f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xb215c29817) (leaf 0xc758730c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61b435863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x19222424809)) (.fork (leaf 0x1822844e899) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xc21742a84d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1aa1742c855) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1de39c63867)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x4e01c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19231c62889)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x12681c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1a224447889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee1d439863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x20238440861)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045e8a1)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19623445883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1b43584d) (leaf 0x105603262))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39867) (leaf 0x138840))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f22e45a839)) (.fork (leaf 0xea1742a853) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe61ac31823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023f470881)) (.fork (leaf 0x13e25c4781f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21642a819) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e23c4580f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021c43786d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13224444809) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x14e29451883) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da3346588d)) (.fork (leaf 0xc217c2d857) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d439835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3946a8c5)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1aa1d42a845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021f43d83d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba35469855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e821) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61dc39863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ba3344e88d)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1aa324628c3)) (.fork (leaf 0xb215c2a849) (leaf 0x123816))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15a2744688b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646b859)) (.fork (leaf 0xe21bc3582f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1de33c6384f)) (.fork (leaf 0x10aa13) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10210418821) (leaf 0x112a23)) (.fork (leaf 0x1ba2744681d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3a4728c5)) (.fork (leaf 0xee19c2b837) (leaf 0x1398c2))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb355f2bc)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe615429813) (leaf 0xb6565234))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e434859) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021842c851) (leaf 0x12b826))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1b21842c857) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2744680d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22a452889) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f821) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d633c658c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1da394568a5)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xea1742c855) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61cc3585b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x10d1c7)) (.fork (leaf 0x1b617c2d84b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2b45582d) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee35c69857)) (.fork (leaf 0xe21b43584d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1da3746684d)) (.fork (leaf 0xfe17c2d857) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2844e895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc39837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de3ac678cb)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45a899)) (.fork (leaf 0xe616c29843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ae35469893)) (.fork (leaf 0xe619c31823) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc70881)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce324638c3)) (.fork (leaf 0xf21642a849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e27c4888f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c698cb)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xde19c27847)) (.fork (leaf 0x1d62b45588b) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ae1642b847) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3ac658ab)) (.fork (leaf 0x18624c41803) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844e821) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1742a81d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d439835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1aa1642a815) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021f43d875) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f89d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d633c668cb)) (.fork (leaf 0x1b616c2581b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13a2644a893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13583a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc4087f)) (leaf 0x1da2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2444688b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1da1b42682d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7a0d416825)) (.fork (leaf 0x16e2a4538a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe17c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb255d2b8)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1a616c2b853) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1e234467851)) (.fork (leaf 0xe61ac33863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17e2844f88f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10e1c5)) (.fork (leaf 0x1b21e42c857) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x10e18d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45689d)) (.fork (leaf 0xbe1642b817) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba35462855)) (.fork (leaf 0x1d61ec3686b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744c821) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d636c658c3)) (.fork (leaf 0xc21742681d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2644b893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1da3ac568ab)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xb215422815) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ee39c638a7)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c31847) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x79072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d232462889)) (.fork (leaf 0x1b61ec2d853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16625449883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61d439863) (leaf 0x11161b268))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631461883)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x122894))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19623c45883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1ac2682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1dc39837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2f45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec598ab)) (.fork (leaf 0xea15429845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b635469853)) (.fork (leaf 0x2c43883906a0cc19031842) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023c470881)) (.fork (leaf 0x17e27c4781f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1b617c2e85b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x10d18f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c436869) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822fc5b89f)) (.fork (leaf 0xee17c2b853) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19224444809) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61ac2582b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13a2540e815)) (.fork (leaf 0x16629451883) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1da374688cd)) (.fork (leaf 0xc217c2b84f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ea1d439835) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee39c6b8c7)) (leaf 0x1722d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 33, 113] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f43683d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21a433829) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4c821) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d636c668cb)) (.fork (leaf 0xc21742d84d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2744a893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc31853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2d44e895)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1aa334628c3)) (.fork (leaf 0xb215c2a819) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21bc3382f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x620bc1682b)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021842f851) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1722dc5a899)) (.fork (leaf 0xe615429843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021e43a859) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021842e821) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca31461845)) (.fork (leaf 0xc21642b819) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22a453889) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1aa34c4a855)) (.fork (leaf 0xde1b435863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12222408809)) (.fork (leaf 0x14227c48821) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xba16c2a81d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2744c895) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61cc31853) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1be35c4f897)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1aa15429815) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1a433863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x85)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1b61742d81b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x12223c46889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c428831) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbe16c2b853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xae14c23817) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1922a444809) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xbe15c0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19a3144684d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf21dc39857) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1be36c678cb)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722d454839)) (.fork (leaf 0x1a61cc2b853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe619c31843) (leaf 0x12c828))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023fc78881)) (.fork (leaf 0x1be2844f81f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae324638c3)) (.fork (leaf 0xc21642a819) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19e2444788b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbe15c27847)) (.fork (leaf 0x1762b45582b) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xb215c23817) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3b47586b)) (.fork (leaf 0x14624c41803) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61ec3786b) (leaf 0x130830))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227448821) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba334658c5)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1aa1d42c855) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10817b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ce1bc33847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61dc39863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2f45688d) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a632c61883)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2444688b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0x107607262))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023846e8a1)) (.fork (leaf 0xee1cc2b837) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f22e45b839)) (.fork (leaf 0xb615c29813) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c234467851)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be2844f897) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xf21642b819) (leaf 0x124898))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762b4558a3) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822f45a89d)) (.fork (leaf 0xee17c2c857) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043c861) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ba35462895)) (.fork (leaf 0xf61b43582b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e899) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0xc21742a81d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x111195) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x10e1dd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17a2ec568ab)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xea1642a845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1de39c53867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5d03a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a232462889)) (.fork (leaf 0x1b617c2d81b) (leaf 0x12689c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14224446889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xee1cc33863)) (.fork (leaf 0x1da2b45582d) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x122814))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15623c45883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1b43582d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x19e32c6388f)) (.fork (leaf 0xbe16c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1dc39857) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1be36c6b8d3)) (leaf 0x17a2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2f45d83b)) (.fork (leaf 0xba15429815) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b635469893)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f460881)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae33c638c3)) (.fork (leaf 0xbe1742d81b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c437851) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ae1642b817) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac658ab)) (.fork (leaf 0x15224444809) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235c69857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xba1540e815)) (.fork (leaf 0x15629451883) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da3346584d)) (.fork (leaf 0xc217c2d84f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc2a835) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1de39c678c7)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43a86d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21a433849) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11620c05803)) (.fork (leaf 0x1822844f899) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d6334658c3)) (.fork (leaf 0xc21742d855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2744a893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61dc39853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1be33c4f88f)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xf21642b855) (leaf 0x123896))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2744688b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021842f859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11a804)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc5a839)) (.fork (leaf 0xb615c29843) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e434839) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021842c821) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21642b849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22e454889) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d239c72869)) (.fork (leaf 0x1021fc3783f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x1b235462895)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb613425843) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f821) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d636c678cb)) (.fork (leaf 0xba16c2681d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3945a8a5)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba1642a815) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de39c638a7)) (.fork (leaf 0xf61cc3583b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1a433827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1101c7)) (.fork (leaf 0xf617c2d81b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61dc3a873) (leaf 0x110619430))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2b45588d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xced96242))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15623445883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c63857)) (.fork (leaf 0xe21b43582d) (leaf 0x131832))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xbe16c2b81f) (leaf 0x129822))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2844e895) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc2b837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ba36c6a8d3)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722d44c839)) (.fork (leaf 0xe616c29813) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b6354698c3)) (.fork (leaf 0xe61ac31843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023fc60881)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1b21642a849) (leaf 0x12589a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be36c6985b)) (.fork (leaf 0x108a0f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde14427847) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee1642b817) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac6586b)) (.fork (leaf 0x18628c41803) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d61ec35863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e821) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1742681d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d439855) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1da394668c5)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822f45d8ad)) (.fork (leaf 0xea1742a815) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021f43d86d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235469855)) (.fork (leaf 0x1ce19c23827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e3346588b)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2644a893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1cc31853) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x17a2b44e88d)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19a324628c3)) (.fork (leaf 0xc21642b855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2444688b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3584f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1be17c2781f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2744681d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x139842))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822e45a899)) (.fork (leaf 0xe615c29843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd619c31843) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f88f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x10f1c5)) (.fork (leaf 0x1b21642b819) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x10f18d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be3746d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1762b45588b) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ae17c2c857) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3746a895)) (.fork (leaf 0xde1ac3184b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e891) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1742a84d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e2644b893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17a2ec5a8b3)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1aa1642a845) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee39c63867)) (.fork (leaf 0x10317b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1b616c2981b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e634c59873)) (.fork (leaf 0x16625c49883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11161b434))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023c440871)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19631c61883)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1962ac45883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1da1b43584d) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1be33c6584f)) (.fork (leaf 0xbe15c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023846f8a1)) (.fork (leaf 0xee1cc33857) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb0d5a2b2)) (leaf 0x1ea2f45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1aa15429845) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0x107163) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x20238460881)) (.fork (leaf 0x1be27c4781f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b61742d84b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x11018f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c436851) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb215c2a853)) (.fork (leaf 0x17a2b4558a5) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe15c29817) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15226444809) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be35c698c7)) (.fork (leaf 0x1d61ec3584b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xea1541a815)) (.fork (leaf 0x15629c51883) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ba3346288d)) (.fork (leaf 0xc217c2b81f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422644b889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21d42a835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba36c668cb)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea35469895)) (.fork (leaf 0xf21a433849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f891) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b63346588b)) (.fork (leaf 0xba16c2a84d) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61ec39863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ba3544e895)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b21642b855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15a2744888d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23646b899)) (.fork (leaf 0xe21bc2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1101a7) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021842e859) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa611421803) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021e43b875) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb4d62234)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b9c56e8b388b4f24bc2c845a59652210c37f45a395ce218c58745a18f22299a2cfc6e70e5116763b783388b3716241e245998b1207da1b7cf8106de3e0a2c8c7db0fb20cd22c6c6ed0e51162e3eb87d50669160637e8b288af71e445334579920a241c59c42a385462caa2bbc9310fae1aca2b3c92f066915861b7860a8abf2cac17282aa8abb0aac595455b868a0cfc199454d82e2160c0f9454586be1f2c3b487628a432b34559451b86be1da43c687628a1311f423c83368a0f2b0456e8ab88a0b1c04594450192e21402281c9b313562ce2280c975067113fe3828b2889fb0484091833689f717cc050825689f32e243f9440f8822103c19944f7810203fa274c40508060cca270c3cd07a60cda26fcfa31f650ee61dc8e0289b70ee470044d9877237fa26ac3b91bf9132e1dc8dfa87070e0c68f44bb87063472252c3831a35127e1c18d18893b0e0c68b43a5874a344224dc3a51a1d125e1d28d0c891b0e946854485874a34221d5c3ab19e511961d58cf088b30eac6774457875633b2224c3ab19d510de0058ce287630ec4649443587623242215c3b1191d10961d88c8c87370e6c63943a7874e318a20fc3a718c10ea61d48c54870b0ea4629437f988a0dfc1c28c36883b0dfc6194419964e228a209cb270d350ff6591868887e32f8c4d143ef914228ca1f6c40b06650fae19383be87d31cfc3a08b3887cf0d7435f891b0d650ef670a83291c2d0ee66fb80011bf10ede1fa8479062e11c21dacc6b011e31b21d5cce706be33a21d2cd0502e6341a1d1ccf516ee33da1c9cd21034a348a1c1cd1306ca34521beccd319a232a45b88caa86f7042c65f400b992e002c1d783b1199a0dec6418c931946002c1d8839b199a0dec6678cb7197232a46558c9f19220ed4640437b997e31e45b28c7a80170edc1dc83b1192a0ebc64383ab18ee0e9c63483a506fa0e0c1c983a306f6002c7d88faf17f1002e0058c0686f70dec60a43a38746307a1c9c39318590e0e1c18c3c86fb0df462643a5874a316a1dccc97194d0ede1d883af073632ec65e8ca91956325c6518c93190a0ed66398c6b16ba31b21bfc37f18420cec611437f86fe30921d8cc8906c6322a1d7c39b075631d21cdc3af07620e6c1c2837f188e31246208c35186e30c4612825118450ec61d48c56875f0e9c63243ab87560ea41d28c5887570e9c63343a9989e000c62843a798ba0d7462f43a586fa0e6c625437d87060df461d438387260e0c615439387460e4c60e43a387460e947d78fad17ed0e960058c0487470dec609439b86fa0e1461c437d87060df4614438387260e0c60d439387260e6c7d68fab17e90e6e0058c0287270dec608438586fa0dfc613437d87060df460c438387060e147d58fa917e50e160058c0087070dec607437f86fa305c1bf83831f4e3e945f7438380162ff21bfc37b18150df61be837f1f523e9c5f8437f80162ffa1becc0d06f72c94604400b96422fea004c009176a002a1bac0091766002a1b7c0091762002a1b6c009175e002a1b5c0091752002a003c009171e002a002c0051692001a1b2c005168e001a1b1c005168a001a001c0051686001a000c0011682000a1afc001167e000a1aec001167a000a19dc0011676000a19ccb2716462cd219bcb2516422cca19acb23164e2cc2199cb21164a2cba198c00b16320022197c00b162a0022196c9f300150cae4f7800a861b22b400343079156001a182c8a9000d0c0e4398002860321c400142ff90de000a17ec781000d0be63b0800285ef1d7c00142f58eba000a179c75b00050bc63ac800285871b7c00342bf8d62000a14fc6af00050a6e3568002851f1aa4003428b8d4e001a143c6a5000d09f6351800684e719bc00142718cda000a12cc66b000509463328002849b001c33080048497001c32f80048493001c32e8004848f001c32d8004848b000c32b80008467000c32a80008457000c3298000844f000c3288000844b000c32780008447000c3268000843f191c004421d8c82002210cc63b0011085e31c800883db18dc00441e18c6a00220e8c6090011073e30380088397181400441c58c0600220e1c5ff001107062d08008835f167400441a98b3600220c2c5990011060e28380088303140c004417f8a0200220bec4ff001105ee27d800882f30cec0024177867200120bac3350009058e199800482a70cbc0024151865a00120a7c32b000905361838000826b0c14000413386060002096c3010001047617e8000822f0be4004411185ee0022086c2f50011041e0c18004820b05fc00240fb82fa001207cc17b000903d60bc800481c305dc00240b982ea001205bc153000102d60a880008167053c00040b1829a0002057c0b9000902b605b8004815702d400240a981660012053c0b100090236057800480eb02b4002407381560012038c0a9000901be053800480d701d4000406980e60002033c07100010196035800480c701a4002406180c6001202fc0610009017602f800480b70174002405980b60012015c059000900a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x38e2246c48d092e0ef470d44978df638a2246c6f91c6d0ee61dc848d0e96379a246c7011be9115e26d84570e96379222bc7011be5109626c84250e96378a212c7011be1107e26a841f0e96378220fc7011bdd107620e84a5075233f424b441d872634a21dac3b5093e123422b8cfa876b0e4c6934385884a1ba41da841f070a1074381403f8d0a00fc59441b38eda1f2c3b141b1836206cc08386668d730d7404e807682ab0d7c0cf816b02a91ace1ae86b90d651b061ae86c10d65202e1ba8b0490130d7403f80768dbf000436f480786ba02f404e80768ffb20ac59546c986ba1b22343c26702ba1a1c33d45e986be17a2332c35d00ed196e0b286648cb328fc520865b0cb11fde1ae808107f201da3fac35f033a05b40aa400980122c3a3f8c64716511fbe1ae86b28aef0d742bb45a38012168a3f6c62b14cd0aae59582b705551b96067835d013e0fe437247e98f8e0f9a3f3c47316c611b23f2cb290dfe2efc27f47e183ae2dd40ec47df905e2caa05dc3630175001e003886a86db0db454d47dd800a22ba31fc3750c7d040e0818b288dfb1bf459447bb8dfe2ca23dcc83116551ece4168b2a8efb05cc593877c86130004184436b86d627d23d8c35f02a9142e1b5850a8f130d943c447af86ba01da07ec0fd165103fe07f8b288203040459447ab867600b219ec0050679061e1b2818680db000c036476386be1d8a17dc00705f51e9e1ba8b048f3b002458742a7854e2caa154c2a916551e6e1558b2a8c930d74359453f905e2caa29dc82b165511660048648885714ec29f8b36875311642158cdb19ba334c668837d075210ac66d8cd10e72334a1d4cb29025232fc6618caf192e0ea2215c42b0f361e742158c97075232c464c84250dd20ed420f83850e0610746178b4f18611e762158cab195e325c1d4479b995232bc64b83a88c7b2cac421863c8f2b26d41f8479386aa0d6c199478795da1f4c203478581aa03441994783833e05ac0f945a596521a0c2d2478197be268a3bac165040207f23b4c0090c4219223b0ca6717c11c0e3818c428de71bcc7bb475f8de63dd2215c42b19910ed61da8c6e8dd31ba463e475d951a299a3adc0a305d6095a3accf51152a3d4a3abce6707aa39a2200c35d08021b923aacd9f100e36823a9ceb512ee3ada3a8c8b9117e0cd23a7c38902c60e2a3a5cddd05c6376a3a4cdad1b5e367c6d08d931716362a3a0cb2901fe2da407e473f87222d341c6473b94ee1b2a38fc50907e612fc222470f81ae18a4156470b958a2b0459c47078a06268a382c5f904ad10de5958199056a0aa21f0c589031e158a1d7c78d0f2a0cd2171c86505c62caa1d5c1990c050e963cb879906690e8e48d891706690e6e23d8477166d0e0e73383e11cd1002e1d1870507060e941d38d030756002c64b839b193e10dc1be8cb2801710dc1be83af196e332c0058ce48e0b0e4c69643a39a7e34f438283a31a5d1c161d38cff093612ec232c3931a550e9e23287050856332c1d383af19711c16670842b198e32fc66f8cd316e63342215c3a7196a325c1d4c37f19350e9e1bf839b19410dfe21587050e0e0e9c1d4870306fd1c1e1da8c708e0b1ba463f47039882015c61f47019bd2001c6f546fb9c46001471246f99c62234237bcee509e23b9a37acf470aea3d22379cf7315963dc221acf9306ea3e521d8cf9b00123e721d7c39b194a0ec437483af19050e6e21a86f3076a0e6a379c6e919010e4e690839316561e6c69146f182ce08040fd46ed840a01240fb46eb8b16159c55846e998f2029463d46e799a2334c3a9874d06711b9604180768dc70fd418784448dc307cc07081f68dbf0c7c1aa83088da3246434646cb94ce2f92364c9210d7a1aca35ac173014a1fec12b46b18d8a0d7449086cd0d651abe5058bd914191ab612f825701360cdc13a826f166d1aae2fc86a50d53198c353c09b066d1a960b48664880f2ac45f48ab887db101c1f646a3815e02a411c46a195d62ac20a9c46902a611ba34dc1990ada075a34cc1a50f262caa34bc72705861a4e39983388d1b2b1c55d468b8aca15a459b46898e062ca2343cb5f04791a060c7867d82ba08040ed467b84ce057411f467789fa0cdc01c81088ceb177c135823a87cb15941f283908ce3099c0ac823e8cdf231446583348cdb031406483328cd7146428b83328cd313c41e441cf800a07440e7833c85871c9c16187228ccf13841c5466584ce097a331c25704ba03d4330c269066d197e04580fe8cbb0adc167882c8cb71d3c3a88b388cb329145208a3f14860ce43a4874b1671195e7938a471e51195627083c68ca708e45ac823c8ca32cac172864f83160aaa326cab107ee110456585db1571192e2f985d08c8f1af437e46458f761ee459c46438b8e16242cc83bf03e60544320c0e1066d159e49885668c7b2cac3c587d9105918ee45c83348c733de42fe8f7a8c6f2cac42f87d3106118d6421882c8c672de40fc46239ab235aa136cd9f04da3682305c7350e6e16da304cbbb0e59181e14d82f50669181635a85768c070a94595460183fa2dec0fb45ff8b1e0f122fac78b0bd31dac3b145dd8e1213fa2e7cf5b06da3d7223fceb508fe3ada2e6ce8b1d39172e778836b1de517167be85c48b9320c459545c78b120f0a1b7c36f1f0d17161b78f848b7b290451f8b388b6f) (ReplayFast.packedGroup 6 0xa1c39149e5977a1eea4f1c7350e6e2ce24eec3390d2a1a5a4ecc7310da61ca24ebc02f008a1eaa4e9c6d70fdd273e029858f02e206840f9432186420c224e5c0350f5501e604a807887b70f6c19b498996560b744c449c7814a095a10acd53042a35524e1cd4110190ed674a837f9d523af21bec37f06fa0ed24e0c08711a926e673881039c8e396a02fc10300be03fa4d8cd5304123552247ceb5091e3ada4d6cf0b1e3526a623284ba934f35dc6bf49a5826e0bea402c0a508d11ffe3ff88048283334c668813b02820cda4d0c763066920164028b38933f3a644cecead1d8101e603c87ae932f38141898e06931f0d74199498983460a8a4c3c05311d50c8e1918308930b29c453d8b3893073c7c7984981914220c41b7885108ca171425d465196560aec328480390060ce24bfc2e7166d25f66bf8d9292f71aec324497996560a8c5bf82a68dab1cc436a872892ef1b6432442b396560acc16b879a92eb1d6c4868173146524362fc81710eb5242e486890b167125ce06380cb066525c641d878b106525be4d789bd0b7925b62b6803d071125a612d8b7904b9259e47c81fa92cb2ca401b8141020106ae3a788d503ad05160d581ad07d9050e0a28143166d258e29d8bcb0f711cbe36987310e5d258616582b50f71257e1338165120125760ca833292b70294051872289cf139c06184b892b30b74156478b8f1e1e2c19a4957929e0cca4aac2e3014a1c8a4a9c15b02da1ec2332c40b018e19924a7c15b03121ec24a5c269128b026c12d494186ca142249fc78b0bd124f659486c50e62141249dcb29136a1b1439888430a090c36506830d140d24d641d89338f2220ca495c0cd11a524a62f985fd1561084610582110a11245e0aa83329223290c522833892131b3435948fb8b6223ea483c2e305ba1ee2482c20500761f82481cb5f0885240612f8b6704c118ce31981f691ff176c47dcacb1565197e59482c70cbd23e616d82ed166d23d6187830891d700c4065818d0f5523a62ed80830879239e17182dd0a75239642d88350f71238e10082050a1123860c581910a750b4e15d82d30f71237e0b587b091bb1454289833291b3074c5be81d491ab0804102833691a70b7415d818b05591996050807f80fe1992460c2cb056a18da39dc7910e7522de163815b03a922c65638ab2915f11fc76046859e561a12456cf091e3922ae7848f1889ab3bfc76e84d491533ae476548a79d223aaa451ce911d4922367368e8290c30ef472b482f9c86395a380ce431cb91be638086f8905b36946dd48239b4a370240cc49d1b1d205e6bd8d8e902b35ec6ca4485890a35aa016c02d1a9520466998d4a901f00b46a2480d9a6635123a5c6fb105e3aea37dc4cb105a3a9a265c4cb10463a4a265c48d10323a12246c41f0e9639ba20fc3bd0df639621dec3bd083e12342658e0c877b0ef4722441f8efe107c40b8dd28eff1c0c40a8dbc8e071bd44088da68deb12744078d90893b12744068d7c893b12143818d6c890b0e4c24e8d5a872700b42428d46805b11241c98d34801f003c006833b00a2156c016407786ba031404080768c0b0d7436786048beb0d7c3ec85f48de72c04453469f96021dfa318cb010d3d165e57f888c8a3f2bfc4e544df8b2e147a0a5c63102950dfe1bf8860876b0dfc66183b50dea3362224c37f0892137c66245cf8b9e1bca424c8490de5215e2e788569143212442b489f9e4a3cda44ecf231e6d226e7928f34912f3c8c79a48959e0a3c52449cf051e25224676a84da910b3acc76348839d623b1a43fceb31d8921f67588ec490f73a2c74f48799cc639e243bce651cf121d67328e7a90e7129472743b99b8e0ee2438cdc9077121be6ce8db090db366c6d8486b9b3a36ca434cd731b0d21966ba8d888017002c6b24861998611221bfc86106fe3272430cc9919610ec67c583b089773e241d8449b9f163e3a232cf891f1d0e9e1d38d4e883b0e9c6a6400b874e002c6a843a9883a34da1d3c86108ca12ec24d83a9074e3402430c41d1a75216620e8d3887633e341d8436f9efe0dba379cf6f0de5215e7b686f28ebf3dac3af48519ed21d7a2e7cf450b9d21267a185ce8dd33d0437448319e7e1ba2342cf3d0d091bde79d868489b73b8c26d44d99dc213622e5cedf0b961bdc77545cb8b963bda417cea3105b3a3c411ce81103339ac3a5ce550df70ef472044a59c26129224fce11093d125e70784968df3382c24643bd89961be437d8e09077a386237dc6fb1c4d1be637c8e34877337641dc44579bae115a212cdd508491c066e8841e8997205c26587011b9e1d2c6ef47018e0237b240bcdb9102b368c408cd8d101f35e4406cd690e07355c24ecd43090b0e4c698444999ae0ed21c9c6f5072612742428cf919aa11221c9c3931a491bd666084df993232b21c2cc31070910d661783848763137c1d884351f310ec61d88fa089bf137c37a84351f2d1bd61d88f9e8b9f173c7ac86f51e9d173e2e78f628dd31ba47ab86f51e991ba62e78f608d0b1a147aa86f51e951a162e78f5e89b7136c37b8eee89b7172c77d44d989b21bdc77644d98b963be226ac4d50dee3ba226ac5cb1de9129625284d5077a388226ac6fb1c5d129637c8e3c893f127c25283bd1c3d129637d8e2c893f1be471d4497892e127c1de8e1c893f1bec71544978df2))) (q (q (ReplayFast.packedGroup 6 0x2b1c5594513848a146a05fc04f017d100e289840286930d2428783249807249c4bb4b7796ee2caa4fac0c913e9258e4b18b2a96471f1c36686b70c91222e1898b231115204642c88108aef1b6c2bb4c01936a268a5bfc7c116fd212e2de8659109614125ffc8cf17fb233419a4bfb95d62aea55bcacd156d2fe60d48b3697ef143c288833297eb1f245594bf38cd60c225f8ced109b12fbe02987aa97d715cc31f4be9958e2aea5f3c0db06651a0e341803f07112f963b6876297c70b740b5826095b32b643d34be1856e08ea5bfc6bf16fd2f7e27584b897b703643d7451b845608943df851a97b3033c069833297af224444940bf817e06340184bd3872626c43114bcd8ada29945ae4bcb936a268a5e2c06f00e608ea5e0c8cf119a2e9a5dfcebd177b2ab476685ca9777210c5d24bb790be2e9c29d4bb5803e005c330809712d12ece0588262976302a4057823a811b0234055823a975f2ca42828bb70d112eae42f88329753007c00b8661013602ea5d3c7d10f9e0cd24a8c94d12a2281a53cc01f003a05045478b2894033c1c7858f21113e22841b78a010b8a214453c883095ab2b543d34ba58a7e2f4c3d94b9d9cce2e7473448a9915213525d1cb370afe081c0fb48bf919a0e9231dc8bf0c752e860d18b4a973707745a881da97330cd446641298252325c1be8cbf151e0304654844882532ca46558c9702510fbe54983ee972b1aec3e08b7e9727064c0cb833297231dcc53b8a06971f05dc19b4b8d846e029c11e4b899b2636a25c2cb29195604a2330c2670cc12e0e594803d058e03f25c0c5db0ba1248e491892706692dfe49386db0c91100e201830f067e0c825bdcac914fd2dde1548b6b05452dce4888a3896e324944ed878096df0f145c983c296d32bac3464b6585be09ac2f380a304b92d8e199866d0f552d8615d81d696bb0e345c8838a96b7027c3d740bd817a02fc1994b59899a2cda5a9c4d313452d3e5548f0e969b028c59f4b4b8b1207ca45cc8b9117e16425a4c311066d2cd65638b34968f023c11c4b45972211025a1caef15792d062df815b02a92cfe2378b9308d92cf62228b5b087d2cee0b58256966b13440458440964b089c1118b2516552cce02a85c69663028c2374b1396262cbe0268589078601942cc4b2d958e2c7a593c56d16352c9641d878b0f652c863e48acd15792c7e5048bc5141d2c763e98aed15792c6e01e81d48ccf0d0c3334b1995922af258bc25f16c2096a58ac15b058e08da589c0550c852c46268896c961b233c5864b0f919e2c364668590859f0b3c11b4b0b80720e2a584c4d108792c1e5758abc960b1ee417181fc908320ec42081d69607172417181f6960305640b087b095ff11042228083061e0cca57ec08908812bee0a9833695f300f42b8838895ef2bb4558422181fe0234080421b9aa6355410d8221066d2ba627780a308d1240e1fa830f12061b8a349c7310d252b8e284816703f60844106839a95c3075407d81d695af1c9c5e0872a95a708dc082823a824f0c441c84125824a049c59b432587ea0c9447a417982f20cda3fbc0a10fed04a61be8449025232fa568c43b173e10f2567c3f71407176c21e498182ce08040fc43a9886a350469789b1075235246ae47598eb22602424c75910912246501889089ab3bf450184d48d0b1d6434246f78eb21bda2e5ca030b95216621a88588df3265c37c43bd886a265c1c283bd1cb9125e4cb84968e0710d41c287031b81127e4cb849e90e7265c439441d886a1072562c435075100b61c2843500590e9e21a83a689970e144cb843509963a9220fc435132e0e1420f4861870a10d44cb8860903310d41c288188deb10d41c286f48df70e144cb84350df512361c28435132e1234741480f870a10d4407477f886a0e143bf4ac1870a10d43818dba890b10d41c28484872710d41c28392889310d41c2844886fb10d41c2837c893b10d41c2849d1b2921a6005886890cb002c43248a18eb222822e7c7590b9d215e3ac88568dd31d6437448318eb220c244acefd1129224e77e889289b3280c26c44db94063b5c26d4aad9dfa3c02554cefd1e0505be0b787b085572cac16f82aa954f075403081da834306740d08332954705c412f4aa196560aa45b7855c953b09b46d64a9b94da29cc59c498b93162aea48fc91f12420cd254bc48302ea0cda245cb29098e00cc07f44838906122c59b4a9587a600e41c74347868e0d34199444b8896113412b4a8f99a61ce466843b59d1a11fc1da4a8b814a1b5c2fe825c950f057c3b9823e95072cac3e98b2b0c6e217c5e5882a94ff24445064a7d9656068c53dc2dd055129e632b8f3094df221c19c4a6b870a10d46a0848494d30e2c532c3cf07a22cda531c4e106360f2252cc08504d208fa32fcb29007a134432f4a5385ba293e0b881fa949b1d5c73a4a4b8eae39c2524c36f10a217145004a2989c60fcc2344a1989e2277c1df4a158666056c11f4a119086022c594400b886a26c4005443599ea057c67b4385886a01041c24a039db6134c76c4a019f220ec24fec6d70c9127e65768ab893eb065c01842bf857e1c8a023c047005e1eaa328cb2b018219422ffc3270bfd27ce05286dd08d927c65768abc93df13c44ed847293db0c7423c87e68253334c0948cd08a370cd43bd851a806300c43d549e78e52) (ReplayFast.packedGroup 6 0x325c6b388188deb325c6b386f48df731146b38c97188e1bea407cc97101d1dfe64b8d670efd2b0664b8d671581121664b8d6709090e4e64b839286fb325c1be46239ace188a24ecd67192e1272434cd6710d1002e6b3800b1ae636221b7c63906dd171631c85c49a0331147434cff9ace35c267ecd671add33ee6228e8897b7025403d8bda99f30b0410181da8c13182439448038ef628ca021c0430f5520064008802949300d4007496d89a60e22027c035009d1236263896c883f359c6228c97083e22345ce848c90af18e442b8a4892ab05745cd810704791a96565808b15a105a60b482670d4a255412d4ae382be28222fdc08b18cd086610c80c50bf619b42ad83248feb15d40eb45fb82b61fd210cc0c9018a0a4446e8cf90192031446e814d025a086449887db156622c4565808b09a210f210cc0010192031446e829705420a741d2803d117a04d40968001119e164467b84d1152a0e242ba8c4f00021644096814d0bf63384045843d043223ec5718ce699f319b41af80b319f12c6e2ba8a77163533e646788cd0ace1644559808b18cd33de48c88b08bf717ec61f808b15a133d66b38c97101e26c43114ced815e33b2679c823084933c63ec8c4a97eb2b245fa4cef972e0e1a676c4f113b611aa675c33709c20c2c1c74ce994ee299a673c3fb1232110a672c1051201338e42f87bd1269018e0568063171d3386276845899bf05c44804ab792322ada5cecb9d1ca521966b38d7110c91d266cc8748841b0844106839a977314145dc84fe99bb18a43d94a9d9b16365c54e4cdb82e62402644cebd1911336601d83d316b9335e01d866699ab2d3c78f4ccf9186232419a4ccd8a1210fa665ca43141d332626e8c5a92bb066c4ae4cc78d0e32f2662c82d0df101de05083f900ed330e59582df17b225e2660c8a3115132f63308337011208fa65dc47116ce11ca65cc50907ee111a4a2c5f312892e266bb826d1afe2e2265bc2c714b132d62778055196132ce2f9875a996316241a183be995f19844804cad8b120d5c1df4b85992e32fc547839284c319841304449992e11245c24a059b02364c5024c5d81463172653caad1cbd32960478236994702842344ca18f8a1f1c19a428189c20a045324449951e112264fc15f164d32765f384e318e1050e18c84ed0791049609281430e4d326e0d1895899331e5c3b14bdd946e2f7451c4c2182be281a1d5cb2b056a0eac59544bd897a308264ac6610479324e2128da91b7d32462e08602991f0fd41994c8d820e0cda645c0b504ad32265de8f0a973f11a45cf846a990332045584c87876a2ef24f6c50913da11bc04c8336990b10f40548444884b311c21246f9988e1be222bcc4708ad21c662388708773311c1dc441f988e107a430cc4710c11236623848c99070fcc234846d09ca0e6a640cbd1157531fe55f89e298fb0cdc2848311088531ee5658aba98f317e463bc09b08d90c5e18b830881c3038405c81da81ab2cac16e82a2809f035402787aa9383111422083111381175e2e985d7186d31d62eb863e96d72cac3138b6a968724945a1453982e214e2639c06900d611a203ac47300ea11a2638c4bf07e612e2637c2b512b131b67308a4c8a4324642904c6b924a2ac2634c83d1065269e6d687490eaa269a633cacb159208da5b5cb2b14fa2dac4c44a0584da36a24a4c56f1409251e2ec863e87b725244a38a068707399c734838307b531965638b06908b20dc4228b388cf319e419a4c63810a0422630c2df04ba03d412b4c5f8b222c1a62ec2df04ad166e270859a98b709ac1328b3698b30d942704b1784ce05a458b4b5587922d541e24c578f961f3419a488f8b1e01541df46f38de6223a62ac77b0ec5314e3e189f098a303bc076838e989f16542a38a66989b09a40428be098970fec5584c499202099c3544c479b9a0b2c6e543a7874e35046a44c459cfe0fec73e4c4395962b1c2204c41863211cc0bb83c68e7b1cf43a18338987f2b2c2d58ab88a2314440b74c3d81160b1c11b44f796520ccc4b984f69877021c07e80ad088530e602a84eb077d30de1038203166d30d635e864898670cdc3308089186302345d88bc5017530be697881113623572152cb2b019a0aec1528b2a95e72bcc3ce4c2d95da1f0c5648abc9857217c394493390be24ca614c3a510be20ca613c23d171a041c2704c2580aa07ca611c08b046d30862628b36983f2cac15b80cd0c052cb602b86e094df2b1c4888a7f165a1dbc537450f8a1e14445f34c1d9e5a1ba260dc23d16be08fa437c0b317cd084e48c886e841b0834109850898330ad43404c1788862d7c2224c158bc218fa609c8cd119e162a5c5cb2b0c062db4154486f958e2aa2435c86f10d6367c6d08d971716362a608cac9140d303e15b82ac97ab004400a83ed063e138c2344aa995662f5455d4a69819a1eca4b3ccbf192e0df244ac68b14d1224e23d847711c6259a448c8911129136e26d8894892f136c4494425884a125a20ec41d1ac10e9e1d38d62912b2aa444a45cb95523c42252c5cb1d723b3a24fc49f132e12947284c0d893e3932556c49f1c95172e2e58aac89b33b4c26c4be781b22f9a321cb2f0c85302e27184f11801302648c8b20966b2b2c59a4c0790b61cd4393492b8c5224aa472c8e5165530163e386bf0c91254e0c489528a37)) (q (ReplayFast.packedGroup 6 0x233446788d11a8e2ca400b83d3007634d40368739030205226a3c66112d2026c19b8165160a16426a2c0350fc1350e15a818b173534de3898504911b1d5c7298e3f1a5e2b141d3886519fe32a42248c2f19fa36144358db5077221cc43c887b1d4232fc21a8a051b7e10944dc8d011d363ab444288af17ae2fc444b8b4f1e3e3cc441885cf06de26a42e2875f0dee3cb478d8f0b177a34c4446882f0df220b46a086c89a0f2414132826b025e15cc59b44a183d21282572c59515c9018e1e3806308d52e2e46884f116ae263c2f98595056a062c16e84a11736057c0ae8ae50d52062c00189050aea299c35788bf1052341a4c7c319079a0f1a254c98f117d05f659489b5008612cc59582b503160b7415488bd0be6231c46889a309e218447648f170cae34dc2e08b2b03160ad416e84a117363c1c0ae857f16ae3ce469d8d4102f912865ab820503ca0804254826301361384250833695cb233c4668ba710be27844e88d09074a2ffc53388330ef620e4572421b82ba13820bece3f1a5e2b141d3886519fe32a42248c2f19fa36144358db7077221cc729875710f22a746e18457155a397c73a8cfb10f609b46c58b2b056a2034750801700360f4c10d8d350c4628146df84251372340474d8ead110a22bc5eb8bf1112e2d3c78f8f311062173c1b7849b076217143af86f71e5a3c6c7858bbd1a62223441786f9105a1b2416f8b4d01462e2c12e817d043a316a69fcea11d3612f269ecea9177d1a9e239846f06321a9a69bcaed18262b1c55e4cf99b7e1092636c33709c20cf203dc07b0f5d05e6239807502f12f4e18f8468836b06d40ae8bd30719318601d83d3071930d60518c608d9332a45948cbf151e2062259c8bd008612cc46788cd0b22146a259ce3f1eca3b246978ac5074e219467f8ca9089230bc67e8d8510d63c5c7508f391b6e0ee443988c7119e23342598e530742362c54e87571712370c78388791b7e115c32b8425155a391c4dc8c6d1a0233ec74d887b097b3ab444288af17ae2fc444b8b4f1e3e3cc4418885689672bb46098406895309a433084e109430c641e343a198ae1482021c8bd0d92010c25684a1095212cc25e860f074212cc2ca81910afe07ac0f788cd119e08742508a670aea0e441e7860f0be6316c12f885f174e23821d0cd35035208741cb83a1028d025603a85b30bc6072c5328cf902b60ccc03d80950f5d051e1e683cf0be6316c03a88d509c205940ae8775030e051c47c46c980862cac15a84b703160b742ae4043808612f459582b503160b7455044bd919e23342c88cf68087010c45e434f83022cda0e5c31f0611051e2f181cb08e5010e1a08d3716ae164c2bf804316520d3c20484e3136a16540a380431a51051e2f98d3d0aea15cc5a88a67118e233c46688bf18821b2425e82c116521af410182db04ca257c354896905f6051c0528505103a30d269ec5f306822d5c594840909c626d44828d3b0cfa08044af82cb0fc20b8c29f80410f2e1fc45ff46c98be609ac2c88969014a1b2269dcd3b03e2252c19b88c7188134ee35488c7188112f61a084bd14ca0e3a4a3c2c9128d34e625183889a6f010c1a788bd118e2d5c69483410812138c2f98c6f05ba3104251895f0d5200ec1e9838e8c07109410fc9b91a01010e1a78b2b056a2a84301821f096a128c02181e9117a0ad420484e3173605740ad8be7063e0c2469a84e100ea16a42f18beb14c934d61c88b51071d34ce4aa833695cb29cc54d85bd15ca28e24c1c5e300e90d3e2ca8191130622f446688cf069e231c20484e314ce15d469985f316ae07bc0f58c4112be252c62484e100760e323bfc77f0df134ce42f8ba711c1260e0c58b2a8eb3225c5a789830eb11c3e15a870e9a633a5c754847f1d7934b616281d699331dec5f247658eca1ddc64c4d2b8c621a3a36fc6df0665314e5668c529a532b1c58e4d278812131c06684b89a4b0b3426b89469a471b64602486190c21d5c4464d21905e22324e9c7bf0f820cd2077c4c7071103b607780ed0711162e2c589d29a3f257c3544d1d95da200a68dc67f0e661f92273c409098e139a499c7d31265344e2e68d129a330b5c15782a89a2f1a4c3f24d0f8fa2343a68acb2b0f221eca689c87d17ad34460a986629373394c71f87571371343e36d8c348e1f0b943874d0d86f21f82685c897169e342a3fdc6e910ad123e3fd8a388913123c244833698cb05ac19944899d6a122475b4a4b922631924f4ce531c92396c525479d93d21e724eec9d913b9342e78f8f0b183b3cc478d8c1d10ad342635e89d29a0f24244884d0582b60cca681c24704961dc453f4ccb910e332a64bc5fd0be61a32288c15b0a21311e165884312a92f0e5e1872c988b056c3d84bb995ea0fba4b6cbb912da14125e9c4e1072e01d2021cbd3165500be017804297f32184446480390060cd25e9c2b105ae0aa23d5c0350f560e841c64a0188fe22a236fc40f0dbd214642885c482ff0e241c6817f17f1265e020838c8e97243c4ed8c0089ab0b2c15a87b2886b359c64b8bd2870b311464b8d67188e13544cb8385086a1d2c76546398c722802535cd67192e29aa3acc6390eb12236622888c877b359c64b8c4707791c0e64b8d670e0521ee622887a8b9b31142e6402d992e00b2265cc45192e359c62384ca90c3325c6b388609033) (ReplayFast.packedGroup 6 0xd1e1a389ca9353138469a47e78fce11cc4f984f10e451d7e669813119a11c461b78f0b0e2226a22e2c5cf0dee0dbc3af849b0b8a0ec2651c03d09ae15cc0f44a4981a6292264cc2e505592ede0918ba9840a01b25c7c7551b15260e4c186f896b702045ad4b6195b62c5e0ee815f140d10d66548b291a5e32fc547843484f700d41c642779b3e368413d827709c120ae42f882a93eb080c69649b98b963c7a4d2c4e30682349a4c1c79510591efe3df8c9892cf38fc72987571a41251e6a089b10de922de69780959a8226c404a48659cb606d23f6c85f019a14ea3e8c26d1b511f062d782368f570fcc1cd84728d9f00dc0ee42d985b2157235fcdc308ad1ace3de883d0f7100c62c780308cab183c262894682d32c5c0b4462f874a299a30bc0750ac301945c744ad9aba33f20f4c1e9071110462ba8a6687d30f3409343e38baa17421cac50908e505be0ad816e85572fc475e8b4f177a18e2120c411194507c604d826283df1afc3e041b59ce23402018c031118d010e01e8b60806300c402188cd119e164467b4043965606d4021818b05ba2dda0dac8bd043a2cac0188043058e165401e81b509c60d040668617098e03bc57c8d35152a15d41cb83cf079a1fb40c882730aba325c16a8b37095a233465d80750742071469941b580862cac018818b036a233a0f4c395070d06d676487571c7e36dc7298f651a5e2b141d38cff10ca3ce41098d8b04da0aac4368967077230bc4398cfd10f2361454e8dc308ae2ab472f8e7519f621ec3178d01137210946df8b89074223320bfc6cf0d6500c64638030822f045c59b414787d22442076c3e318b502564068622806300c445e406380e602bc59f403191a200c40c88095008600f4163859514ce15d4692838d073a164c0f78b7d031206340e9840f02ba06d427085e305022694532403191a2010c2c9803103e215cc0318409098e138c0a38d3480c719542ca80430b2600c40f8857514ce22fc1ae82c70ae62d5c01e8d4b00c606ec69f406383ba056c2078333063e051c1e34031808602542bf8b570b2600f447580311a96263c03185750fc234941c480ed0406235407484831751018e021865516ae23ac6a5857f0b2600f4163859514ce22fc2f984a103ba075c0ae857302fe0e5c1e7837709c2316c042809b12d2018c3e880fc82ff134469a41478afe2d5c2c98397028d0256021803d0b2a02540c88a6711a215d42688388812b2344021821d012a07c42ba824116ae087401e82c70812131c271860f1a6a263c1cb83cf02fe07740ae815b09c207a46a642418caa1654533809500862d5c01e82c7117e0d746a58d4d02b634fa0f8c03d116e1f841c4838d081e135c2668397079a0e740bf41e9818e01e20bfc8d5130630da04ac345008619545ab88eb1a96263c19d8095043a00f40f885750fc20e240f481e50406235426b817f050a24044668a55176d07c60218655068a2d5c4758d4b067600f4163859514ce22fc46685f3094207740af86af03ae07b4523815d0be62d5c4c7821d048217cc2bf8b5703e20b6c5ac85d504d61584694848304b6138422983c6848334a42c886a91212000c4884095807a0b1c30882a1048215d433e88b70f56103c46887ab043a0e341cb839d012a1382120c6290c2215fc5ab821d007a0b1c2ca8a67117e23441ae8d4b131e27d46a6815b1a86079410188d5129e2d6404285ad050a09023d5c3450f5535364c78333081e072c18f85b3078e01d446a84e102ba077232acb2b03162cac021865505ba2dda5acca6516b1195645e88c711a22d5c0218b2b031627d432a840f02b634fa32acb571656062c3148043058e17cc16e879b1a9612846a1815d02b619b418f80750ca9352e278839d1346134c69a4d3f858e2e6c10085db1a7d2d665ac8d348f831f044fe42ab965603041554d47879a0cf269fc08b09a22a5465c47d18fa2342269dc16b0eb534de11c8b75047531265f38b8b82b6350a572c6231b0127a604d8968911b25a40a986608fe332fc547849c8f2b188c40b472187e61c4e28486a68e233c6c2e28f2d0dee1d7a317cf171e0e195c69f462d8dee12ce3af85c4869f2a6c53341d99c92396a0c0cbbd1c8e3af472d8ea902fb39c46808e9482972f545f3414993d23402021cb29008605f43ca88d1136a268c2788b57117a263c25985f30b2a2b940a4819103de07ac5338c490aea31820a4cb29008605f43ca88bd0eae394c71f84b3136a268c5c58db51a5e2b141d38cff195211246178cfd1b0a2b9454e8dc308ae2ab472f8e7519f6362c32b85f311a213c42508b570b26233413689b11d923c5c2ca8f3902922ca4021817d0f2a22f43ab8e531c7e12cc4da89a3171636d46978ac5074e33fc6548449185e33f46c28ae5153a370c22b8aad1cbe39d467d8d8b0cae17cc46884f109422d5c4c785930afe09b44d88ec91e2e3ce40ae8f07151e052c5948ae516ae13c42f9815d02be233446788d10b2a2b1c2e085911a76000c482857514ce29fc48488be829722341758bb501461aa4270825d120a00ec69a806d04ca09ac2b9834e82932e6c16582c9151e05240a5862f0c5a060402081d90aea299c78388bf111a1af469b41818fe21f941d287110a7d05265cd82cb11a213c44c78b29136a052438987210a0a14fc35e88be829322f45cd82c10596)))) (q (q (ReplayFast.packedGroup 6 0x267a6c6c5f102e2095a551c5f1154533261938cdf19920f2a6bdc83b19421eca1f0c56d07c134962b48d24938720444e188229a631dac50345c59d4234c44578bbd09b2171241bcd890d51202e6bd831314ee2b1c5078791101620dc42d88331619362602683d316dd202e51f8a4114ee2b1c6c489d113c216f442285031015362648c870714ba168a6c3cb29108624ec3be89109af735ec594884312761df453b8a6e9afb067c1994d7b898e0d5c3128d7b025a170c28c897309c612e26bdc40906262b1c53b8a0702be131c1ab862502aa35ec18789729af7138c25c4d7989c612e26bac7c910761eca6b9cadb0eda2f94363883d02e613e412f4d71907a1eca6b7cda908ad27ee3bd8c5513f628f236dc4490db632aa5e4ca3b179228da627caad189d267e72f899e93bb217c4ee4d6d8ef628e26b5c7d315da2ae26b4c7bf17fd359e73a88529acb33143aa86629ac715d45034a01899628026b0c5890159357e1008b9a86a70d4c0e5427b868a09ea155cf0710563ab44418bd70555353e72388659ca61d5c4324ab58fa62ad21d8c07b06650dbe1b783b09a4f20f44194b8f8be6103c2e8442599e62e3c2124d239d7a13625c1cb2b05ba2e0a5efc8390a09030e0618bde854b2cac0cc82a49a37303472f4cff806e1f824cfce75133d33f675f84d899f719ac36f4c9d892e3272288cac7163906560ca85108c97176c1fb864a99bb135411b4b6d90563532598c5f316612d0e19a876d140d0eae595819907562db46a748018b122d0a3f9c5f31a7512361a5848c8ecf1ef440087f289771d9c3b1446588ca12ea651c0350cd5327626c8758848317cc1204c9997b2326239eccd30e7a3342634c34117bd317e1be880c989f397c53dce751055027604e87ae8bb32cac0c58a7a89af176426b8bea987700f426380fe97bb176c045823a97731ef46344b438b1e02b2577c18b1a9d1c3e0c5870e95b33c3478d8f331062173c1b783b109661bdc7978f0711552b061fb839b08dd00be01783329493012c03644bd905a12f23e8cd771afe20543e849c59d5e3b02331cd770dea09b4662428193b6268a13fc28104fe299204bc0970cc527065778abc85573a5415549598b9618e249fcc13168524ce26889c090f730ec594458b8466088c2c54871908624ca3b2c7c50ec9127e438849e87730ee424f487390e221ca24dc3b910e50dbe1b7849a88cb0dbc232485399f621ea416ccfb1d3520ae67d8e98883b107467f43a7874e33fa22bcdc508ad208e6af8cfc903b0d0464e47dd924a317a3e7c82b16551ace3598b2a8efb346c594474188fa17e41f984e301360c9c23a46f990a62b6236dcd27165507be48d81ee8cab15cc32a46c18aea313a35cc7cf0ef624fa209c057082510661948418885310a469a4197832e2922346c82d0df116062ed8c3c8a0319641b585bc815b02b445e434d85960aec3d940ad806202b4575868c809f0d3402744a181061ae2184c77b177102b605688c680f7024403d421b938a2b520c6c18b18dd05fe0c68189066503b656086f8815b160401e8309098e07a40568575068234d454a8ca300620b1c2ca839d07aa0d04263803d0afe164c5338999032222fc07688cf119a2e9c3be86db02fe1b043a0885f13ce24443ee850081db03b42f984a112d22e6c04d821a85573b0475482aa8fbb1de45ee43098b0223440188309058e276c4d184d3152a34d41e68d5c8efb343c3be4309807a02b40188d2313b622fc4d184d306111df645f8d60809f063402746039046180a34fc089017516062c089590b26358c4c987dc8b0300c46b18cdd015a29543cc87970b2a264c5ff8b290d7a300c40e85050b0224f4399804112220ff45ee868f0d3e1df417e86ae99bb2ca405680310b2a33746b0cd6114cd33765948d0f117d2dfe42388390b7925664ac8d6295b3271456c4959965202b441e86c70062264c46688cf0dfa328402089591a460e924accd2d19ba2dfc3d9818b09aa25626b1c0310e962ca26b0c8cf119a343c5d38bff18aa1dec4fd8bdc9a1b095c039825e86ef0ddc6864c6182be2e6a5bac7db17fd2d1e6d48cf283c3078450240ed81da19823eecd2d0caa0d0463084bf0bb60c2469a804103520f3c1e68c5b1aba0b2c5ba8b470df9140628089110fba0ce26abc5911495352e357870382be08da212c703084934e653a8889140d31364ed89a2815b22f40568b2b03160b745c1cb2b056a2a825bfc4b51a710c2669688d1071102b60188d611aae00f459582bb05ba062c018879b16ee0324062874b13b6231c4d184d311a20e3c54a8d4b06120e5c5ab83cd1ab6134c5bf8bff0eea0d7c2708089170601c405685f31ab10c261cb8b57007a0aec0c585f309422e6c0ae815b09c22d8c2078c4d0b5a0c226b0caeb0da1357634385db1865356e2f98d1e9ab3103c23a4d5780621d2c5944d5184b20cd26a7cb2b056a0aa25e1c69317861a5a6a6c87d1d5a2f5c7608bf10eb33c5c78386570eb134fe3118814905b2064136882c9097212c5944d3393b6268a2e2cb4f1e163c7c78d8f311e5a20c42e24d2d8aea313a694c33f03951f7644c88870fb9267e67d899f17e10dfe1bf84d887530ea467e4c2f985e33f2680ce731a01349e42f86b2934b18a44d241e1971e36a20e2c1e1038a2cda4f9cd411362107a30bc61708e5) (q (ReplayFast.packedGroup 6 0x15b401e84d10cce0d0c5708b11061e2572714c08b087a1104569817518611fee7968f650ff50a96595862b054930767838c1c9aa30b2c53e42f785ee3542713c3130879061e1338201030d30767858c1c9c4b0ad466c8c329be3210c6238df09c471f245648ab89c430c440938177182d307678b8657183930e6187843c8c7f0d5c31f4afd809a07da31fc5891871184e309863e8933177c24c8afc9c3f15b45ae4e1d8bb60ffc21e4e1b98b608f270cc3cd071e23426ddc63303f601346dd4e1783f6016c0f94bcf8a7e2f3c29d4e1596fa07d2709c0891c2311f42204e0f8f9219ea706c58f00aa2e5c4474e0b8ada010a245c97309160cca704c4f109c61e02703c77315920c326e8cac71ba138161fd8919182d380e47d8ab3158e10ea5f9cbf30665201e0408806956b110c21d83fb15962ad412b85fd15752ad65768ab49c031dcc5648a0c91db0ca447683be9bff138413f8dfd811234da6fdc47f1d8137e61fa830f088537de56585db1571376615a86869b7f0054008840f0be611a26cdc4f10cd22d5c1e34c23856e176c6114cf98bb62b4a4fec7d713f930063e18aed15711d4e3a98e8c8d0b22ac34241e183c21f425aacdd319f12c6644b85c4862b05940fd8107120101463e48b1880972d541e1804b00a20cdc18a833297fb099c6cd4b4186262b42320c0650c810d362c4834c8f830ccc041843e8dbf02246ec8d3689ab2464600434d917a189c595834d0fb61f645ff434d8ada23443138cd9069a1b7c0c78a610ffa13541718b411aba0f341888dbf04f60ccc1ae80830f8206e45fe81fa9b7f007c01088bd1b7d335e2b680170032335a5a4c4d30a1210fc222808916912ff6467815f02e61d8c5fe43d787ae316a66ec0530c650bce0af82f319b937d623c831913dd33fe67f83369be71e5c3cc85669be3241419b4ded814e376264fc47d015211025adc8e312650d363138b5b1bda063c1898b2b0f92298452b8d75069a327c6084c0f82ca303a6f7c56f1b9127a603189e89bd308046f44ded8c4e2ca459587c91ae229826f5c567185937a60b281fa96b7189c59587c916b6234445e8b1096b72ca45308d70817f02f405f8b5b0665379e17182d29bcb2b24583c925160d1b7e18780150022004c5d686de9bc70b8c026833710be196a6f0c18f0b12349265cc3111971377e2ca8055077e2e5e5cb83c09a6334c45ff4ddd861e072e2ad81ca9bb702245d88446815302a4037846e8c9f2cac15d864e97df0ccc2ad8b4583422fba21fcb45087d37660578b451bb1366642c8d411a9236524d3cd7f153a36644d34dd9815e029c21f4ce98d3233a26ebc47d0132048405d4dd589c60c9c03a4221965200f411081aa9ba7112442c8d49095a360424e81e10c45215e41888569ba324645594dcf92be16243c1816b009a240428486610622305a6e6c9e31855372e50f8f169b93081401b8b169213242419c44258dea1092076cd8b01d9371e2b38ab29b8b1ef4470421581061eba107cd531aaa08541074dc382ca1d6a57bc7d315ed37063e98ab09b7f13845ae46a1924a1a826dec85b167131ae5758c6a9b730fec23c8b3c9ab3142459e4d25840a01343194ad593662b52311c44910b23524256880d0c461f446bb86f504da33ca664c343024925fe5638ab292771644494483792be133441b48f1951a182a382c1710e09202e031825c8c1b0f0c0a883be8b3b210c3d9454b90be1f4c6d145118b222aca092c1251232146c3ed87d917fd142e59482c7187513361e68db8824b049459488430efa24ec5638a770b390eee48c851084d7173443e4125901618346de85f312fe18645d6826b13be23b447988f11166349409282e30776189454a84d3134624621ddcd5b079a1cfc2a584cd00a60eec28580a10dbe2d02285c053063217cc12b8dc102d612046ac44cd879a34942f9860d0b1233246df426b92fe2eb430c8dbd0be6202c2c48d8904d60b8c6ad83cd06322dbc1e4805309ba370405086df168109ae4bf862712c61f6c3ec8bfe824b256c4b4826b04fe316c09284dd099a2a5428584810cc13706306896918b622f4692497f918e192c6de85f30c1a202c2c48d8912fe0b8c2f58d5b079a0c645b783c900a6137433580a112d2316c45e8d2492ff192c28b851912fe258c46788cd0b2136fe18c83cd079607cc26e817318b628dc4b48a47089a351a6dec9190a2134962b283d10e7d18363068d2484ff0f341e9827e9a9f353c1554dbb82ca0cda1eec66107ba316a607c18f11aa07fa4bfc1a30cda0b7460742d785da17aa141c2d712fd09fe141827e9b730c641e4474599a61d146684db382e628ca2cec911141a332c2ce4db194ca1a2c1c84d179652210c68b45218f921482405c80b12322b1c55987d90fb62ffa6d7c5f719c136a63e48acd1565369e39382c3028d30c63308c31066d369642187b29b47210c419420f841e0cda6cfc2e305ba367a6d0c04d07852da653b8a069227244c5b44d9f90861f7a137c26f14c9367619b84e1009a0f2a25cc973098e12e26bec7c914950a164ed8780834f069c6be4283850a0a0c19b4d9b82ca098a6cac9b10959058e5658a06829f053c0b183c4986302146184d9182ea198209fc13f00d9363e02b8b6e900b20144cf4147947e29040a345eb8bd633824cfc05700aa1c8a3acc759155a) (ReplayFast.packedGroup 6 0x109431142f385ea0bca4b6c96d165126163e98c288917122c5944485890a374a4bdc0111689245e48c8db8922b20f462348f1890a2d520e5c015039523b649289c086370c6c59448b19526377a42acd751655201e6b88b2a87c30d0c1f044d7859a135a3f7cc3b16511eb642f8bb8882315b4208479f95722fb4559477d979e2caa3b7c405100d1bae0438dd68d4724c44fe435986b2261a341c9151a1d19765d88607811210fa2cec021003a083a235c5f908d512de0c58a5288d30b8c42f825688a30c4423c8c1687b724c44bd4371863232ea190c9e11522168a18dc73517bd0c1e5658ac901162c52182c56712750be62fe85f3156d0b3e2fb85e7186d0a7e2848cba80bb0f2402e83be85132bb43754125804e0cca065ca85158638aa05bcf07051100fe46788cd007e0a7c0668b291336264c05b8baf0e661cc401f8125059e02dc065803f095e266c468832113fa38b2167c91113fa2bb46b68bfe853f2cac3c8845085372cac3c88d7a82ef0294382403f91a2266c4c980b7119e233446380cb024a29dc25b88bd053e128c25584af05362ca45d7817705f2299c2c882cf01b2036c6a882dd0b12068c37e8b2f0ac600fc1838acb153e0c142fc831a860b16243998731060a24440af8a3b06e2245a183c2dd157617f441b42f9965216441678699174d05de05b88cf119a0b3c4cd80cb095e12dc25588d115662ac40bb8acb0bfa2f9c1af8bff0fde300c052846907b62cfa167cb2b0f2216446d2429b94ee03340638b2b0f2235ec2d0859112c622c432e808b05c60a6a14fc0cb096e192a11ccd7b1655049652d80b7133604944fe8c1317fe1dec2f4412594a2233446780b71326266c0928591165603345948baf10aa032c25b864a824b294405b89931336049452d8a5d118e266c25588d111ce181a092cb2b019a2ca45d782391522049211ccabd1c5623c2092ca8d0f41032e46388cd119e12bc4cd84ab0946234406584b7160204942878a7719d216845d341259602033459480d7132602dc5d787330e62036406d88c7117a23344cc84af133612dc25584a311a204940668b29175e1cd439987370e6212bc25584a315ce2b744c2823915da17f45758a9f1676299c2a8854916222b246ec8712847338ac2db823916522ebc39987310a9229fc488876f163e1a4c18983070d060db43d686fc8473299c3cf8a7e824b049452b85510a9219ac5888a6f156224445b98c13147605cc17c88ed1c422ffc02b8661053e1c8c1718900824b22f44688a7716522ebc3988733174a2b2c53385a10d321e7c16e82a905961bf401f830481972cac3c885911af6114468a859d16520b3c06380cb16562344092866b15662b2c04582390ef90b3e53b8a670b2a1a8c2c8851111622b2c045843d059e04b4059897286370b742c7845902e20aa412f82b90cc209fc18d8352974f0b7415a82a8860b1ccc3988a6f1222282c51d8313060a32141c78c590d252e9655d866b14ee29fc3cf8a6696770ebc3f780a505ba2f546458be6960329442ca80cd1652264c05b8baf0e6a1cdc463899b0956234458085b915222a343d08e2b0b6e2af460982dd106d2c064cd8993016e03345948baf14a2215639a873715222a343d08e2b0b6e2aea3d0cac318fd1e7e3cf87a10df91fb62ca8a66862f0efc0f98133016a2f9a0bbc31f11e902de05b831702ed0a6e47f843d1c520c3c0d38b2e82ef05dc14d896305c62cac4cd88d1118e233c466879108a212ac303c79114ee299c4948595106d0a6e0bb8b2b119e23342c840b78c0e02dc0bb8b2b05361f145ff460782ee2cac05b883b1a2902de05b86068efb25cc096851b0879181e0bb8b2b011e12ac46888c7119e23343c886070b2234542ce82cb16522b4c11d897304d204cc35ec4e106a51a8e2668d891ab61644473460782ee233c4668b2b13362b2c2ed851088a32cac5d28ba710861fb459440b782ee02dc2ca855116561e4453b8a66816f02d405980b706be05dc595808f095623444638bff0f220a6c3d9853b05960b8c11f8e17099a1982144cea1115e0ed464e4239816602dc5958ab31562258c47d8c430bfa10f4351817505c6378c321417782ee2f9c228835f01b206840668b2904720d7c59486bb17fd08e611c86bd17fd08e605a80b306be023c257899b09462ffc14d88ff088210f411b82390d4605d415c82890a022d5c2c9820d03f914060fd8e17191911460bb8be706be03640d080cd1652023c257899b096e12ac25188d1118e2ffc14d86bd11fe11041ed835307a62c0428443db88a2114c2e88ab115da0f5616e8b3a86a70f1c5ab83c882ef12bc25584a302ee231c06684af06a612ac25b899b01b603640668b290d7a04cc0008999132623441d78bff0ed629dc59486c50d5e0f6c4888d870efa0b2c42a884d0c0e19ac533859515220f241ea85008c0f2fa45098a7d14cd0d4e59486bd14ee2b1c698831306a505de70e8001011e266c468812d087a110c56588c70c0e04cc28b81a30b1232b455d8aa9079201340bb82dd0bfa11f42848dbb02ca38ba303c8cf0c0d387618783528c0f29dc0478e1d15762acc14d8607075e28345098a669c5f041c12f4e2d97ce0d7c5ff4321861e0c82715c8550f4d0c5e25b88d107c10c2e185831686e30ca4191837107912c4600b801907a6199c01583c292bb))) (q (q (ReplayFast.packedGroup 6 0x22f4148854902162e3411b84e100ce2d74012866a878b38cc04280f10522008400c874b0bb6042c64a421b804200740ae88d51a8503c6719829d05220f142ed89551c66176c14883c50042006433c808510860a4414e8e33078a19f406c80db01ae19ac07882970fca16a436a891110c6216c10d893c8cf3042c330823c843726fc10d45a98cfa008400c86af02be2084357876b06ca2b2c2d48ccb141e196c68b88810d0619e2410c661047919f62ba8a770cf91f961b282490e661f9442f865b02ba099c2d4823c8fcb2f0c02b827d0dc2345c3f285950cfa20842ba8a6684372dfc10d85bc8f3f08146a143ef816a04d21e2ce330522176c1ff83c5171a02cc5f3812d097e376a1e2c4b5078a22f425f831109c234d21e2c0d901b62374575866b053a0a5c19b800313522f9c09a81330f3e05cc1f7804d078a23a436a8a388f3f0a5c14e879e878b16540fb864107891b5606b80850daa2442474c82711d126a605a879e91d3300c53346d593b61b523cfc205188d1b662ca8e1688b3164c22c465d82ba26a2085c0b31c660a7414b8291117a19740678113021604645ec8135029a04cc47485db0db2231c3cf835291d32c34350465d8cba2c34350479f81f6138236ccbb1011237b405d465d816638cc14e82970522176c32e84a3095e12ac5f3812d0266376c46380fb1c39197632e84d31899197671985db02be0a74148865d00d6019c4748cf904760c4c1888ded066e300c5058c4d0006276c61180848cbb38cc0598085053a0a5c14881351c7a0cec013802507ee0a042ed879f0622197436c479f9bb61e7c1c74e3d816604d471985db053a0a5c14884e9066604b46ed80fb1351308e3ce896f1222216c36a4c038aea29dc4824b09879a323236cc6d90d822c2236cc79f07150a064ed882710521e5c5cc89230db2300c2cf8280961323540fb479f81f61382142ca9b0eb903c60428e330522032406680c501ee03c43cf874b0bb6308c0598333081e30e2042ce3305222ca406480cd018a1e7c04280b31845021659480c9018a0a44066879f066605340968085121e022c2ed8b08810b2ca406480c5066604b40a68135019a0a443cf8e33053a0a5c14282810bb60212329c0fb047e03d40838c46810b39040428c5101f6309c71e86529c83134c5698a951bb600f46754e3d81ea311a71dc575007a0e22423c08b0bb630e23cfc92505022c342698cf70f3e2b2c04585fb01660ccc0a68c388f4f29cc42389bd15861e9a71cc7d918d538de3ed86a09c6b015c2ca81f2978f283c5e38a0a9c5b391c7164e339bca1f22718c7730f6d38661888e189c5f0a5c3d689cf1c55206640c826d19e529be3cb87be90df095c12f807311a90756066829d052229bc4b681d5025a21ba578c3111a691e76578886315221e72612c595184938b64328e949c5723740348d8c9c5330dc5cd4e25879a0f4c61946239362188a710c7d1140a1eb46c5472189c61c8270ec3410d7938462fe8c3e9be314044804de38f22368a568c02716dd265e4af8b29132e26d42698ad11bc60e424cbc95f1be20fec48c8509087e023c04486fd09c2265a6f8c9291346347c2788319079a0d4a6f1c08909c104d609a80290665377e284843e887702bc21d4ce582ca3392626c925189903ee07d80b9188d25b6537896c9baf0e34020873f0f75374e4d1893117fd336e4d1893117fe336c3b14dc591aa07da6dcc20515f92a9e55381d50a120094199806b00d22cfa6d8cc0b106d369618f8d9a810b02142708c509b0f216c41947fd85c60b743fe4d7b8626283a6bacd41165232a45478cf492b32fc45de84db12b135ce2ca8a9316dd35c62b6834319b118d659587910c6935b60438e109aa705244b38ead0b8935465ad81d69a2b05ac6594a09862624445044d0f81362cfa666c56d0b1233646f48712995b2cac3c888548db71b6c45b4c9d8ada08043f04c8d86220e3a63fc9190a3531664718c4687570fdc284847486a32cac31383aa8337066c1a889ca95130ad446c40e99512281a071c0e901c610f24bdc0c9006625ea623c1fb16ae07f211ccb2b0f222334467823898532cac3de8c28875f23341d78a6698771b744ed885f0e5130a659587910f9d2eae3e98baa8d33159c46743a1919a233c1d040d58f221a6406a41678a02059c19b475988ae1d625f6c30706652f7e5698ccc97a30fdc5594bcf95921e7a048c07d01221eba3b4c00511a913ce279876892ff24644bf4bb98ada00f43a74ba7959616bc55c4ba58812312a5c7ccd30e723342447c4ef064e223a5c3c1910b2a3492186c77314ee0c325aac0a50dba096a531ca63066d2d4e25f8b52968b1f445028ac91802362a038c07112d12cee1f98e12965f2bac5fd8bd115612c460b98ba096032ef423f8ebc8d3f026c34f4ab789a2022c5684a9f9b7e04cc5c74a99856a0ab2542c7c9107a241a4f5ca9913d5187e122822b02be2682272c61f09c927ae4f585a2949f160c5274a6f808213fa52cc9290acd1396272845880471f84011863293af17cc35346cd93ae0cca35bc6b70d9a192252bc2b714b111ae193846a94a7007400b83fb0a122cfa125c24d04961cf24fecdd91c49107620e8d53074e2b146978b871aa9272659484d113910ff602083fc93831f146b94993907a37c24c3c3431b61109642f8dc485eb) (ReplayFast.packedGroup 6 0x29dc01e8b1b15c202cc2708333025a1cfa196c501117a288a17bc5a3165205cc391872913ce015c0f981fd020e231c45e84e1065a22f4498892f05ee1b04468803d16b90cb646789a3161a104c196869d0a3e21145638ac3139121162a88b29156628ac4d98845015a00f448b4a2b8b622ca44e48ab714e635ea511c0c50192049414e829111a20f344fd8a670a920c4439f49fb8aea2c6c39f80b3025a0cca48bc31311d11da60b9802505420a7414b82910b2a2a345488a93184a288c71a86d903e6009c67084690c3e070459480c5088a1c8c05282570ef61b5c5ff4445904a216c42f8b45120214042228acb157e2b0c2fd8b3901660cb419989a3025a245a222cab9157a16c41888916838305cc23481fb0f421da4412885f15722af45a289010b62170c48c81070a020c6423c83110e26351c22284dd0382133c62d476982e61c8c05282570ef22c7434b8a530ed1187e14b829d03f600940668b29081a187c27181fb10be0d045a28901020e1404353831913f5187e39180a511c62cfa234c7270e560294234440d8b861034494438382e60494012829d052e0a442fe85b90a5628ec2ca8a8d15222a4c6128e350db207ec1c180cd165224a42068370870717f42dc8e231aee350420e8d83052e0a740b98c25197e0df46cc89a7001621ac5498e530db214ac0128ea11e0e0a8476486d11d1a11fc30f87d90ef633c455c8d8b168a257c5c483830a12115c24f88790b9a21f45eb88bd1c7e297459a8f3901e21d6230fc61f119d0dc627185fd1c4628ac61f8ab90f422b5c4af8c330a120dc2515c4e3104a1f4c3918341168a24044af80a50cc20c6423889fb8ac20f22494cabb15621e8441287268c3f0c1446645e995da317221ac9b513450c964d789a285e717bc5c041cb9a2a2f62092c8bd0eae38fc68b812910b20e9c0058ec9004a0a8414e829103963a341798991117a0a841f08d1703963b2414e829705222c3447f88d1118e049453b85a10b2a36246a18ac9064a08040ae8d4a864b134c7128af11865049610d84d305220a8447f8beb004a0a5c6a18ac9024a10d406980cf09de028c49484bb064a0cca21acf07004a3a8423f8e8d0eae394c71f812910b20e9c0058c2f1b0a21ac5648d77134e21cc43c85cd10fa2f5c10d82a107c23ce426982910c9638943ac8d35086a0c3c06480c517d90bce4d183fb060624c446888f5074a233c4638bff0b22394c1af8bd90cda32fc5948ca901e236646c28d8110d61d2443988790b9a26c41f082f31e723c1c0128ea108fe394c0948859074e002c6c2886b1b021d2443988790b9a21f45eb82a114ee17a42d08a2b0c961d62179cd2f1e723a843ab88c71ca6388422b8aad1cbe39d45478bff119e23441798a5113f635046a742f39a5e3ce4547835f14ce35042ca8d4f15da1dec3d68c551bee187c1798b9b00ce309c568833293f72bb44fd4d4f88fe362c32588191eca353a632c5950b1216825afc8ff14222d7c03583f507ee2bdc55885fd1c4a20dc5b7845f004e319412b4a118f22257c5698a1117552d7e26984511692142419b8acb16be37dc60b85fd0626018c5438b689a97311c07a823c864b0c7c5cf41258b1e17e419289531b1233845a48dff00d604942ff4d438c962aca0e5c2a1053a0a5c1488ac707c224644d188cf161a2af446888cd136a26cc4d585110bfa2ca406480c506420eec4af88450976103c33681cb06160c4c3548c031b91211656e8a770f221d742db884510b620ca41ac8351b0d345e1a083f311ea12ec5f348f5863e23d2677c5fd0be62ae264ac1650402311a611c3f3097e1142414c90111aa2e6c08283370076075c20888c510520afc1d24b4584d2240215fc90111aa2e6c08283370076075c208882703fa015c15f895b1252095a571c9010f2e10444d48ae304d224023accf65168a1d6258fc5911561009601282a1161a192c63545a9807a15d42d44aa3809a08140ff416782e2385c5518d8d00e6059a571c337137f00ec10281d69353041408381da927b0e9453b877314ce233c5068bff142e32845f249239ca6303472f8875149a17344158ead110a2f5c44b8ec117e22d3c78f8f311062173c23284b30dee3cb478d8f0b177a3af47168ea891d32b8c58f8a0f0aea2362410c5750ada299a3f2c6870ada335c1f483368eef210c3bb47dd80aa2c423bbc79110651b5602a868382da19e62c781f28b5333bc71d44bb82d6253a211c77709750f162118d4a8503015c0b98ba0824f2e34280823c821736245a440f1997e35d2042c4e10b1e36845314025804a233446785910d41009604280f1004a1e6414083c50b5219e445e84e10daa042c2698d3511a1042e34180f1004a1e643cb8923118e15fc2c983c50b5219e445e84e10daa38cc2ed8291134623446cd8d350266133c2648bd90166386a012c8bd0d061b0446883c50b5219e4270829d1c6600944828337024e1324267857f0b26176c148810b1c351a0e34189248dab16a433c8025062223540858d428d0716a433c83c5117a0a7414b84e111a21a0c1888db9066d1a0e4ed8b531a6916a604280f10e95009607880850e9603c40428a77004a1e445338a910eba233c4668791108616a233ec0b503e519e671985db0522042c5c645a9989a1f743d38591135e2afc6de8832804b38cc2ed88d1078a)) (q (ReplayFast.packedGroup 6 0x24ca1a7c955169107563498b28838729dc2d041b9824a00240bb88d10096290c522829d052e033406b8b290d2606e41818a3302e6070c234873b00ae15440f941c3948603345948a4501ae2774349829d052e0a440b986b508d22d1439480570d2a20a4413881b03e6244436081d50d8a308a0dcc009148a035c52180cd16521a4c06c80db024a05dc0258025053a0a5c14884e3095e128c0dc85b111ba19ac51981c302e6327c22882f0860714a429781f300ae11a2178c8d5188d070e46888dd146605cc234805704e2263c0e188250fa6271c39441c382e62b1c55e8303123e24843bd8ae314ee18ba0dcc99b119a233c58f4177824a0024025852b146605cc2dc8a47053a0a5c0bb8931125e233c68e8591168a24044af8ab913ee18bc2a88e170a021424072c3190705012e2ca8a93009616e40bb829d052e03940fb86e103721b442708089079e019428483fb087e070c2f085f7186d06e65b788d082ef2c3455840f3959630fc2d38aba81cb015c026805501c9012e2ca829d052e36e45238297039e0a4414b829d004a291c0bb8b29037224bc49883a507f62a443d380f3016a2a4c2ca8a41147e012c3df8bfe80971f4c6fb82c30a122cfc0528069178a373427084ef11a2012a054c509066e02a421f41b9837201440e787d315ee23ec2e18b5308a2384c19b82c3942225520e7cd1f12be007c18c8479062231b20dcca930b2a0eec48c8c0b11a220da0bbc14701e602d4336812d029a2c340b28509167a2b2c2d88ab8828f2b1c48c838081e72a442ca8a43147e291401282a1053a0a5c1488e350db207ec0f98c25004e03cc14b829d184a16540fd86d91c6a2a4c54880250522033430f8b290b7210341b840f381ca3384234869316520314222899f058602940a3825706ea2b0c58e83fb041a2cfa072cb0d0b721b440728a171522290c51f8a450d2e24a4413882512622ae44ff876317fd039659485b91c46022c1488c3f18962f7c11b812d016619b2004c125053a0a5c00480e501ae03cc07282970bfa2bb4271834102ee1654549883682ef2bb45738add0bfa039406b80cd16520024092829d052e28dc287852f0cf21c1402b8469180e256c39b8827069d03ce51a8a3d0a5214ac2978a8d15222a4c71a86d90c3d03960048125053a0a5c1f78297053a049445e85951b722a44546800902ee04a471f802505420a7414b80e505fa2a4c72987571a8210740058d991b0a21ac5768a9d10e621e4512847f0b2a36e47648ea11e0e3a3407985cd16a621f44988aab17ae29745ff8f390bea22dc3ac40f395da17f407983fb05ed03ce58687a7151a268c4d78a5b0b6e20e442d883281cb289478b8aed0bfa2a4c2ca81291d92350432b829d052e0a445948cab018203142688cbf039e23440728ac7123229444d1894d141d039621a80f3116e33d453b808b19a229e4700865301ca0bc419b40f39a8210740948d991b0a2a746c58a0508ae0a5c012859509a238fc005886b10e63a8478382a11d1a03cc3e484d1011608140dc40f39b1611fc71f8d7704da205c67989231e7215642a483e901e510d601284d1053a0a5c6238633016a05943368509029a04b40998df919760e7c6284177946a0864295852f165238d461284690f420e041fd8931125e0e9421a88250fa605dc3914435852e0a742978679004e009410c8b290a5a14ac1488ab911ba38ac717806710be1f9c329850887df28dc51e85290a5a14bc2918aed03f6385c5a28901020e14041c6c50907070c446a34381961a2af217ec91908690bde2288d1e85e3138464641cf9c2e0fbc6c441b992be347c2848311159e381470140f39b12347a004c8bd01e60bdc09283830ed205cc0128ea105420a7414b8009039e002409283830ed2009414e829702e6311c27183410a3e2d1448082570d6a041c0dc8a670aa2385c39041cf839e05cc5e4877b0cf2217c4cf86d717fd073e5a2890105e231942d08e170a020a0400281ce85e3350420e8ca9089236646c28a9d1b1605cc62e8cbf1aea281422b8a8f1c7e002c4358873188e240408386b504ae2d1476486571e0e34bc4d8820511aa20642448005039e015c14086791e72231c5338f170f32234449181b91d1a1e5c2b38c0a839f05cc62e86b508d21c8c3498827104a206c17e88d11042283450588c715960c4c4cb41c186260e320dcc82712b6267c46a88f3131d002652a85a314da0bdc09283830ed205cc01282a1053a0a5c1488c47040208140dc84e1168a2bb45e485290cf2217c670805700aa00240e041b994ee08141038203040223442ba817316ba06e434e8a7702e6134c1c089a307f624c449788cf17fe164426784c905e21dec5718cdb0632073c07b87128d3b0e44096869d040a08041fd891911c60c4459f833700de2d14633843f0b6235aa34ec8cf161a23ec1888aa7066e0d7c5a28deb1719168e1c18173004a0a7414b8c4704020814390451f89c60fcc5e4885f0a5a201433c40f789da2cda079c2f7024a0e0c3b48173053a0a5c14880c9019a0304062821901e603dc45e8bc9168a240435a8c47020e138428f88270f2e1e6439485670dde268a28fc8d113f60cb64688a670a920e2a17bc12507061da40b9829d052e0a4459480c9019a0304062821914762f245a289010d6a0bdc413832d0aa21b0445e8a6711a2) (ReplayFast.packedGroup 6 0x2ca46548449116e05dc746847f027a13bc5cf85f9118e394c7648cb50eae3ce445e8e3f051105ee102803b0d3504f605b8009065200942f983f715d102de05b83f70012231c05b81e1064200942f98297053a32541948291027a11b4052809b02f60a4400488c7052e0a7464a80b703c2009419485f3027a11b404d832d014a0c045578aa512620e9445e899111a22ffc21182411b7234b466c424189c20ca419b8005062210646368d35114a291c26885971652222c34988e90e522d4440d8dd682f7268c3c084d311a2138469a831306220c3c19b88d51b72013401d8cd903fa2e6c2ba86c102d6057c58b88270cda282c56187290cb22ca209ec47d0be63254194824102f613b4226850911c611ec6dc804d0b2a22f42bf83ad073a336401d84110ae601b445f8b37027a044459489690e721b5c615424184820862196cac7123222f417e814713462ca44688a1b09a6138401e89171a69086664a8c5902d613842ad835283c300942f98297053a325419484e3081201d470e40b79a82107400589b11a5e2b146a484ad1b0a21ac65f837d116e36043a48025016e08646548b290fe2078422b849f151e0a5c14e88c7139e00245178e5306520a847118211181a397c43a8a4d10a60aae64a81710b1e385c244867900ae17e47b28ea10da23a3428487211d920aac1f08bf7065a01ac42f87e685573ce445e821f055502de00480b70f922b245fa8e23060228b449883a517ca0fba05bc297118e009405b8de1053a325465f837d116e3504004832905220d3c57687d310be27e456585091866007c1a183110b3631b44cf8a5d148e123a1a7c41d001626c46978ac51a9212b46c2886b1b021d243e88457093e09b46bb84891e2e3d9472986571d423c1c6c5881719e6303472f8875149a214c43e834f19ee2c321a7ce8d0a1220ac7568ec1092e225c1a78ec917e22d3c78f8c1d177a0ed410f88bc869f138c2578cba816f3d9414b829d118e32547298d41083a26c46978ac51a9212b46c28cbf06fa22dc6c08749001621ac0048329016e00243e48ac917ea388c516834f0f321e5c2b3434f97ca0fba05bcd770fa209b422b849f016e3ce414b829d192a394c1be88b71a82107400589b11a5e2b146a484ad1b0a21ac0128ea105420a445658ac71d1a11fc45e8e3f0eae38941448ec909c60d041a940b79ad6362c40b8cf3181a397c43a8a4d10a63ce478b8657004a3a8478382a1117a38fc7238865105a12f47568ec9110a12bc05b8919192e0d3a206c4e31c390fbe4678dc6873335dc136877e870723545c54381843638721bac50918ee31f21b8c79714de27021a7c4ab118e01d470e432d8e0a01a45fb80270a990c5e41e898506071aec35142bf9782378a144cf071b021d24439875910f2344a140cb0b0cc103864d480e1120108ae70b8cae84233504697862283ab16dc59c8abf1579073e04d8a5283972bdc35c854b0f1e159a0dcc4cf182904562778055077e19f409a406188f611e423b847d0422083432085090d16133c030838a821f043c08a8b9e82ef24645e5412582e614bc51a40c992222f22037c1ef14de2ffa025ca770af500260928009009617f45768a1300de2c3445e829d052e325401e8291052e0a7406080c511a203242688177013613844fd832d071e1e5c3c8812d06222ffc33680b5057d01be0128b29024a00245228a43009617f45768a1300de0bf423f88bd0eae231c76488d1195211246cc86e71b96287c5238d410cae3a8415082971362052c2778cbf01e206e479c8de1039d06e6576841d1b0a2a746c58a0508ae3b247838e53001621ac45e8e3f10e621e417e8e8d0b9a21f45eb8b0d148a290c3738dcb143e2b9c32b875912462aac40c89a31a5e25bc3c8885b1b4505de2688025052e322c336814d025a2cfc54a85088297112414b814b0aa220da0a5cf39038622dc4d88f07004a3a8472984491b32350420e8d85153a002c4358e3f10e61d5c43c8e8d0b9a11fc43e8bd705420a7414b814b0eb234bc2e18ccd0385052e729841d1b0a2a74005886b10e621e46c58a0508ae2ab472f8e7510a600947508f0705423a3423f892310fa20645eb8cbf0eb2034c05185b11a2a2a7c0e5406f91a22ca414e829709c61a4c037805711e60c5c2a881c30eea0094271829d052e0a444c7814b016602d45cd8b4511a9052e2718be7029604cc04d8e1c80df035c01284690e5602d403740e599b21c4a037c0a50295012e0bb81250012012c14e8297052223440dc88c7119a233c2c8814700de03044ba888f165234743028a33045624c448887dd051237ac4d188fb0006070c2e1834e80df05dc0048a43148a049414e829700de08640ea830280df00245218a450e7a32fc0dc8147119a233c2c888c71ca604a46cc812502ee22f47648e3f11a2012c5238d41004a0a8414e8297146605cc1b88173188e350420e800b1b32361443587571d923a84783869309aa11a4746828108fe3ce40e188b718b236043a4887310f2173443e8bd70eb216c42e1843f167e01bc07288d486e32ca465580c9018a33d47838ea108fe1d5c71f8d41083a002c6c2886b1b021d2443988791d1a173443e8bd7188e080401e83711e7215243358ba116ba312c1cf83990c2d0dc66238201040a12246a0841d1b0a36043a487571d1a31643ac85b10b86))))) (q (q (q (ReplayFast.packedGroup 6 0x80423983190151037e2788a3314720ca447b8a47071a31cc239807511aa31645cd80b501f604d435e40dd95ee2652014c29d052e36e401480dd0776009400484f100ce01a40358291053a0a8414b82a901be03142848aed1652019c3298051125e0c5a06fc46f1c2210fa06ec009005203140358069004a0a741488297062a36e427880dd0b72045c57d40dd89e203743e484290e2503764f089d1165213c468885fd0a1211c41948319066e037c6198363024a03747088911148a290c5bf898b15761f641c386730acd03c61a18d88805305b400484f1004a0a741488297054200a409988bd1c7e1d5c08a8be717b20ccc09a866d1d9232fc013812913be216472983c3074e0f4c6cc800b1b0a21ac0788115026a0024278802902660ccc01389df13c227443368b29065205b4012829d05220a5c0938aed162228cc51a8b7f14be2eaa093c3c307a604cc199833b063207cc32180dd022e20dc2fe8cef0b4e2aea078cf39024e3a841548aed077603c474686e108fe051c144850913ad049e1e183d31ca61d5c75086e11aea13842448117106e0a242fe86d11d19045e04d85b90b86202a06ecacb1592198406e8c32822b045405a802500520c6414e8009052e13c46238e1701be35ac1dd85b90b6208040544115816602d40148319053a0a4414b8acb1592049a087c5fd0bd1037e5a28df080cb02cc199402980ca0a4414e82a1052e00a4154810f0b7217f47118e111b72316428480f501bb02e411e406585220a74150829700520aa4087800909e200942118cba805300244cc810f0bfa16e4711802516ce0024278829d05220a5c014810f004a002414e829700ca2d9c27880b517b204d40a683b7197611f46dd805512be15841e5406580aa0452014c9df00ca00242788029021e17f42dc816d052e0fec0a68abb02de045c05a80dd168a240406f826709be138428e83430791019665d847d08f2078c284806508f211f4284805b1b7501961e080651b75078e00c82670456098208ac29d052e07ca087c16d004a0a74004829703c610c4576810f03e604540b982188863317457480b5029a2f6210cc8f711fa28ca0f1c1e304320e5400489df09e20a5c41b88d0872b2eac6f98af68433002427889df004a0a7414b85c300ea086423941e383c60a740048297004a13c4239807513be08620f1c81f001213c40f189df005205b4148829707f605342e18bf502de2bdc559835f016a02cc6458acb022e252c11b80a501ba023c20d80df0c92137c3a8851d06861f920f1c00909e2009414e829707e62e7c239847903c6094c62c41e380ea37c46dd80b503c6059430b8135079508ae05c823d086208fa0b6c58f0bf205b4012829d00120a5c19384f10de236e41fa839482db163c0128327001213c428a816d00520ccc2fc8c7282df13c419989df005300a4115416d852e0a7401280090d0601340b6832718b2147c1fd83f715ee337c0b786610a460e3228fc4f1197514564ef8008857b0af4308857318e9143e28a89528a0307bc5ff44ed90ea21dc5ce8e5e897b01542c483be895f0ccc2078bd2895713bc051831f1b7d128e224880c823f05c433c40998242026408f448f87462002236cd49095911161cd8b3c81530fdc0544435811608ec5ee8c7a885f02043d74429959233ba211c5fd0b76312a206c01f004210321c6c02100360e3216bc61b05ad1066239846d09e2256a1d6cea11d1a3a547578dfb092e0ed426c8b4f113617121c3cb290d261bfa1bac2d505c22cda154c7d305510d3e26881e0865b15c41c3430191a210bc21442ff9b2e36b20bcc05d02f10aae4d1892717fd0a7e4688cd8815f29d42d4407380e602bc237422b804e0efa0f0cac70d49072e26e84771975051e1fb8c4a827b1e2c2a540098012231a08bc2910cda02cc2fd40b78cd6192a004c0b7001200fa030c3f3053d002600482ff001202dc0a38291052e0a7401288bd0602045c1508009016e051c1488297053a009445e84d100c20134012829d052e0a4404581cb011601345ab8329004a0a7414b8291068629dc09e86530a1207846fc83fb07ee19b457b816b04561334188845f15690786012829718fa14241ba8d6d1bf2384433687d31b9d072e0e18a77119e289c510813d0b2217d432985670a121932030c08b03c216241a18599174236bc370878300c237e433641178542002405b814705220a5c14e8025117a04a46cc83290b120d0c65a8a771b5e362465f813d1aea35dc3e8826d022e009c0e583f70c96176c335806719f2377a0e5c6571d923c1c0128ea10542002405b814708fe3a347298757052e0a7445e8e3f1a82107400581291b32361443589a710e621e42e6887d17ae115c5568e5f1cea20ac7568ec117e22d3c44d8329196a32fc6ba8b290396362c40b8cf3043e0ed45de8f0b1e420cb451782aa865b3d940e58c1d1b162ef440b86030769045e1a185890b322e8465886e116de018426e859b07a2389404d808904d2177c2f0811701750c060f081c314ee23444678b57009a289c09e85910bea1a645af89a284830fdc2ed843e83c3070c53b88cf11a21654510813d0b222dbc3708df71c49051e66481471442070a09ec7731822381c44586f3083102de6a0841d0016002419480251d420a8469789b1158a35242568d8510d602dc06080d70146) (q (ReplayFast.packedGroup 6 0x126c29689c306fa32fc15b80c103c514a629488d08a97362c005826d10d9150e1d3852d8016361443545298a5a34bc2948859074e002c6cc8d8510d621cc4d38a9d19c635da296c52910b20e9c0058db7093621ac6cc8d8487eb0fd447a44fd89fa0422294c37d197e030415d82e500aa053404cc37d197e134404584ef0132263c33b451f8fb22ffa28ec41d1aee002c6c1886a8a2b17f455c450d85960aec3d9450585761fba1f1c5e307c503b637a80ec89eb334c3a38cd089cf01542ca81f516fa309222cc08b0bb62c52177c2ef09ea1162076cd6501d9137e538875c89831a1425944b597ca1db450e8a0c89430b8c16e8962891b0fcc2284007909a001a239c79110a911c61898889091905660ac81610a321ec2218c3f71ab1108e75083b487db09a423e869e87630fb41d8441b8bb60d3428685d087d706d46808b9d105d0f660a483d88187131c06143d992ce17121e5c4d118710ede17187f90d510ece199803517dd0cee595879106750db63eb8d08864b27341924369947e0db21b3c495092230da164c5e1059213043094355921615e45ae433b97762caa18bc2c70cf50c163158c1e85e7022c33a42c393ca1a22154c0cf09410a763608cd8838b10f4221818303890a461fb82f2851338540f942739ca61d5c43c41d3800624420d8c1b103a50936268884684570f641eb421989c60faa0f1c18b0abd04860908c6282a318fc1ab84eb00aa05442e341c3807a15b4263834b0e9d05be18f816e81331124654837d013232fa0b7c355077d05b64d386be829b062c64a414b8bfa16d4558412989c620da08ac34109cd03760c78b4a80e724c435b40659596176c6b5405b802e007c619402b8056016c0eb402980520a841f08029054201945638919161e350a032c065001213c414e8291052e01cc4638a7711a2265446688cf18ca16446c484cd029901ce00489df1a82107400581291b32361443580651aee269c45b87d108ae127c06e8ec91e7200a40b680251d420a8408a829705220a7408b82a102da01cc0048aed0552051c6fb814b0006300c1028db9188e165446681730c5e18145b941159b16192c13688171eca04520a6c8ff058630ca08accf30229052e2848135087e0c641e6845100ce366c1b3855b06d2056c54441358a12181c19b40dd80520fcc25a88f509762f9a032c06514de01cc41e8deb0446089c4c240658296000c09a829d05220a5c032801d0042045c46380dc8297052c53b8291053a15d44df8297022e01960128ac9001213c403287c9156610a41fd871282970094564800909e20a741488297029a04d44638ac900e620f414e829100120a5c1b1824d0d8605bc010814b022d05be270816f009a006c1b188d5007601b4075874d131a14120b7c36309c2231c00483370632366c468414d922228340af87730ee22e6c08b8339040a001419b806501361f24559842914a5052e3b9876701b904d6150802907c101ce039802905420f82039ccab089221641d3800b00122ca406689df1ca63b24014816d004a3a8414e8291052e0a8479c8d991b0a21ac039813500e62ca40b68f390012277c6558449004a3a8414e8291052e0a8415483bb0846384445e8e3f0eae13446b6814b0386338c045859511a20b0c093414b89a211fc7468859074e002c6cc8d8510d6394c0668ec9116e0a24228884711aa2e2c336413585522bb41dd8e8d08fe051c45e8e3f0eae04d426889df0386338c045859511a2265432981330c9904d645b82890bb61742099cd890a11049e6c48c7c80e732ac2248859074e002c5948d991b0a21ac066816d1e7200244ef8e531d92009475082a11b162a7403985fd0be63d943688e231712115c24f8127117901ce0398b290b2a00244ef80c5005213c414b88370ab605ac4a740739956112442c83a7165236646c28a9d1b16002c43580cd02da3ce400489df1ca63b240128ea1054222f40258e3f116e21cc502845700e617f42f98f650da2049a039c29705220a74025811700120314014813300e6156c0b58c4482670a7414b831f063219b40b58b4505e104567468e53181a13b472f85cd149a0452093ce8d1c7e1d5c55688791cbe173473a81159e0e045208bc0fb1abd037e64a806481bb012c2ca88d1062a362419b407393be13c435e809b19da0972032c5f300c901ae04d807304b901961fb871280530a7414b8c95022e22f446680dd005216540b686571e2e0024278829d05220a5c032800307a601ac01485950b12070a035c03b16ae26fc102841103fa23bc13983a50f2e23444cc8173016a366c1ae83051d920ca40998b63146e2ca46548911171e1ac40a54065804a045c09488bd01ba00a42ca816d00120a4414b82a100ca15440e1406589e2142406f8dd11d1a11fc42c83a700161d5c71f85951d4230bc6c2886b00ca21641d3800b185e361443587570a9e0ecc1a08f391ca63b2445b828880cb01942a18f39116e23bc4cc8e531d920a22032c50900ca17f4211812680cb142409280df01ca1aa403583fb07d20f341888ab3083609ec0328c66824f1a9c65d8b6706520c646d98260824b0c7c0a68cba822f1f643ed8bfe822b3a3423f8b6c81bf170c4eb40dd801203740b68aed05220a741508297055200941dd81470052165400484f10b7216c42c481c301be05cc6238c59040a) (ReplayFast.packedGroup 6 0x19041118161118d088e3e48d2704b2159c5fa4161950a18c4345868f0d621f1c69385f307ee296c31887c711c21aec1118641107a2b242b383db02c22af405285dd15162cfc16984f911c63182358c6310c822ffa2e2cae50b891a3e32089350f8e2ffa345c68b0f8e1aec49389768d1718c45ff86418f8a1e5c693463180121f2230cc6191b5d16ee199817f02d621bc0fe45a9836a16a22dbcbc71596389a2d0cac911d914c668d869a8583391c16041f38a6214d40f944cf95ca1a2a209cae51a7d0ff60e38e1e86e31c7465f43638322062c3d943618d1a0f6219ac7750e42384438f42f982e2163c14442cf9232314a160c5970b7509466da8684845b247c6d44229937a26bc4b785b71502283208bc0770bcd004e05185f312d1002600482e30e2a0f9c17c837117fd002600483f707f62fd2004c009097e22f408b88c704e2234400484d1099e132400988e30402134c41e82cf189a015c59f809b0e1a13843dd8d7302c1045e00980090992133c16782e300ae162446888e30512231c5b783cd0c82073c04d805115d62cfa009c8bd0012134426982e300ae045c17180570025045e11481f703fa16540b988c7107a09c446681610dfa1aec08b8bfe82c309f40b084131a560ff20e9c19103a5045e1d281b28013002408b88e304a22b24583827d182e0c4446a836314121db42b380510bfa026c59f4117801209f412882e300ae045c11481f70b2a22f402583fd0d1e18c420988c6845306440e9c18b100d05863da85a0822f0b8c02b8012808f0c9c2778e0c8027063c2cc4009801209643cb811700ae002412c88270f22064441e84510bb6384c46a8b05008e004a08bc56717e9011e116822f1735004e171819108a2176c70988d503ee1e4441e8acf048230e4189816106ba1aec00985730aea06141b08bc70b260e6c1608b9b022e056c114850906660bec0e9804701d61d3427f41618f2e0cd44664013920a1f84284803502c20cca004c009100e062c17180571c4617f4576877508a21aa46dc8c030bf50026009880703160b8c41e805700121acc22885db0d62384c6968dc480132eb40c582e315321c6c0044013900e00a410a84bb00260eca359c2e300961dcc53b85950f6e08240fb46b1920a114410d85db026914de299853705111a9e6db80291b691a962fe865b0d511a7e48c8abc8d3b362c13689828d371d5c53d468b9b261a161368c928c7f35dc31f40ab8116280a038c0ab00e101b6102804d00d915e672385788803138412e8a6485472cac31482a2813f027c20046839c921c0233ec3f9191d18be2c7862e8cef2a4457945058a0a2ca203dc0cf00f50ba62fb82e88ce7063c2b689048cb309a46fe45bb94f616ec5ce8e5a8bcf0d141994279836a2d1c081421581420fe410a425d8136179c13c825c835b06b40234653879e13741e4464d98aa2ffa321c41116b9112622488231a82128a151cb2b01ae0b94151413f91aa04fc19b4367859621042ba8b6084a707cc31982ed06ce2352127c24f04a607f22f2c5e50bda299231fcd3f04da324a317c05505ca1b82311ccbf151e203a30fc9b10959185e271801b06320182309c70b0b6e2ae2303c9b10f29180e0c58b828bf716542c48a668bd308141008720890f2b1c48c8b1c890323542408487186d106e1fb841a87bf276c4cf43dd80520ab21ebc3d707be19821ebc3d707b9178e2b08a9c883717c420d45d189461e522e2cd8b04da364c6b7416d90d205b224dc55f0ac221ac54e849a805b0bfc01645bb9cee20aa2d4ce771059168e73b88528b3b39d441644ed981a13b22cbcc0d1cc115ee55684ec8af32ab473044579b56115a20ec41d1b05002e20e800a874f0e9c6c14561874e36122afc3a70015153e53588148a9b29ac40b454b94d63602224c449102114562248858878b10841e243b18f0a0ec20a2c62b028a35e2242c4851031004e0098ddc85eb121417a419f8be614520acc19f02b114b648c8c52860b0c1459540c38682030a0f1c1e31655016e00e805a85af164c16b44f394ea38ea0e7c925039d0ba617484f2868b0d144bd44738faa31521cac47316550db6490836c82370b8c052811b0e590b0e1618b28857b133c15e438d86320e3216fc8d50c6503061d48d41083a0e5406082df116d14a66a0841d075214b46da83b90d7e0e5436d80c08a03025471f88bc84330d0410c416d90d605b224dc6bf077105b60b683b8872b361454e437d9b1609b44364095812a231a17fc37d10b10b7e22487ad1955048613486ea818336146c08748812b02546da849b0182002c296854b10d6360c6bb8b2b10be1acc6558449185230ba060cd41083902666c5826d05fd02560608529024203042948ac5074e02640608529158a0e9c00580951aee360c4358873134e270c2248cab10e20ea204ccd8b0a9609b44398dad1b2e36144e18d411a9212b42ce88d100aa0b7c15b80290131048665f837d13862b141d38d850a5a21cc54e89a71aee1d246c08ce3116d025606081210a522b141d38d4113623524256852d1b0a21cc3a48d81012a1124655883d072904860608529158a0e9c2a6803d0f7a0adc014885f126a14041fb821b09a2022c2ed8121088210f40ba86768a9b270c2968d8510e61d2404a8d808a03217c2248cab0f7a349c3cb8500818314a456283a71b6e))) (q (q (ReplayFast.packedGroup 6 0x32540188b2909a20a1c06340bf9d1a11fc05f85cd10fa32fc5eb8101031604546da85d719a61afc6a08f17194e1214346889714f6354a080cec900ae053a057c05115ba2b2419087c90e36216c057870714da12d2063ce19066d01c61908ec900ae1e5c0c88799118e159c0318f07159201445fa8c2d15ba17042d781530f2e1e642b38bf50b8230b456487c9029606441908b2900ae02bc169803d117e2c8c60280a50e2e2cfc4b489a309a2295403881d105420a6430e86110202060c0888ba280e3340c66588e50672031c147828b00e1054e45e814f9956145469784490ac226c46a084a315ca1d242af886b0b8a127c1398e8d0b9a3a8423f887d17ae362c6c986571ca62ca479c8e3f0eae02fc2688ca714f632fc7568ec117e22d3c44d81530b1e05c44c081f91a4a053a0a9cf171e3e3cc441885cf06de12cc37b8f2d1e363c2c5de83b5043e12141288cd319a2092c27a874505420a643a18a9b192a24446bd8431057625920a7c509126500c61028d25137e00c42ba831316c103760c581910a75031e566869f15ba140a031c0c7031e018c06e899a822b1c342ee406380c6045406387c91eca32ac28a8b291d9233dc45e8e3f0a0210946a08d8b1a9236542f18d4108fe3a347508f391362062c2ee8db5072a0dc438686bf1a5e334c2bd88f10d1a173472382c10e0221f475683eb1d82108c4ac40dd80c62fd2063c0c700c62fd44cd40c780c6053c06387c917ea24bc49883a50ffa03745f28bfe818f26c40318ec915921f247b28cab0a2a2ca479c8bf5022a33dc49789311d1a231c1d28e530ffa22f471f85010eae21e42e6811f018e24f453d8d2f194e11242f185c51a82128a08fc057023d053e03180fc822b1f245e740fd95da388a063cf071d4211fc6a640c39d1a11fc66040af8e2a1fa45ff406f87ee142459f406b907e29cc56a4063844602bc147828b0d2a01c413e868b1652030c037855100ae17cc03180fd098e10241a08d79018e01ac3e440fd8aa21f2448c83211642239408a8add0e361c1a038ca8d14da0da2031c8bd1c7e02bc34a8e53195614541458d551a823524256856104fa1a2c697868f15ca1d2459480c300de171465387570aa2362c6c98251043e167428088791ace3a84756888500e23c5c2f9865700061f1c3f480fd014a1c5420484e306822f544b485dd05a6054c25c806311aa0cdc0ab8b9a822b1df445f40fd9d9235046da89b1195608cc3e387e905361c2438c87151a5e334c65f877d11e21a34530821f12ce3ce44578bf109b63c1c58c406b89c60d046208359007a029c17185bb00d6000418f8e1d074a0efc672850d0d822362053c77d117d01c6594803d0186015c2f7858f064e086408a88d104e223342ff8ca100de05c414482e311ce1774169879713020e8c27089a300e2251426980a701f904562788b97143102be4638b29117a3c1c4d885010eae394c43c84d1018638fc655851500ae045475083f708fe15442f98db51a823524256814f1e2e195c1dd8d8b0bc61afc6538d6710fa0a1c16f8f39017e08e465f8d2f07b217cc2a883f7007a134402b8359068217a42718d791612031c0578797032218cc12c8313061e0d9c2dd87c9120d096612c848e815f13443be82e30b760fd418f812d077e02bc2fd43d989463b242678bd7043e225c2ce8ead07b21f24604832115ba136205fc3f70ede3454255855b017d13666da8cab0d1a334c125874509ea1c3454d87b90fd62dea16fc2df07c10a1e0438071013611f403180ba829f015c0b8858f05f20c9c17185dd130207e447188d118f213842ff41159afa030e08a86951956145408a827d05161a2c69784490ac235543478ae50e920a1c66987570cae3a3459488bd0a0238fc02b8e530aa221e47838db50b9a1afc6538a7b04463a8423f8ead10fe3b040a784971a82175c79c8f17112e15646c584cf043e248c2118ec909b2030c5a78cbf1e3e1a347988d211062228c2e784a50e211a3e6558d4109451a2e53b868a822b231c11183f70be62b2423f8ea10d1e3c5c59488bd007a26c432b84d11d1a140471f8cab0a2a015c729875710f23c1c2e6887d029e3ce42a88db50472350469783a90946158457287490d7e329c53d8ead1d82125c44b85591b16133c10f892308463b2426c85e9022a0d046bc8b4f197e3c7c79888310b9e119425986f71e5a3c6c78584a51146259c3468cd319a2092c38680e70bba075c5cd857502be29fa2acc7c914de37ac12c87ce8aa300a4469414f87c214640a785b085bf063c2ac855117720b7a061c3ff01851a3e59480570bae088a285c3ff16521344287808b108e2ca44b9850a8baf0fdc193858f05f2072c17182ed0bba18cc2eb8b5a8b3316646c9414f8b1217cc1fb818f0c66378410088e308622cfc04d80a111aa1e4c0a7468b90761e44718429b964a0a6a309c7370e6a184a06ec05702e60372320c111073501f603e88bc8c630fac74a461f9a92187a2eec18b03221df2104c057041218ca267cd8b099d16664d88ae480fb20f4318807d0f9220cc12c86410ace2fd227cc2dd004a0ab2111c7c91bc905862e287551add01f603e8631107a1ee43e4407d82c2015c03e41bf981e0cda03ec0290c4e068c16e82ad068616242cc86e10f060f840cd81bf0cd613a470f84e100fa024c3d741618c62) (ReplayFast.packedGroup 6 0x1cdc142861280df20f43e4890703a6325428485f307ee037c0378b4d09e2029404d83db0e560cdc00286930eca2ffa056cd250b2a1b043b0829e80d700c441e87c9120e074c3cb8799117a159c52c806b17ea029e64a87c900de02941ed88be80d71e5c3cc856717ea1f240e9803b07a601b4692857f0b261e5c3cc8a5907ee234466c8573117e37ac1ed80a5167e19044b4403180d6062459480a700620d0421287c911ce2b2467783590986143446388bd007a054c08a8af9152a0e3c0778721079e15cc4cd816517ea0b5c35640a7918e394c035818b1b6a1f245948363107600c406086bf084a0ea44d88cab1a5e350425184cf1a3614a41398d8b0ffa3b2423f8f391d422b2432b8cef117a087c3ab84d1007a3c1c2ce8d671d5a21f47608bd717e22d3c44d80a7165200f46a08cab1362006400d804d07a6050417c8bb71e2e32fc1b040a7814e3d942908100814f029c0108d5a80d700c43e487fd165214345648cef117a134401e806b165232b4045802901fd01ae0358bf51c46073c4988bff11a212d42ba81aa80d72ca445e803d09a2143464a806b014f01bc04d80c680d7349436089be80631e643cb8b29118e01443e48031014e2b240358dc6814f1e643cb856717ea1e5c3cc856716521f24463803114b200f426881910f220fdc05383f70f2e1e6401887c914b200f426881910f220b8c16d82ed05a62b246f588d1117a2954584828711aa06ac58b85710ae60c4c22285d316b1029e64a80a71c12234458488bf14aa2c8c5648deb050e138419b838f000624446bd40a783223254764847f1d42394c3ab8b290a0221e474685cd10fa00f46558515075215844d88d411a5e128c57287491e72037c00d804d170e08141e98bb7028218040fe8cbf093a3c5c0b9816b02c223441e38329063e28cc08b8aed1b6a09446c58d1b0d361a3475681491d820ed45f88bbd09b6172c78f889f15b222a44518967117901ae3e480ad09c61f2449588e505ae2b24677835903220c84053803d03221e4417182db120e0b4c41f8841173615d42b8857302be2b04506811b00d6256a053cc9501be311c00b816b1c3a0c7c254406b865616f2018cacd0f321e5c48f87c9032208b4035892b05ae231c0a9834106b2067c2f484e3059e00f42688791117a00c43e48acd033e06443cc879705c60b6c48380a7108207a408f403181be01341e9803100da2a54073830f0fee16ea035c7990f2e247c3e48acd0d3e2b9c028806b041213c427789a314aa26ac4a681ec84132b343cc8797123e1f240c8822d033e00f43c88209159a1e643cb891f0f92064403e822d033e00f43c882e305b60bb41698031117e1c4c08f81e915c1082606f8d250062164c2bf82d1058a2b0405283e7117d07b65e38da710b616f20f4c0a50ae215cc56041d789c201b419b415386321032056c4c307e617a410282011c2235b4056414f9bce37a203ec3fb17a1018e3fa8b1680a301f4031879110aa2ca402887c9107629a4594808b0a0902b630b833680c72ca41638b29007a0144263805700c60d0447580ad0312045427b88c709c60c7c1df85951a5a1d840f440ad80a2018c594803d00ae1f245648cef0bd2075c360863280c70144594803d098e015c3e48191015a2b240318cef09c60d042f486331736075c10e857f02be15d40f68a070626235c1c78a95072e0cd416d87aa817f00f46a840ad817e1e640c8879700a22ca401e80570f920b3c566822d123e33bc204892b015a1e5c3cc822d00a2018c307861b16521f24566840919de247c0c8803d098e1a5445a814f0682054a056c4e300620d044c789e90f920cdc46a81650c662c141b383130159054e0eb8207165227d40d582210136120c253846e829f2b343e485751a06332c484866e8297275c2418480817f014405f814b143e142c711414b80a2064405f806315920fcc594803d098e23a4189887b0cbe00f44748313098e12c425384f3141a057c5cd82050402235418e80608203321c31c40bf80a202fc02b80710d2a17e40b8879903221e5c594803d0f922b3448f869f1462287c4748313110e220440083a50412047c59180a50672096c3b888130f1102fe2fc817103222ca426380570f922bb41678ba500c603f45d3860f1ada02fc299857d16b6040208fc91f1809045659484c7061e13da080c601049e0b6c64140bf8c66094c49940718b1e0862028cb2900a21e4442a802909a2018c045803d052603fa028cec919562ca402b8f391d4234bc4d8844900e2231c729805112323a3423f8f070cae22f471f8d41018214043ab84a310f2173443e80bf0316045421285dd1b6a334c6c585c505c60dc4478868d194e0be410f869b12ce3c5c1d640bf9d923c1c028891908fe3a847468b2900e222f428088c71ca61d5c43c85cd10fa2f5c6558d2f1262350425184d1007a030471f80630cae2b241fd87c90a1a0c8422489b100ae3ce46b485c511ce10a43ba811f194e073c78b8a7b09c2225c7568ec117e22d3c78f8f3110ae3d942d7814f148223a4189838f11a102be3e4883480a3231c72983211956145469784490ac226c47648b2900ae3ce47508063117a38fc280875710f23c1c564805117ea30b432b8add0b8216bc6c58a9d017e01c43e480af11c22ca40388063185a2fd42e087c911ce22f401e814b0a1a)) (q (ReplayFast.packedGroup 6 0x20430e861111a2233c45e8adb03160aec16e879b018e010c4db80cb007a018c18980bf100234d41cf80b303fe05ac20740c78be600f415d818b121e24741d1835f0cda34a4185831300c6080c1038201040a049c46a404381262cac04086290002062c15d82dd0be6234446380cb007a184430e800b134613c44ed81050aea01bc57089f50086038c207835f01622ffc0f78401018e095a082c09316560b744688081117a002c56d80cb007a184430e818b017e080c10080e3081e0d7c46f8bff02be06ec0f78a0708020702071c2050402081c101814a817f17cc0498b2b05ba000446888c700162b6c065803d0576062c0ee8063062620046c484cd0166103c1af8157016208b45ff40b38002024c595800b15b6062c15d82dd0f360b7401e82bb0316018c623831302d634a4336408181262cac15d85d88017024c59580010576062c1fb88d10102041c30e86110b5a22f401e84d1017e2c246b685750ae223540ee815f0166002c14a866d025a038c222810503ad002e26883f716560acc1cd800b0dc62fba083c09316560aec2ec408187ee024c59588d100020aec0c58107117a00f426880e116122b242d780bf1ada15d446a808103ba2c5c33681570626038c0eb410781262cac15d85d8820b041417d408187ee2cac0c582bb017e15c401e82bd0566193c173844507360c4c4998b16801713441cd8081088611041898162800323440058093165617cc16e8001117a231c3b98adb14ee1abc5c88a47062604340ce816b188e34344808257020e13840d2833709a22a52086c0931656002c2f982dd021a005c00f8d1e821b024c5958b6b0016234446381b30c3a184400088bd14ee1dcc3578a4715b62e44189810d02ca26942708229118e000453b87730d5e291c46885951b120e3419b4229875e0d7448d85e71b4a25444d141a5863208a419e410d965626945b585f305ba13ec686890104ae179c18f810d16560b740d285fb1b12257c270822918d90436623810d020e10046d28353089631b436c8a95075e26dc48d89a2845311341a941b381262cac16e818b16ed002e289800103de2ffa000c0931656002c16e80770b7e2ddc0d281a1000204b41a7877314ee093c50688cf142e284c62b81b304a503ee2c9824a8017024c59582dd00ee1dcc5648b69062609640498b2b0ee62b245b4831300ee0b74070800b034205ac46f82290db203ec2d7843084b322f41278b7711a2134400585af152a237c07d843084a71a6455e425190ce278433b424f834633a2106c20d15fa1422125c2e719c108e679c883081cf09d407342339e621ba2116c33703de3432115c85d10ce2ce2114cb2b033a2dda110cd470922125459b421f936211b2016c9b1005907a664481e8843b3c2c0f442199d7a1292104c8ab1e5d07f62e58f2083db2d3c44d41e9969e3c820e9cead1105072e7568ec2835b157c43541ab9eca22820cfcf6510a1062604786488017156c00541678b1e059a056cde10159017e357805e81e717f42d580f2801b00341a341498bee05220bdc7c30b4105ce2c2861882c308ac1eb41558042185a04ec0cf013903060608b2a829f0d6c0d641178c062caa087c0af0a9d03f62b582c880e71f3403940e1867e0fd2065c00d068902be224854a80f301e4199402d805a12b2053c5cd10fd024e004822280bf16dc506403181260982015c61b0bda0bba004c0a70062002401485570319002e1fa85e6801300241f08030801300c4053862715921f2467782a105320a4c07e852117ea0fec02f8031014e189c5fa8931001624bc3c580af0f9225c41fd8e2315ce2b7429080fd0ee62b2467782990346002411480cb0056022c268811713be053c25a85f5150205cc4f1810f08d100ae01880a70016189c3b98e2315ce2b245fa8931125e1e2c057822901961dcc5738ac9126224bc3c580af04522b740708a1d1c021ed4540802a81c324c4497878b0ee61f2446789a080bf2ca404584d100be0bda015c9e30585002e05382a10cbe029c14c82930062068c45e856d02aa03840bd862b0c4e1f242908bf507f63a342448d8b1a5e2b144d88ac919de38fc7648f650c2a18847838ea1151e35041d4800b0bc621cc01580a705320a4c01881a30ada0554070817b0c4e1f242848bf507f62b246778b4c805732fc62f85c50af6173443e8bd7005605ec28481a3164e382c1188932805732a424281611e2e160c0b88cdf149e2d14086802b063a14e40e5842a82c3195c7468ec91d420b047238ead1d822fc46858bbd076a231c4324155806203f20a7c931199d052617684e480570cdc46a802b0c65029e1ca88bd15921f2403e8cef014e134401e80310ada063c2c4834300a2199c0a781aa824f2a5c687411f88020e2a005c00b06f903f61a680fc822f16241a18051062a049a08ac2e31b7504066f48336814f2ca405387c9100e03043cc8ac91b8d029e018818f0b122ca441e80c10f92172440382e30f3236e42b38ac9157a17f405340ef866619ac0ab815481cf09bc27040df8c520346271834118e103063e28797100d027e068809e80df0aec58d404980921802035ca470719014604d847d167d00c6018883d0f92241c0e9806b192a02b4028806f0181031e231835281831f2428385091a4e218c0578ac919de1e9c03e8713169a2cfc27880a50e56) (ReplayFast.packedGroup 6 0x27465f83930af203945f8830b0b521a0c6a0868c81cb039404ecb2b057a17cc1fb818b09561fcc0cb82ab169a2f641e4833300760f4c23b847b045e187404e8b37085a109c19640e59656045c46380e51d1a3b246db8ca90a2a34bc224849b1c7e178c35f857b0eae3a8423f8e53194e0d8c4488b29151e26c46c58cbf0726040c0be8ea9177e350434689670186024a072c3f70be60144594818b05ba1b1c5668919136a13544688c0b13a227846fa88d5077a212c0a68dbb010a03946b085751af5041e78386570745024e0838f070cae024c1b341ed897e07b2155c3f70be60b6a0f6c4d30555002e783865703da0874005436786fe0dc41b343db937222740d5836f033e195c1bf41e98d0618c20e5cf071d420dac53d81d317ae072c754817d0d06076471f8e531169072e32b8f071d42072c5f881ed07b206ac78b836f05b2067c24481e906fd0f66783865707af33540f6800a879312ac661400b83560dfc00543bd94e61be21dac2dd03fd0e4e1c9802d099e00246db43ad97e20aec66a83a3935a0cf6796889d04720e8a144c47f067905a63c88d9e82cf015c0b440dd862634c2018c58f02e217c40b380dd02fe0b8c32d8289009a00c20b3c58f02ce349417189611ab90da6595863d0c6a2dd217ec02d0b3105e62c78327165236240bc83ad09e20f3417e813486cf0d9c796836906dd0ec62c78327165223446c4865302f20eb42788dff079a0bf411843ad8b1e0c9c5948d890cd217fc28482fd00a61f021d1c36906ce0dba1b6c36d17fd064e0c98332866311fc053432f8af216a408188c71ca50afe42f82be85eb35044d8866281db0bd40768e4907790c86198832f0641092e2058bda833b092c5954081833a02020c9c1931889087e28a821e85ff0bfc30f42399e6608e21cacf310b9d0dfe798823886fb3c3478d43719e1622b21b5ce490b2d0da679c862c83573ce40d543679e7221220e9c5cd03a50d8e6b3887c86c3359c43f433d8b4621fa057c0af0e910ac65728748836b06d474b422f85622caa031c18b0bb6114470988c1043604d446a879f0076018c1178b40813f2afc56f8abc80f70ad403d8d051719013e027809f06650686201833c805f068401742d982e2163c55142b185620b6211ec27f1bfe057411e42a9880a0aa21aec6fb08fe08621adc18f004a18ac63743478c560a6a1a2c48d02690a8e04182a286572ca45478ca906550886188822085ef35dc65485151a82087c6bf814b05ed01761a0832709c61d0402e8a62867f1f6c28f41058d2e250420c40458a620414160400d83161e7c102815b18920ccc022800c867b062c0408bd907650cd659582b503160b94550432b97f2107c082c1051ca508c60c582b5026a177c2f082311c510c864f189d506d50bbe6a082ee863b3c1c32b84c083e707cc78b4315989e0c2e750847f13390bee6548b29197e2a3c2a6428f9a820a3a17bc9b10c7d0bbe4d885d081873a8406142ed88fe348a150cdb50c560a820c3c165030d0b7e07e8583031e37841f984e3064e05c465d8061112614f40c341f380aa0b94277818b0c5e01240f989ec85b713bc61a871285af2b2460042d3977e1d4c15d42d185ce17aa167c2cf165501260c58048859f2f64172897885933a8423f837e858b36d431482a08577229c58042b388fe27120c3c15d030d0a8e69b84411b2210f214dc2b505350a866da86a703190a7e15a818b09f102d605a84e6853700a464d41f9840a01340fc4299802e0a6213ec76b04f90a6600f894b16f2347a14ac04f07610a4e20a841716560684151428f8296181a0a4c58702910a2e68c8b2a850f0ad43cf8cc6850b0b744af427d8f1a11ca13cc7db125a2ac213acd771b1609b43038cc484e30b74355426f864e302c1e44163855e058a018c031066d09762ad86cc805f156c01741e383c62caa12dcb290b4a1ce41f641f18bf20b740b8826903e109665958a8311821f4c42f88e11735036e0c5834100a6036c4e5425796562bb46e08df30495094e1c68134849f0f4c1a9424b8fa61f3a116c3d3007601b2114c4cb08fe08620f1c2b503c507fe5778b2a83fb0fdc09a41ef8652119c4ba41dd931e04d20edc3e913f9075e1d381ac83830b2c42181da837736dc66241b385c2261a097c12f18b5069678588ad03fa02fa0b1c2b914c9055e3ed8bfe829732a43118b28825b00fc068412784da35ba08fc2791d2902fe79880be821b35dc4d8879504da3312083cf0d03f904164598e3e8127195c0f640018002024c1d040e3807a2f32049c0011592024c59582dd01c63004043801f002e11f404d807709a237e42f3816b04c1038e0498b2b00ee000456482dd031622f401e80cb09a2234446788cd18ae0fbc1af8333061e0e3c64a84e0818f3cc47858f1b017f07b43fd4049840a0b9402440b3810e11f4221408185ca1b52037c3130ee62b245b44043924a2cba005c19f06dd000600085bf01262cac15d85d88003002c0498b2b00020aec0c580810c3a184446888bd119a233c01e80cb15b60b742f9879b018e010c4db80b3040608040378201040622f4468835f11be2ffc0dd81ef023d01be207866d017e15d452a806f0716057c20081ef13a6193205fc2050402081c1018adb063e34a46758313152e026c5a1847503de137412e8c368167002c0498b2b0002)))) (q (q (q (ReplayFast.packedGroup 6 0x1e4446788cd09be16443bb885b03aa0c94314812c80632ca402480d7012622f471f826d195214546bb83a70132362c65f8a8f005a25f46b780fb0c0e2d1c2bc875713b6039c7468a7b124a2d4c0eb849f0af6195c69789b1006201244d88d2f1652035c04988bd1c7e09b465485151aee0e9c04c8d8b197e2a3c016897d1ade03ec3038b470af21d5c4ed80e71d1a29ec0eb849f0af60b144638cc513e6394c6a081e9114e1bec1ae8331056633f426d8f07043a041c78b85f100e6059c03840738092176c32c834109c601ca018cec9118e2c344688e53020635040be833107320acc4b38bf109b63c1c1d68f17080600c41e68af081cf292c3ec815681af01241368ca90a2a35dc1d380991b1632fc5948a8f005a25f46b78db7192603ec3038cc506d61d5c04981170e963a3453d88bd1c7e07a415981d7093e13b41988ec917e2136c32b88c712ce2cac62688d109a63a342ed83f7050a384c5a484e1009a17fc78b8f070759024e06b8ec9009209b465485151aee0e9c04c8d8b197e2ca4547802d12fa35bc0eb849f01f6181c5a384ed08fe3a843ab81191b6a33141b58363117a231c1b48e3f12ce394c6978d41065e1a0c0da89b114020c2c1648ea909b62efc04940d7917a012407381191a8209b465485151aee0e9c04c8d8b197e2ca4547802d12fa35bc07d8607168e36d4662836b0eae0da44638e5303b216a41858d2f0be60a640aa820f09c60d040eb849f09da11fc75083631c7e259c0da82c91d52136c11480d70d0e196c16582e3120e1f7c3ed88be8233039c0148215031a16fc089c0e109760eca073c04904da32a428a8d77074e02646c58cbf16522a3c016897d1ade36dc6498b2b01f6181c662836b0eae045c4638e5303b216a418581d7093e13b423f8ea106c63b245f884db050a22f44b381b51d522efc2f9829916523c1c049821d0186041c48c8c0b11a2021478b40d78092176c32c8073810a01ca020cac700821e5c3cc891f15661f6c337404193d62a4c5638b290682104436588cb118a29cc53685910a22101c49b893912862b74305831b15361a24190804106a903566e18d3b0532246459489b51656035408b83f081ab302c468805509c20f1c18f8bd903c5034e5da82eb12be1384277805516de263c6b9857f0b2607ac354804b1a0e0202015c02b0caa034a04bc05514ee2cac16e82930c520d0427580d7005631a406a82a7098a0f0c30682af07a6039c2f2809681ab17ec01f80d481f735040a540e59952350410f40d380aa0d0417585f30026054c4af81290d5215fc097808080e73c1c03940cf86822ca453b816918ca04a2048ccd50432041a039c21d1e2e041a024c04900e6088a040c3d300762ea2039c0090091018e4ce80e4809303ec0398b29172a012412282271731012607d8b2900c62cac02182e503c601cc5ca820b0436012454984e7022605ac12a8180809303ec59480631656010c38782e503fe078c0398b950416086c06780d30c3a176c0c582bd15ea01540248081044a0d7c184880309d20ccc2ad8329061e0c8c2d9874b022604641e3827f09c2098c642837703ca0efa040c0fb165201cc5ca8bfe80930154595819703160af417284030102068431780490a6e19e430082cf17b213a404883370a4e080c103861d044103ee03982d700c62cac277819701f616fc2da80a3055212ec25740fb876a2caa031c06300e605ea031c07305ae2cac03186291d92184430e83f708fe3a846548515197e2ca4547802d0ac206b40398db70a5a0c0c2d785bf0b6a3a341058d411a5e26c405788f10d7e011424f830b09da2fc413584db0eae038446388bd03ea3c5c193858f0436143c1d8853880bf16a418540078ee62ca44278247049219fc399838709fe26bc269808f00be28fc52085bd04561ffc322800680c701cc5948303041601cc2968e8d08fe3a844638db7136232a465f8b29151e00b428a85611a82052c15886bf035a127c139826b1e0e1d5c72988bd1c7e329c53d830b092e34bc1178b2b00e6062c564852d07ee17bc2c780fb04360a4403185230a5e13241c681f9046108be4788f1703e9082e2898bfe83eb394c783847f1d4238fc081817d1d520b2466a8107177e045c76441f38e661a4456b40e789c2039c0b285e50416311c0fa859519d1039e270816501ce097a0c0c4ef019e2f642ad831f049e0eaa039c0731bca1f2c3e68bfe829b259c1d640e597ae2fc41eb409d97c60cca039c8bd013a01cc53b8ac91c02039453b8e010f961f3434c83af14263202072cab907de28743c6854480e70274595818b07ee17cc02882dd14ee2b240a68e071c02340c523838d066e23546dd80030b2a0ce403983ae813b38fc6db8ca90a2a34bc4d884490bc61afc08b8ec9013a0e8474680e517e20c2c16084cf1a82128a072cdb7195214546978449093638fc2f186bf0af611fc7508b29013a045c1d08e8d04d61d5c76489b11656224407283fb190217f40c080a3032e0f5433e4181970a231c2678e530302002a072cca91a5e11246db89b11a82128c2678b2b05ba053428a849b1c7e178c35f857b08fe3a8404e811707423a341358ec91122062c6c580e503e60f62072ce8d1d921d5c4d88ca9165232fc547868d039502765948757022e3b246db8ca90a2a34bc22485e30d7e26c471f8d8b151e) (ReplayFast.packedGroup 6 0x5f408188bd1c7d00be024826d195214546bb83a70132362c072897d1ade00ac4638e530eae00bc0498071009200ac6bb8d8b01ca25f41368ca90a2a0e9c04c8d6f118e394c3ab802f1a5e00c41a0809702a613bc143815b009e038418f812508fa0e0204bcdb51926025c01880a31232325c3ad80d312d1025e68d8e8d14f60c2c164817d03b20bbc66240719d92039c45e8070812701240158d771b1603944be826d195214541d380991ade231c7298757005e00c42f980131966034c468407197e238fc7468314805f09b46db811719263b2468d8bf1061616a408188bd1c7d00ae0158a7700620bac59488c700aa13bc1b4895f0dca00bc038804b18ca234446788cd116236244c7883701e616442308c7f026901c6018802b118e2ca4024836905d6257c372802f0eae32a428a8d77074e02640eb826d1b16350410f897d1ade127c1398e53121a3c5c23f8ea11b6e324c68d80d700e200ac4638e53009209b465485151aee0e9c04c8d8b1a82087c4be8d6f1b6e324c68d81d7093e09cc06b80310eae243478b8097117a38fc08185a90616136c1ec40719d9222f44488e3f02060f6c5df8ea900e205f2039c2eb12be1b94017c0a30be61fcc25582ab030200ba038ce8d00bf246464b80d4805700ac7648ca90a2a01246bb83a70132075c1368d8b1a5e11244be8d6f093e00c44868f1708fe3a844638e5304e61d5c02f8073117a039c71f8e8d194e29ec053889107b62efc177807080e7017c01888c7195214540248d77074e02640eb826d1b1634bc224897d1ade127c1398e5300563b244868f171b6e324c68d80d711220f62038c11f1d51017e01888c709de01543ab8ca90a2a01246bb83a70132075c1368d8b1a5e11244be8d6f093e09cc729802b1d9226c44868f17014611fc75082eb0cae176c2f983f70fe6004c6598b3112be196444684e10ebe020402088bd01a638fc180855b194e3a34372821506c635041778db506f622441c2807306fa26e419e4041965606040f1402b805622f471f402b918e1d5c6548515009235dc1d3809903ae09b46c58d2f089225f46b7849f04e6394c015847f1d42329c1b184db061616a408182ef168d00ae46380310056243478b83d8806301241368ca90a2a35dc1d380991b162ca465f8a8f005a25f46b780fb0c0e2d1c020803100e2024c463805f022d024e76488bd0eae2fc471f832f061501c601888bd009235dc6c58ca9197e2ca4547802d12fa09b407d8607168e14541d380991ade231c7298d1b0eae26c469780411c7e040c2d4830b059206d44b38d410efd00c602080491aee362c6548cbf16522a3c016897d04da00c407d8607168e14541d380991ade22f44898e3f1d1a0b04463805d1ca636dc3ab8103198a05f44b38070808301241368ca90a2a35dc1d380991b1632fc5948a8f005a25f46b781d7093e00c407d8607168e13b44638e530eae346c0208093117a244c71f8e8d02060b040be8128812701040248d771b1632a465f8b29151e00b44be826d01f6181c5a38515074e02646b788c71ca6346c3ab81d7093e13b406b84db061616a40818e3f117901060248031118e1d5c7298b291aee362c6548cbf151e00b44be826d01f6181c5a38041117a244c71f8e8d020605f402e8db7022e33147648967114e0b4c005405d9c6e38e45ff4041809200c446387571ca62ca46bb8d8b195232fc547802d12fa09b407d8607168e3a8423f800b012600c402088c716520da414280cf0b1e0172067cf1707b1024e76488bd177e38fc754810302fa06d4746896701ce06ea02fc0cf119e23344cd893a808301241368ca90a2a35dc1d380991b1632fc5948a8f005a25f46b781d7093e00c407d8607168e13b469789b10126010445e89131c7e3a346a0857905820e6434181e90251010608c8093009209b465485151aee0e9c04c8d8b197e2ca4547802d12fa35bc0eb849f006203ec3038b4709da1d5c02080930eae26c4697804904da32a428a8d77074e02646c58cbf16522a3c016897d1ade075c24f80fb0c0e2d1c27688b51ca6350468d839901ae076402f84da808338fc2bc812d0af2035c26d830b14f616a474681030082394a096c0d71d922242094c2890566136a08cc093009209b465485151aee0e9c04c8d8b197e2ca4547802d12fa35bc0eb849f006203ec3038b4709da36dc08b8cc51d920dac44880d7117a244c71f8e8d0d06011414440d79d4211fc3ab8362812700c406b80931c6e38e45ff409381ae26c469780491aee362c6548cbf16522a3c016897d04da00c407d8607168e3a8423f8093006204642718155068205c42c785f9064e1d0451485e91b3a02840c3852301c2255c0bf8cdc82333c5c1ec40939d9222f471f80e71d1a024c7548bbf0015039e19f8cf681af01246bb8d8b195232fc5948a8f005a25f4136803101f6181c5a38db7022e331476480d716e2244c4638e3f1d1a259c34186310576002a06bc049022e3b246bb8d8b01f6181c1368db7198a2cac10d875703160b74024826d195214546bb83a70132362c65f8b29151e00b44be8d6f03ae127c01880fb0c0e2d1c27683d903963c5c746858f05b209c4463891911a20f34137409383d235043bf4073805a25f45a38e3f198a07a44f982ba80e3229c15982ec8063024c06b879d16521e9c492803106d2)) (q (ReplayFast.packedGroup 6 0x10da009c27b19f50036119831d072a1192001c8d10026000c0064013800601246ec8b2a801b2ca4010801d002621c410d815d11aa0962001c01300060034576827d0d322ac4609400d80922ca400980030676176c00682e514ee0ad40c582bd00aa00ac3c888bd00521fb415681f70c3a07240e3823d16b900ae006804900062ca4009833b05ca015415a818b0bb629dc01580810dda04c445e87ed19b21e943d481cd194a13fa015c00d1652004c001833b05ca231c02a85db07ee13bc01581dc80070034009803100ca000c3c38af707f624c449783a5118e22f402a84ef03ba0a746c44003802600c40328b29001a0fdc463804700aa13bc4c780030062004c1dd4003826a000c1e98d73078e22f41948cd90192208445f86048063004c01f804100920034463803080831a84609403f918e32a428a80491aee0e9c6978449134e36dc35f816d04e6394c00680131d4211fc4d880471e2e00c41098e8d04d600fc19a800c807f3b246a084a3005e14c41858bf109b60f62018c4ef00aa263c59582e50dca065c2ed82bd03fe0fdc30e8dff06a60c7c199807b070500be209868480572ca4009833b136a084c0ff86110c3a00ac3c687a50f52191c5ff402b80922ca4009833b056a29dc0c58a670fda35cc0fb83cf037a30dc2ea8c26801b004c015800d0d42304a006c031005e176c015800d1e2e231c626858f07ee042a018c02f097e231c2ed800d1e2e138c59d8084805f00ac0098ac7127d00ae009802b005e2bb413e869915621f5c5ff402f801a3c5c2c7802b0bde231c6c48327002609f434c8031005600ba018c5db07ee14240188b4913de268a015cea1001a3c5c6548515009235dc1d38cbf16522a3c01689a70026075c697810f0056084c746825708fe1d5c108894708ae3c1c24f84ed04d600fc764804517ae0c2c5f8800b177e3aa40be88c71ca6040c71f88bc807f163c19384bf07e6036c24684e31b3a01d4044847d049614ac29a8df9032500ae594802b001a3c5c2f7801315da231c01d85db07ee100c287858f02f23624129403b86da2b1c48c87d5157900ae204800d1e2e17bc2718dd5118e0212006c02b001a004c3508c12801b00340098b29057e0034015803b00922ca43a585db13b6004c1288b2b14ee1b7413e8925117a233c62681ed064a2e644de8c13127e1a8c04f81890b3e0b8c42e822b12de137c15a81ff1a6e1e8c63385c11bda282c189865c807700c4006c02b0026003460986a0801b00ac5948013001a00ec0158b29001a1d2c7468049197e32a45478d2f1b6e084428a8d77074e00b44d386bf117a38fc160857903ae0ee42768ec90cae231c729875702063c1c144817d17ae0acc17a814c8077217c4ed86dd189a23342c6859f0aee2612006c02b00760034015403b8026121c594801310be0ffc25f85db0dba0d144ed8c3b133e1ce4040400d8092176c1ff8b2b007e1b7c27084bf068a037c01d88bd01b20e3c187800c807f004c563893e8057004c015803f04fa2bb434c8ab1182500fe4638e53007e00ac5948a8f197e01246548211195214540248d77074e32fc5948a8f005a269c0eb8d2f021e251c22b849f0eae3a3423f8ea109da14c4135830b1e0e125c1ec82c902fa040c71f88bc807f00ac1098012805732a428a80491aee0e9c65f8b29151e00b44d3801300560afc6db86bf05ee075c1dc84ed08fe3a843ab88c71ca6346c1b1803f005600ba01fce8d0a620c2c0188ec917e2136c0188ec91d1a231c729847f0eae3a8445e8e3f020605f47548bbf1372041a018cb2900260cec06f803e805f004c594827d06d900ae0258e8d118e394c5948ca91a5e012465f8a8f005e36d410885151aee0e9c01689a70d7e14c41858ea108fe075c1dc827304d61d5c015817d0592136c75482f500823c1c4518090805f012c746802f118e394c6548b29151e32fc0248d771a5e043c23f8ea10a2a0e9c01689a703ae00c47648211128e115c24f82730a6209ac1858bf109b600c47648e8d08fe1d5c75088bd1c7e040c0be8ea9177e26e4083404b805e004c1dd404192ce22f2018c02901bd00be6548515009235dc1d38cbf16522a3c01689a71b6e1afc4638e53042200bc74685310616075c1dc827308fe3a843ab8d1b06c63c1c24b81f5117900be0098919158e27c4609402b965232a46978049197e2a3c10882f503b1004e0178013005601741428b2a805f23440188013118e0154024802b124a2fec565805d16562bac17584ef131e2d94017804b07a617dc3544013802629dc0188041118e1e4446887ed009f0bac27785f3106d01064688b2b050a17cc020404b82c63892020c8c700562bac0188bb509c200be02a84ef1ae607bc1a94013805600bc0208031118e17cc0098cb301a62342020ce371c722ffa017c0490062243478b88c708fe1d5c65485151aee0e9c04c81d704da362c697844912fa35bc24f82731ca600ac6db8117192622f47648d1b1c7e040c2d48361005e244c746817d05662fc426d83d8805f0bac4af80a30be61fcc020402b80620bac594802f14ee231c02a84ef06d2257c039802b0096319446888cf119a22c46c488370c1a03cc2c8846112fe04d2015c049118e1d5c729826d195214546bb83a70132362c072897d1ade00ac6db8c931a36013c02f8030809f3a3434d830b0592) (ReplayFast.packedGroup 6 0x1d5c6548d2f0892145400284ef00060d0c25e831f0b1236242668661007e36d424d88790ac22a7435f8b3304ee362c0188d7712fa324c68d83631656015417581bf005a3b24003888f1e2e004c4638e531952145469784490ac22a7400284ef00060d0c25e831f0b1236242668661007e36d435f8b3304ee362c0188d7712fa324c68d8b2b000e1d5c29885a91d1a00ec081401386162fc426d82ef198a01740ec8e8d02fa3aa45df8012807f028c0cb86e5013900ee63f88b91c7d00b605182eb04c205ac14a40098006231c2c483431b12001c59489190da2302c26686a4800b195c01d800500be00ea002c8c7000a000c6648e531d1a32a428a8cbf16522a3c0168561001235dc4d38db50d7e001c17b853106161d5c0b688791a36035c4218637136235040a5869d03b205f416484db1d423aa423f8f07007e231c00280031992001c59488430c6e3a8474687571ca600245478db505ee35dc4d88d4102961a740ec817d1d5232a428a8cbf005a15844d386bf0a620c2c164816d10f2346c06b84db08fe063c2c483431b12054c16f8f17002608644518967137605a412d8100807f3b245df821d017e0dc406188bd12cd00ee4638e53000e2cac01d82131d1a36dc6548515197e2ca4547802d0ac20b5c6bb89a70d7e0bdc298830b008a3b245f8847f1d421d5c0b6887904d63c1c24b8dd9117a001c463847f0006162400283430eae394c7508e3f020605f47548bbf00263c5c25b81f1007d01165958047000500ee08b8ec9118e394c59580491d1a36dc6548515197e2ca4547802d0ac2026435f89b11a82052c267853106162fc4783847f1d421d5c24d887904d62f5c1428d8b0cae01140028a7716560b740248285000e231c59480030b120d0c6c4856d1592213c037830d1a0638043498a4712da0e343f1803b0d4a37da022cd77051e0112002c003118e16241a18d890ada012c594800711821a042848aed0426013c3e9885f1bee051c21f8135011200141e68319071a166c6cd80570e5e1c9c08286970e6614943bc8a5d16e5013e5958003000e231c729804b04263a346548d2f16522a3c65f82d71aee043c28a802d0ac202bc09382110a620c2c0278ec917e23a8423f8543093e09cc1358f07092e15b460c8657128e011602288bc809f000c4638589068636242b68b2b183214240c784e302a603f41f984bf0c560cdc48180d1086e1264624828b05ce29940f385c68097012c76488c71ca609b46548cbf165234bc5c28a8f1b160bf402780091aee0bec5a38515005a158405789b10b8a346c7838543093e09cc06b8bd700ba3a34298830b17e2001c32b847f0eae3a8402f8db50d3a07640be8d411d520cac5df80c30349017e0018029053608542ab811280bb001c073404f80963b244638e53165232a46978b85197e2a3c01689b11b6e133c28a8561015e171459580491d1a14c41858bf11e0e150c24f82731a36035c5eb82850cae362c45e80451a821b22025cb29151e32fc6548515005a158469780af0a862e144d885c5093e231c1398e5300060a842678d1b01ae1d5c08b800904ea07642d4830b1e0e125c6c58d77000e09b47508d4105be218478b81b51d520b2400982291c7e22f2024c003118e16241a18b2905ba246464b8db0808f0d1c08b40459e0e3a3423f826d000615b446383430eae394c0038ea11c7e35c4081850902fa3aa45df821d002602fc78b8371069206540618967198a1a9c10a8333006a066c5ae839f09c2026c235403f89c20ff201dc6a5026a0fec640403180122caa011cf071359004e4dc8f070cae031a003c003000e0d32006c003031e0f846518c9c800f000c003800d0bb6231c65a834309de162418c8d8903fa00740018343031e0bac589400d800e000c00683510775001e0098b29001a0cec4638007001a008a003c03116520cec00185170a3220741fb85db068616246c481a30b7200fc594827d0676000c1fb85db068616246c481a304a229dc12382490cfe1ccc02284f11bea02a401d89bd000e3762022cb290e6607cc56b856700ae268c5a48bff0dc2162c36b82e30b3d00fe02284f11bea02a413e8b29007e18145ff403f965200fc19d404584fa2ca419d83f70bb6374c5a4803f0da62764398872b05c62cb2018c3f70bb6000c1a185891b120b440d18b290ac60f8c43885650ad20a2c5328b3707362dbc26e84c900a61334018404187ee176c00183430b1236240fe8ddf079a0c64188808316de014c5f9403f94ee24447008dd880772ebc1c382c3011e0b2c67c403195fe05640fe4013801a00c42d885c3000614642b6867311821a0401181fd1bbe0f341888083117a004a018c3e10005008e5948aed0075003600680228057068c64c4023800623444638589009d00362f9802b0532008c0068b2b165218f431a87db17fd00366548b29151e32fc01685151b6a126c2b08a9d0d7e09b46c58b2b001235dc4be8c9309da3a84746847f04d6000c20d8f170cae3c1c69789b1006212fc764804517ae1d5c1858897118e35045f88e5301da218466a817d01860aec1b88209001900c6001818f0ada19cc1fb85db08a20a8c46a8d45016d008e0158b2b00063324594800312320d0c0c7856d0ce617cc14c88c70b120f8460584cd0a2e170c44688d5066e028401180ee8057000c010c2dd0536))) (q (q (ReplayFast.packedGroup 6 0x1d5c4d88d8b010225f410280ad009a35bc015818b05f2329c65f8db500423c5c53d8c5f004501c649887d917fd01b601b8b0d11fe1962034c2c7040a1b3a033c08b015500561ad81168023004400a809680c7000403e405d95da1a9202dc00300e901660008674809f000452b40498002376200dcb5d00360e3a022cd4100e61472020cd4100e635dc20e40018002010a01bc001008500a669282f903220b8c29d40258c22135a00dc3131ac5003605a800d004a2b1c001858102be34e426882c70bb6016c014808b003630c401b83131842013c46840378006134454a88d08037003400184d1058e176c014808b003632e2014c0b5001a000c04585db15a5009e04580aa804b003400184d1016a00340018041056e022c67c85db07ee11040128bb1066e00a458a8037079619b40848059008a02d400680030bb6022c5f0818b004d00a605a800d0006176c1fb808b004a010415b8cf908822ec419b80290072042402c83cb162a01140508808808b156c5c98b62808301041fb80b5001a000c04585db11a222f446384d1087e0b1c04a8025176208dc11d8337009e138401c804d071601145958c651b110116036813f036e15cc088805d0b263622020c0b5001a000c0458316805f02f427e4027801a000c59582b7018a32443cd824300fd0096049844080430bfc6da8b2b192600bc4be80631b1500360108b2b004a009c2c48343000a17cc006847908b61154227847d1b3a099c0388968801b0d3432585190a2e162401280210482020c0d380b700a600345948b2b0c7a01143ed8ccf008205a437040458c6a2ca2006c00d118e0102013c8cf009100961a180b50bb622f426882c7010d008605c8025015e00841a681a305ba01142c4864b016e146401386e1118e0102012c34d01720014057802514fa0ae42f982dd00d22ff40d18067004205cc0228589041a0902057c34d131217cc05c8021000a276c4928b29069a02bc4d183f702ee134c228864b0bb60854335814f026a01c432d40b9869a02e415b8c9a817300a45b540b58002010a057c28d052e0d3464d40558ad206e2023c055054a011a055c2c702ba383c47f8c3c810f19643f2406182121ce407f4055918e02ac02a83f300e6021c0238665058e022c07e84c302920d042718155015e01343308060815f162403985c702de058450a4061847e19ec0ad850900c20ccc08e8c168157015402382c7031e11c45638155015e005c1028cc9015502be023807300aa02bc163808b02ba383c2c08c7e815f246464b8720815737bc163818f0d0233fa043c359008d020603983371862021c14c8acb19de169c55d405580aa011c03982c7003a011c01e856d058e020445e81c28103063c46a81df02ba378419b40559596176c048401d802e007400f8c30808f2ca40028043069615b40238aeb124a063c08b8c6b1c72020455d8acb097e1964055858900aa23242c888c280ab02bc2c4834b09d60544599805505d60f4c0df40af93b618ec66b83e90cc20cdc46a899306ca05940c38a4703f618cc171805707be14fc34b8b551132149452f8a3a8157063c15a862b09f1011e0108625008d02a604583cb0bcd029e6ef80a38b1203c204fc3431529027649883fb166a0374673409789d2093204ac5df04760744220409382ea02aa048c92517f5023e26e80f681132aec043c5fd15da0a6203cc66d0cfa01e2027c575009d008649580030c520082042caed1b81020649887db156101f61a1856d03b501ee07a80b9183501d60388b2b00020adc0458cf915da2b4c5658abb00ea1f5434c407595962ae2039c001008501c60388043000a1b7400185891652217c3e98aed031e0f7c6fb8915106618dc039828d0dc101ce3c8895480e31f4c000808b15da37dc3e9885f00e2099c0ae823480e30b2c15b87b880df15d453a804f94ee00f402740659c7e1d5c04a887880c7317c4078d2f027a32aa011cea103a60c2c24b8bf1021a008c018800e804726e444e81ab00460dba02fc4d1062211440f0807c80bb2cdc61b85710fc1013e1c584e102ba2b840d8823e8097022c16685e10475012600288cd1aad011e00183e10a920d2c25f80430bb6000c32c818f0b1222f43f283e914c20b2c46a81150a7d010e0218003008e2cac31382b50bb1011e023804300060d32023c0470092000c53040499652030440387c717fd011e14f8004808b00143a58b288087010c002403f8a622e7453d403b84d6018a018c1d90eae05f2011c19f004608e2016c357028900ae091803907a62922009c087092604e405d400f9d4211fc69e40098ca6261a003c2b503320f7421b4005800a001c595800915da1f4c0a38003118e16241a18d8909de13342438df7026a0154594856d031e08040ae81c11605001e0018009118e001402a82e5162213bc1a184bd0652223c576800714661b9418f8197056a0ccc0ad8c1b001e000c463800509de0d0c59986210c2a09fa007c0b507c1001e004800705ad00264638003000a13bc1a18b33002612f42c484cd1b1200245958cc905d6347c4af85f708c20cdc09a83ed0256178420040098006231c2c483431b12001427784cd0cc2028c1758b3307a212f418f81a305d21b941428d1f16ca2f8c0048333066e11840b18bd9001e02241f6802b06e60de409581c480273a8423f88c71ca6) (ReplayFast.packedGroup 6 0x10842798a950fda002c0c2803d1a6a01240c88b09073a0e5c1e78cbd19760dd40af8aa112a234ca005c00309a2004421c8a950002178415b82f307d21cfc0d483cf06ea0172004cad3046e38940af803d0035001e001800d16560adc00082f3000a23442a988bd0aaa151c5bb858503720b540714005918e000c468800d1656000415b88bd011600141338ad300f619c4565800700062cac00082b7011608fc0af804b00ee0bcc268800b05aa0b84532800f00660ccc18f830f0011003e00184d116ba0e3c2b78313140d002e0118900800f016c14240058006003459582b700020bcc45e88d1000a138400980070006003446888bd000a004c59582b700ee257400c84e1000213440458c97158e005400182b700ee2574270800105e6134404588d104ca002c2b28569011e133419b800f013e03a421c8702802b08ec543843908422a541c88337071a37d45238949129a268a003c007002a09940058565011e13340518336802b000c15b807712ba2344000808b09a208ec5438acb002e003c00a8a06802f000c00082b7011608fc00382f309a20cdc63e8319099a0c4458483e508be194c22e803306ea2ecc33e4013800613840068b2b0002022c26882b7002201bc009800b1b12000c27084d10002022c15b8509066e0c640a18311071a194c0d78a4718b60f142f084468027000c15b84d10002022c0378011047608fc21c815f152a1abc0358336800b000c0068b2b056e00041798017003e09a4002801d07da012c09b813b0026000c00082b7003a2b2c0114013802600440148025192e10841db86a900a20b844ed896b14ca363c3924013800600345958001056e0074565847d09a2009c48180130bfa0082009c00300020fb409b82690136004c025804f003e005c15b82f309a2252c35480b105c201e40198894804f000c00083ed026e09a404d801300960adc00e801f002e0bcc2688c97087206cc354401980062cac0668305098e00b200ac0030072006400b88db0ade199a007c00311a20c4c46b8a948017000c26883e90501001e00886150006004415b8054800b0484001c003000a001c00a8b71124a276c5a9802f1596018a003c005000e2b2c0184007800a009c02186590006378400584bf006e001c002800315d62cac0158b29031e245464a82e30a7e22ec1d24007800e010c32c800f001612fc0018de111a215b469a83e916ba0c3c3308337006a34dc0c380f90106155c4ab4037891a0cda005c00b1655003e0038043001e085c3438e24801f0014021865916522cac001818f0ada2bac2c483cd079e0f44270899311aa0d946f481870c660b8c17588f9148e015c29f8bc30a82226452f8a3a800f00340018b2b05ba001a006c00d001d002e006800a80630034048402f801a0242015c00d04f100a60068be8804f00344894025801a33da011c00d155100860068aba802322f4008800f1656000c268803d11a22c2401b801100420b1c0458023061e0e2469a8af9152a15cc27083cf005200ac02c866106ea10d42fe86a88047000c01b8023004a134401e88d11612009c595402b81162bb45548435159610ea014c3fb0165009e2f382dd02b605ac65b82f0804b0fe40018011001e2cac06280a1085d00860088049001e2caa008c003006e00440ae85808023000c01b84590022008c163802116561944336855d05c600dc2ed82c7007a022c268801108b219b4084808d00c2009427083b3019610144048aff012a029408d81830c121ca402b828309e215fc22983c08047062c595800f00190086006800f8016003c56588cf119a266c288400f801e246428d87d90fb62ffa007c00b001e2ca404584c707e630e433288cf119a266c28882c7060e122a007c00f1c6e38e45ff400f8016231c00084e3000a011c16380210f220d0453b87ed119e23344cd84cd1b12003a010c0050002022c26183f309c600843cb87990322159c013815506821994011806902b622f400b822d152a3874075811d04b9008e284833718860222010c2c7068222f40a9803d004201341e98d730c85008646788cd1336003e2c8808b11fe198411d400b80161f643ed8bfe80171a847508ec900422acc565804100e600ac04c8d8b04da01146a08023058e00f46bb88c71ca633dc32b808b00be3a342688067187a11fc1a78f0702b60c3c0178cbf05fe25f46b7849f04e600a403980230d4233dc7838ec91d1a11fc750804100560264022826d1aee362c6a084d1007a0084559808b00ce017c1a7830f058e2b2c61e815b005e32fc17f897d1ade127c463827304d62f5c4d88e5307f219f42f380531b6a324c68d803f06162fc401d807304da35dc6c582ff12fa324c3508ec90ffa12846978c5f0d3a00c4007800b14c100ee17c8f1707b216246f081bf00d900a662180a71bbe238c02680290eae29ec6538e3f117900a601d8f170b1e12dc014402b9d92008404240238d420012010c8c700e22464492800507f61344228808b126224bc1d28021014616240c788e71bd2029c19b8e11039d00864638931125e0e9403888e70042016c4af402180e22464492800507f61344228808b126224bc1d28e8d1ca6233c2b3835f00422bb40ce8df700ee02a2010c02114ee234404e87ed02650086783804100e635dc1d489a71a5e00140a0826d117a019471f8d41058e)) (q (ReplayFast.packedGroup 1 0xadc53e85e70aae0382000c007000a234445e800309a200440068b2b0002022c15b8ac70012000c008802909a2003459582b700020bcc2f084390866) (ReplayFast.packedGroup 0 0xd00022464008893117fe0d7c0018b2b00ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808a40800080000004000840000000000001000a0a00000a4a00000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808a40800080000004000840000000000001000a0a00000a4a00000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808a40800080000004000840000000000001000a0a00000a4a00000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 47, 50, 53, 55, 77, 79, 85, 87, 100, 154, 159, 174, 203, 219, 226, 229, 231, 235, 243, 250] 0x40808a40800080000004000840000000000001000a0a00000a4a00000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j20.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j19.mpr trivial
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
    exact (j7.mp hpred)
