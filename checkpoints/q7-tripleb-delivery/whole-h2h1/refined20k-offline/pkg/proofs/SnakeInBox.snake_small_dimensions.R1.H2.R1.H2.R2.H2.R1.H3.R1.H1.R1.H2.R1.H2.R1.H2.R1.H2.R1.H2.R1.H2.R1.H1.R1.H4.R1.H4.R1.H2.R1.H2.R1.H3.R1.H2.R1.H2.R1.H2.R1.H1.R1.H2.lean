import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc4c839)) (.fork (leaf 0x1a214426811) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21a432849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac31843) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61dc39833) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1da2b45288d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc21742681d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1da1b43284d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635469893)) (.fork (leaf 0xd219c23827) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x85)) (.fork (leaf 0x1ba2844e895) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ea1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xba56d236)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd259d338))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1da394668ad)) (.fork (leaf 0x14624c41803) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1d61bc35863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10210418821) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844e821) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ca1b432825) (leaf 0x12a824))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x10ea1b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d439865) (leaf 0x138840))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xb255d2b8)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x10d18f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x116a2b)) (.fork (leaf 0x1021c43786d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722c454889) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ea3646a895)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d239464869)) (.fork (leaf 0x1021e43b839) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f23c)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5583b)) (.fork (leaf 0xb215429815) (leaf 0xce595242))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2022043e879) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca1b432863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1e61cc29833) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1161bf)) (.fork (leaf 0x1be17c2781f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e2444788b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e635c69853)) (.fork (leaf 0x1ce19c31827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x73066)) (.fork (leaf 0x1ba2744681d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a473869)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbf57723a)) (leaf 0x17e2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b21842c855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x10d1ef)) (.fork (leaf 0x11e23445883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1b435865) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1c62cc51883) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c4784f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12b826))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023fc60881)) (.fork (leaf 0x1422644b889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de39c63867)) (.fork (leaf 0xea1cc2a835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb6565234)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619431823) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1141f5)) (.fork (leaf 0x14224446889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d6394718a3)) (.fork (leaf 0xea1cc31833) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21a433865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2844f81f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc6d8623e)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f22e45a899)) (.fork (leaf 0x10c153) (leaf 0x121812))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021fc3b86f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a432829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d633c668cb)) (.fork (leaf 0xd219431845) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2744a893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da39471865)) (.fork (leaf 0x1e61ec39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xfa1742a81d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15a2744680d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21bc2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2b452825) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635c69893)) (.fork (leaf 0xee19c31847) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x5602c)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21dc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbd5732e4)) (leaf 0x1ea2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(bitC h 40 0 5 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15224444809) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xde1ac1782b)) (.fork (leaf 0x14e29451883) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e32c6384f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1d439855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb4561234)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1131c5)) (.fork (leaf 0xce19431823) (leaf 0x12781e))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x11518f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3746a855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12222408809)) (.fork (leaf 0x17e2844f88f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1aa15429815) (leaf 0x122894))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x20220438841) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23646b859)) (.fork (leaf 0x1d61b43584b) (leaf 0x131832))) (.fork (.fork (leaf 0x10ca17) (leaf 0x15a29416825)) (.fork (leaf 0x1422744c821) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d636c678cb)) (.fork (leaf 0xda1a432825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3b472865)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee3cc738e3)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842f821) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10c147) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee19c23827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c64869)) (.fork (leaf 0x104177) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc157b2f4)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b21e42c855) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023c4778b1)) (.fork (leaf 0x13a2444688b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21b43284d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023c470881)) (.fork (leaf 0x1b22844c889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1d432855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb8569236)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xd619c31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16625449883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17a2b45582d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xe21a433849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021f43d86d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc8589310)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822e45a899)) (.fork (leaf 0xe615429813) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21c434865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1541a815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d236464889)) (.fork (leaf 0xda1a432863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2644a893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x11762726c))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1be36c678cb)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba1542681d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca15424845) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1a433827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x87)) (.fork (leaf 0x1422744681d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf21dc39867) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xbc5712e0)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x123816))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e23bc758cf)) (.fork (leaf 0x18628c41803) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1d432825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21d439835) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb355f2bc)) (leaf 0x10e1b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xe619c32863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11218f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021c437831) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba3544e895)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba35462855)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x14620c11803)) (.fork (leaf 0x17e2844f897) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1021e434839) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba15429815) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2022043c861) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c64859)) (.fork (leaf 0xf61b43584b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844e899) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca19431825) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x112a23)) (.fork (leaf 0x16e2644b893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239462865)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023045f8a1)) (.fork (leaf 0x1021842f85d) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e27c4888f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x134838))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xee1cc33863)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc05792f0)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1b21642a849) (leaf 0x124818))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x114a27)) (.fork (leaf 0x19623c45883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746d89d)) (.fork (leaf 0xda1ac3282d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x15a2a4528a3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e470881)) (.fork (leaf 0x1422644a889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21d432835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11b806)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe619431823) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16228448889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61dc39863) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2c4568ab) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee37c6b897)) (.fork (leaf 0xd219c32829) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3ac6586b)) (.fork (leaf 0x102a03) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc758730c)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2f45d83b)) (.fork (leaf 0xb215429845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a432849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ca1a432863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3a472865)) (.fork (leaf 0x1e61cc31853) (leaf 0x118629450))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x10d1bf)) (.fork (leaf 0xc217c2781f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xde1ac3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x20238440861)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e635c698c3)) (.fork (leaf 0xce18c23827) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5b036)) (.fork (leaf 0x1ba2f44e895) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11d80a)) (leaf 0x1ea2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21642a849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15226444809) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1622b41882d)) (.fork (leaf 0x15629c51883) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de33c6384f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x111197) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3bc73867)) (.fork (leaf 0xea1cc32855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb5563234)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe61ac32863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14224447889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61d439853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x15222414809)) (.fork (leaf 0x14227c4781f) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1aa1742a815) (leaf 0xd159b244))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac5686d)) (.fork (leaf 0x14622c41803) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xf61bc35863) (leaf 0x105603262))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844e891) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d633c6588b)) (.fork (leaf 0xea1a432825) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da39452865)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb155b2b4)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842e821) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22a453889) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e23a472869)) (.fork (leaf 0x1021e43b869) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11e88c)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc21742a84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744688b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba15426845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433827) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x20238460881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d42a835) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb956b236)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a232463889)) (.fork (leaf 0xe619c31823) (leaf 0x128820))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16625c49883) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d639c71863)) (.fork (leaf 0x1e61dc39863) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de39c678c7)) (.fork (leaf 0x1622b45288d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21a433849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xde13c1780f)) (.fork (leaf 0x17e27c4781f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021f43685d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x120890)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45b839)) (.fork (leaf 0xe615429843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3d877) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a432829) (leaf 0x130830))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac31823) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf61cc31853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1da2b44682d) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1742a84d) (leaf 0x12589a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1b42682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1a433847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ea1d432835) (leaf 0x125643274))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbbd702de)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23bc758e7)) (.fork (leaf 0x18624c41803) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0x106605262))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844e821) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ca1d432845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x110a1f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21d439855) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb2d5e2ba)) (leaf 0x3603c0600b115c2a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619c32863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x11018f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021c437851) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d22c454889) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3646a855)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4b88f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1d239454869)) (.fork (leaf 0x1021e434859) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1aa1642a853) (leaf 0xced96242))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043c871) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1d61b435863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e821) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d63346588b)) (.fork (leaf 0x1ca1d432863) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3a472865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13783e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1da3ac728e3)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045f8b1)) (.fork (leaf 0x10aa13) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19e2444788b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6b85f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xea1cc32863)) (.fork (leaf 0x1ce2dc53827) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1bc33827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x128649276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbfd782ee)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21642a849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1121ef)) (.fork (leaf 0x15623c45883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1ac3284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xee1cc1b833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023f470881)) (.fork (leaf 0x1b22644b889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de39c53867)) (.fork (leaf 0xf21d432855) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb6d66234)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe619431843) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16224446889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61d439863) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1d62ec5588b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be3646b8c7)) (.fork (leaf 0xd219c32849) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xba1340e80d)) (.fork (leaf 0x1be2844f81f) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3ac658ab)) (.fork (leaf 0xf61cc3583b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc758723e)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722d44c839)) (.fork (leaf 0xba1642a853) (leaf 0x121892))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021fc3b85f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21e434865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219431825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1e61ec39833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xfa1742681d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2744680d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6b89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x5702e)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1dc39867) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xbdd742e6)) (leaf 0x1ea2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19224444809) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16629451883) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c6384f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023fc778bf)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfa1d439835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb4d62234)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1c619c32863) (leaf 0x12789e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762b45588b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3544a855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1322240c809)) (.fork (leaf 0x1be2844f88f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3ac718ab)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11f80e)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba1642a815) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x12622c41803) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d61b43582b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xea1941a825)) (.fork (leaf 0x1822844e891) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ca1b434865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da39462865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb0d5a2b2)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842e851) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a453889) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c54869)) (.fork (leaf 0x10a177) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11e80c)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b21642a819) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023c4768b1)) (.fork (leaf 0x15a2444688b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae35469893)) (.fork (leaf 0xee1a433847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023c460881)) (.fork (leaf 0x1b22e44c889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1d432835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb8d6a236)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x10d1c7)) (.fork (leaf 0xe619c31843) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a625449883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc31853) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be35c678c7)) (.fork (leaf 0x15a2ac4682d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21a433829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021f43d83d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x120810)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722d454839)) (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a432849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b633c668cb)) (.fork (leaf 0xea1a432863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e63ac71863)) (.fork (leaf 0xf61cc29833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x4f01e)) (.fork (leaf 0x1ba2f45089d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbcd722e2)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x123896))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13224444809) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61ec35863) (leaf 0x107607262))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x10e1a1) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1da3344684d)) (.fork (leaf 0x1ca19422825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1d439865) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11a804)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x10e1c5)) (.fork (leaf 0xce19431843) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x11318f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762b4558a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ea3746a895)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x18620c21803)) (.fork (leaf 0x1be2844f897) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1021e42c839) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1aa1742a853) (leaf 0x122814))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2022043c841) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0x1d61ec3686b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xda19416825)) (.fork (leaf 0x1c22844e899) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1b434865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ae2644b893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1de3ac738e3)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842f859) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x101147) (leaf 0x2023c440871)) (.fork (leaf 0x1111a7) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a473869)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc0d7a2f2)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa2f45689d)) (.fork (leaf 0xf21642a819) (leaf 0x124898))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1161ef)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1bc34867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023e460881)) (.fork (leaf 0x1b22644a889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21d42a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb7d68236)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ce35c63847)) (.fork (leaf 0xe61ac33863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x12e25449883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61dc39853) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1622b45588d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21a433865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xda1341680d)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d638c658ab)) (.fork (leaf 0x104a07) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc7d8830e)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2ec5983b)) (.fork (leaf 0xea1642a853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043f879) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21a432829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822844f89d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d636c668cb)) (.fork (leaf 0xda19431825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2744c895) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1e61cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1be36c6b8d3)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1141bf)) (.fork (leaf 0xfe17c2781f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10f18d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c31847) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x6b056)) (.fork (leaf 0x1ba2744a81d) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4738a9)) (.fork (leaf 0xee1cc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822f45689d)) (.fork (leaf 0xc21642a819) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x19226444809) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x720dc1a833)) (.fork (leaf 0x1c629c51883) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e31c4784f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13225c4a889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1de39c638a7)) (.fork (leaf 0xea1cc32835) (leaf 0x139842))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb5d64234)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd619431843) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16224447889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d62b45588b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21a433865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x19222424809)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc658523e)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x18622c41803) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x10e1d9)) (.fork (leaf 0xde1ac3182b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xde19c17827)) (.fork (leaf 0x14227448821) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e27c4b893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea39452865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb1d5c2b6)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842c821) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622a452889) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235462855)) (.fork (leaf 0x1ce19c23827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1f23a472869)) (.fork (leaf 0x1021e43b859) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc21742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19a2744688b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba36c6689d)) (.fork (leaf 0xda1942682d) (leaf 0x133836))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x5)) (.fork (leaf 0x1422744a88d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xea1942a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb9d6c236)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b232463889)) (.fork (leaf 0x1c61cc33863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a62cc49883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x13683c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1da2c45682d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21a433829) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1be27c4781f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021f42e83d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc9d8c240)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbfa247c21f091d09ae13582fe88f3209423c448f8b5e166a244c8d50f861a02243c8d305e112161ed8b4307ad120e18f85e8813f027c56686a9159d120618582d488ef2b24412876d08ed11fe18f84390bd111e649f86d688ef2b243238a1b0f0d11be1ba837105b911ae25584b3015a13cc17e425f91ee097c47e445f959a2a0c3f0445d86121edc39d873288b72b340ac828088b31e4c3cc840688af0b8411282d088ab0c2439d87690e65114e10c82d488932b3c43988f6887f0b5459a82ce882323fc5bf88fc881f07c4565440d92fe26041784409928e253c56f4407920e242c17f43ff959a173c1fdc09d04ed0f46087811105f90f3653f8ace879702745668a83159d0f26202840305b90f1e22883c5916a24aa1e0c3df07ca0bf21decf7d1f190d661ac8dba87570d646dc439f86b236da1cec3591b690e6e1ac8db2864f0c9c6654399864e33221c8c327198d0e3e1938cc4871b0c9c6614337866e32f21c4c33719750e1e19b8cb887070cdc65b4381866e32d219ec33d193d0dfe19e8c9c86fb0cf464d437b867a32621bcc33d192d0dde0058c8e867f0cfc61f436d867e30f21b5c33f18750da619f8c388323064460f43398672303a1b3c33918190cee19d8c00865b0cec5ff432997e20ca41968be286cb0ca45ef435595860d521b1cb8512550d8643a89b486bf0c1c34688c10d010d766e78dd106b721dc56743599b5e00046d8435383da2b2a1a4c05b15950d1e0448080868b071c3c74045875201141d8434395921e345af878a8683305c04a8c18867b324c1848c94866f32c465981679596059c5668752866b328458c8ca2865f3334667832b83422b2a193ccbf06323302192cc7f18fa2c4462a400b9886002c198833f18f20c946178c3f189e002c19f819118f20c9463d8c6118c631546258c3d068230b2192cc6b184a2c24613400b86860d1419f8c41066230cc19e8c230672305419b832706560cbc19a832500163e2c7c48ba48017002c5d94325864a2f0219ac33517950cbe1978bd886570cac5f44327864e2fe219bc337180d0d166218c5286870cfc198819118ca319c62a8c43189e30fc6188341983e305c5818c1886530ca45e68301179d0ca61948bd0867f30d41868c368663064419e8c2083230cfc1a08331065a0ca45f98bf517da2f845f18bdd17a206445e743418676300a19fc33918210cf619e833b066e301219ec33918250cee5fd800317f90ce6604830718150cde193833117ed0c9e195832717cd0cae197832b17ad0cbe19a832f17910cd619a83371f123e1c5d1433780162ec219ac325177d0cc6193832d17c90c9e195832717a90cae197832b178d0cbe19783311f0e3e145d0433180162eba197c32517790cb6193832917a50c9e195832717890cae195832d1f0a3e0c5cf432d80162eb2195c32517750ca61938bc306520cac7c08f7f17350cae0058ba886530c945db4327864e0ca47c18f8117390ca60058baa864f2ee4192cac31769002e55f8ba6801300245ae800a864300245ad800a863f00245ac800a863b00245ab800a863700245a6800a800f002459d800a800b00145778006863300145768006861b00145758006800700145748006800300045738002861300045728002860f0004571800286030004570800285ff2b145608ada85fb2b0c55f8ad885e32b045628ad685bb2afc5618ad485832aa400542bd954a002a15dca9d00150ae654d800a85272a640054279952e002a138c963001509ae442800684bf21fc003425d90aa002a127c853001509263b1800684831d7c003423d8eba001a119c759000d085e3968002842b1ca400141e18d72001a0efc6b7000d06f635a800683771acc00341b98cfe000a0dac67d000506c633d8002835f19e400141ad8cea001a0cbc673000d06563388006832318c40014181800e18bc002417f800e18b4002417d800e18ac002417b800e189c00241798006189400041778006188400041758006187400041738012186400541718012185c005416f80121854005416d8012184c005416b8012184400541698012183c00541578c1200220aac605001104fe3018008827717fc00441398bf2002209bc5e7001104d62f28008825f178c004412d8bbe0022095c5dd001104a62b28008824f158400440f988be0022079c45d001103ae1b6800481c70dac00240df86d2001206ec3610009035e1af800481a30d7400240cd8656000205dc329000102e618f8008816f0c7400440b586360022059c181000902c60bf8004815f05f400240ad82f60012055c179000902a60bb8004814f05d400240a582e60012051c171000902860b78004813304e4000407f826e000203ec135000101ee05d800480f302e40024077816e001203ac0b5000901c6059800480df02c4002406d815e0012035c0ad000901a6055800480cf02a4002406580fe0002031c07b0001018603b800080bf01d4000405580e20012026c06f0009011e0368004808b01ac002404380d2001201ac067000900ae03180048053017c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x184c6cc43418bfe369a196c32d07220cec6548386865b0cbc66a42e585ca0e3c1c1837b194d0b961978cd280bb0da4172834106ce0cb41b2805c8ba33a6c2238e9c866700041d880450bb20cca2dbc5d10bad16062c08acc83370c1c04e85b6827b0c240cd815f0279181e16f814f04ad17561848469028a04f2040c307017e027404045c994ba181a2c7c287029217542e445238612148a2b7cacd02b2163a2b5c9c3138a15bc2b544678002119c1994671861206640b0813c89cb0c1c3404489860e1222004c00909c919be188884a8cdb0b84229435f8f620d7a335c0470056042a334c6d916ca1b7a0eac2cd164e0b420e9cac903a62c540ea46678b3a2cd42cb4217842e2b2228cc5190211097e12f8ace817b0c3405e46658fd22b32331c7e5159919863f38acc8cbf1f8c56646018f1e2b22190c3210c01197618686bc8cb723e4567465992022b3a32bc00106651186184813c86370c6c230465586321d92329c307010115a6180802c86df00141b741838632060a18ec31d0ad107be0f78aca83b30764564465183a62b22039c00300e5073e0e78ac88c9f075456441d783ae2b22326c3090e6509ee13d8acc84fb09f45664323800e0c8a13fc27f159919163c28ac88c831e34564463f8f0e2b2231dc321154d18e647e8ace8c6f23dc567460d80122aba208c411159d0df6183868086d70024306433b86fa0dac643832518fa31fc644871318d631bc62c8c4306750dae1b5863706d6310c19d8c5b188a0da4172834106ce0cb402e836517b62bd45ee463798aa3164621833a8c6b39c42a58e7283a30744564463392760d8a318c79f080d18be5658159040e07ba316cb81125518ae565815903f607da314c04d05f9189e5038b8280bb01745f744cb89963d42312c4cb1e9d0dae1b58c7486830d0460d42e585ca30a2311ca23140d188612a8b1b04b1187e7958a2b1e5918760a6861c87270e4c1e0814d09521876059825687cf38841f38e228c3735543fb8d568c3339c44868e728c2f35543fd8d568c2b001417e46139b2a0c446c946119ac635946aa8d571a922cdc6a0460f87622bcc1d6407f80fe01f41a9460b942e179a0fac1f51595182652c8a5315bd181e53084aa8c0b16fc25546039212241456f445f8b5a12aa1f8cacd0d4a117a1bbc551031614b219ec7690ede0bc219bc23b04720b7219ac1510ac90cc63b8877305e10c9e46088bd05e1064671083f11c45002e19a8603064e0cdc19c8caf067a002c621819118960ddc1928c5c80170ddc192833118c231dc0058c908c070cbc66c433599da33ac3018cdb066a3372301c33919560e241cc837f865e335a19cc37f0c060dac63b83390662318a301cc8d06d631cc6358c8b18fe2c4c63e436b8672317c621833b8652311a19cc32903223132194c36b0c06181419c833b00ba0ca2302c3411839180e1728c2a80bb2b2c5f6805d17d517fe6d080071b4517f66ee80051bbd17ee6f588a28a9f3ab42a78eaa8bf33c842a08f2286db3db41908f6e867f3dd40048f7686630644628833f05ca0cc4617419186da17e41a081908bf30b9461645f78512024412a427784ee2b322f8cacb03fe013c20745ed9aaa0a946ab42e5984a027c61341f198fa31fc38f871905fd07b66bf82e51b01028e56581ed014607c22f4c30d05f9179e5038b868a0b3c042828f028803059c04f87df04ed0fde20083f705f90a061408acc8bcb019c03582528bc701ec03a82528bc31e2456445df8e1a0bfa2eec21b043a0b722edc3b1008a12cc25580e3015a0bf22ecc0d105f9175e43a89008bab2c1412b45d3959205240fd81d68b930a1c0a482588b8303b4412803d159116ee1e882fd007203b22dbc21d010113ce27984f505f916ce06280c705b916961ec83dd15f516460028137026a0dba135cacf120209ac47b458f850e09fa2c0c27704fa02942b9c28905f915c650d8a1d075115be38d871d15bd15ae4e489c51386271c17f87150e2e2b7a2b3cf0113963c0a2b2c25315fe095a2b1c30b030e10fa2b0c7210e462b7a2adc79d0f322b7a2acc79b0f422b7a243c8d5090d155644582f08a9f254c567454d918e2b3a2a5c91b122a0bfa2a3c5bf084107ce58e81f28a8b1a0c36f453591f62b3a298c97b12f20bc2297cd091a3d14ae6aa828d1aad14a62268adc83632b3c35081b10821149e34184888a17142c56e449f959607dc58f840e842f085c24f45258616042a291c73d0e65148679a831d1e6d09ae0dd826a89470c0c251451f9e023c0c4ec89db05fd125e4128303092d1476189810a8a372b3c4a884108a332c1c08245179c8a395a28aceb906363aea27ccf5709f1144e185810489ff2d2c2cd44fd8fd62b3227dc55107ad130e2618f6089f3130c7af44f7938a270c56f44eb94f629cc56f448f88ca123a167c2cf16620b2a273cac9104a139a274c97715021d3c4da44e78eda0902272ca7b108a2aba120cac90f1209043c344e38eda281a270c5b1043e1662247c5cf091d134e5678a7f0822097c0ef82fe899b3c0427b8f0289973d2c2e08f4c8993245c56f44c39eb60c7c7ae44c18f8e1f141784499919e126225cc7c30f820bc225bc8250dad12c63b68a06894f25dc4da8a7f159d128e11882ca893f08543c34499919a0bc20fbc1f715950d561aa835a892f20e4229449383c2) (ReplayFast.packedGroup 6 0x1e6e68187e30f362b22428c3e71c55212630f8efb0fe21bdc35383ab102b130c34c84f910911ab62d782250ac9002e1b686ad10a233bc42788150015214619d800a909f1f8c66d484b9d8e25f4764436d99420544651405d90960174324836c90972b241b6804100b921267b5833e902b0cb419c474983f61d223c8c0c30f21204e54089771499202e17885310ea21152404c96d1499201e56482f1067a1cec0cb480596c61b6234fc70f0e222b7a025c02f009615a2272c69f09c9200656580591596155c0b2819d06a51ff61a786568ff703ac3fcc43b05f91fde2d0859e87d30fa417e47f58b9e167a3f9c6a50c6d1fc67858f0d099a3bac77a47d581261f523f7cd03042234123f6cd550ffe355a2dccd0f065333c430943258a7a16e419042e586520c9417247eb99e20cec5658d111a261f8c67c8cdb06591fa671587e79c0238523f2cd030f2e34123f1cd03040634123f0cedf1de91f7643782fe8fb70dfc1cc47d99a5634ca3eac14f04a11f4e2d7859e8fa30cf439a422f9aaa20046ab422d845a08bc16e47cd8442088c16e47cb9c8e393a3ccc4f10f3106ee32c81bb0c6d1cd639a864c841f083c18e47c9861604023e1ce691cfd0d461a886568f1b2b3c5b5869d0f19065e31f81970c811ed65088a1915bd1eb677c8f0a8f4b10d417e479d8df60eac261869906fe13e41cc479989de2b723c8c2e70ac51e3e6998d488b6f06ec34e85b715991e36567840705fe21b432c478b8d120df23c4c2cb164a0b423c3c2250f0b16c42ca47838d420df23c0c69310621b5a3bfc70b0d1e1b6a3b5c537007a0ea23b2c27b163a09f2332c74f0cc919465648651162e07623b1c6430cd11d8618182d68ebf1dac3b382f08bbb0b742ee875a8ebb050c0b084608eb7050c0c284608eb31d9c2914757903e19863b6881889fb13f45b786608eab271c4e482fe83e72b2c0f9840e8ea7053c29f8605169e12a23a4c14b03ad1d062d8808b08411cce40c823110822b32398c237046a0b72397c0330e451cb60af84608e5711f423d82dc8e532b2429f814f039f073c59181d08e4f07ec0ff82fc8e4b024c21047238a7e0ea2384c4750e0f16b42cf4705959200ec0ff864e8c171db4305470382860942380cedb1de10e3e7668ea1071d1bfe73b8e8a8dfb0e6c73346ab9c96399a34ace4b1cc11a167138e3c86830d0470846819bfa38422ffcdfd1c2d17ee2ff85fa8cff356c6b7467d9ab635d233dc38d1a8919e66978d448cef34bc6a543818702347a180c30119f519d66708cfa8ce70c0467a461399c233d22fec5f90d0a39e22fcc39b0cfe398a1cdc39b0cfa39321cdc3690cf638fa1b4c35d0c2638a21aec3410bfa384a1a0c35d06820da41cd8dc486bb0d746ff43418bea0d0433c8d868beb176433b8d708bb3175c33a8d5c8baf0e343398d46871b0e342fc8d30871b0e042ec8d2087030d1c1c68d0a868f0c041c08cf6865f0c1c00983c9068d0c061bc832f19c500b6007800d0602015c237802c8a4f233c34483070f721a843404521860e1a5429343bd95421e92099c5f502650ca619486aa85cb0ca463782e50bae32121bcc32906f20ef463844cb8a42132a2a7c54f09951a9e29086a68df7153c35346f79dfe3c4237acefd1e211bce77f8f0e8ddb3bf478746eb9daa3ba2374ced51dcd1b8e74b839c8dc339bc74246d19cda3a12367ce6f1d051b367368e828d93391472c46c79c3a38ca362ce1f1c651af670f8e348d770e1c70443599af60d6235ccd7d06b11ade6a98d668d6b35446b346b39aa635a2358cd271a751abe6948d3c8017002c68b46ad80163452355cc6f06f10ca6355832918911aae6228c5a867f3d9419f43999ec60cfa1c4cf651ed10dfe7b18f6886730ce467f433b867233f2005c33900163402196c32d19c90ce6355837f07320e2419d833919591aae1968ce88d530cb4673433f9ece0cfa261cf590985132e7a484ca8d4f3d1c26546259e8a189234ccf430c49148678f85208a9f3c7429043ab9e320eaa1cfcf15073d0e76754839c87233a9c1c845159d4a14542a78eb28a2b145476046859cbe19fe724867d9c7619ee71286139c1e17f61ae8dfa870f372c1c343839b920e0a1bdcdc706f517ee6e1836886bb0e6c2fd85fd1b820d746e945fd8bfa37822fdc5fb1bdd0d666c7835886cf362c1b343659b120d922ffcd8506810e6e33c839b0bfe360c3098d968bff17fc6d246799ada19de6ac86759a8619ce69685f99a3a1766683838d99e60e061978cde86f3320c172432f8bae0cbc1c68381194a32041bc432f865e33422ebcc6d077b311462b405d97ba01721b6cbdb00b90cfe1de833f06da3dca19fc33f1ef50ef61de85d706da3dc22ebc33f1ef114862908f330bf23ca2290c5211e790eae1d58f310bf23c9a1d5c5211e750e7e1cf8f2f0bf23c921cfc5211e710e761ce854f1d6d0e7628a8ec487230e442a78eb487231454761438f871e153c758438f8a2a3afa1c3c387071e0d746ed438f8bfa37a21c3c5fb1bed0e0e1c1838706ba37621c3c5fd1bcd0e0e2fd8df486f70dec1c1835d1bad0e0e2fe8de486f717ec6f9436986d20dec1ae8dd486f717f46f143698bf637c21acc35906d2184c6cf43698bfe36b21b3c3ab06ce184c6ce43678bfe36aa1b2c39f06ca184c6cd43658bfe36a21a0c39d0682))) (q (ReplayFast.packedGroup 6 0x12b425981510a8218fa4d9c22505c209524d6c99d05e11c26239847505b91c1e383870908e60b72346c68d100526a616f825493472b2c02d855f081e084e109820d15b926760bb81750f52202a1e2c93b0789266e06480cb05b91ba62e886e88bc710f456e41ed8bc607b40a78ac8932f050c1e4498f927624aa4c2c10715f6042a035c06700d609524c0c8a1113e25fa47dce7b0ecb220c74785148dc7008400c8acd0ae6026c3b2442f9a06156468242a79a06084c68241ed885e07b415782a712ce24ac22886e312a22b3a371c88d00b62b2a2c3c05b0a2515b63b28acc83db15b42c385b90b0e15b422081ec8b7301d403d8254888301bc03b825486c7008400c8acd060a160218dc6db16be1b720f6c967085e24ac0f6806706360c2c565431b88a20c6c4a88ace8637040c02d8aca856f1db4412897f103107b64b3842f113e228449584510ada161c12a898100d60a8414c8acd0bd617bc1b181ed1ad623ec3b6897f056e041c41283ec83db161c2b68255130217ac69f82990542223c451831b03da110457985ef10ae2b7429c83ac8637259c217888f0b0e24ac2b6825505320a8422885eb0bde0c6c29c898687db210440c4363911e391c20b89870a720c6a0f6c967085e0d8c706888f07ce37e42c38d191a561ac443486b503da0d6435d86c71c72145c738892b0bc6053c66d88871886257c2bb8f531d0e16247a08c5506f217cc2f786e30cea16e47898d251a4634dc6998d4d0c2235246bb8d5f06ce35cc1c183651c0a0dec70c8e0110a638547218e2b1ca639043678e4f0ba239ac73f8e93072222043758acf1c1a07b44348d2b110e257c1bc86750b72348c6998d491abe35cc1b2837b1c0238544b38e3912a231ac42c86790cfe17ec72d83ec885f0244223856d0bd617bc49f898505b2260c217843715ba14e44c3c8a310ae0ec24c2c5870ada024412a807b130518c66818d050fca18c24c1c4471276107a4c0c021003215cc05e809a92ff1ef43dd82f092f3092417f49739ce210ec739495f98fe31f408d484980de257a2f1c5e308a2161c2b685e5109201bc0388257055e0a9c0838951159d21262c385e308a215b42f2825104a601dc15782a7020e254456746ff94ce18ea2f1c5870ada178c048856d12ce24ac223893b083d0fbe7108b491c450fb670686811c5a39047278e651cf63a3c28a88831dca21241c786ff0d2a1a147108e2307da0fbc56e49698dfe0e3a424cee11091259e4658ace92c72b742a48201081d224644f83308aab22442aa496180b6040a4afc07704a5076656481d915ee075a4adc2f1113d25663d586a30f150d86514836092ab0bc44a9c6890f56200a4a4c18f03260b7249bc0df05f924ce128807104ad24c65668d3f0c3635246af492f9e160eaa496c037125307fc0ed4573850e15ca493c8c511920bc2401c8c90d460df230bcd551aae185c4018ade924b100c1b887fc923f00c41d446119aca184469f8d48923b259c48ac7551379240646389510c5923fe065856891fb1fb411782fe91f70b246b5450b9e023c0c282850a916f22dc24140c1888e24ec21040bf817e030416e48b18a1a0bf44ec88b091f3110456e48f7888e24aa47ac8811dc523ce34882fe91e3143417e48ed82022c2c08148eb813e18da474c09f0a69239e3df88e59506293246fc4291602108a46bc15f04ed13ee02d84fa91ab014428c48d387820eb2467c8210d261b5a466c3630b4922f63d98a5f1499225e44b8aca916f243456748b3828e0942458c00305fd22be52e8a4c915b152c29a427b959a09fc583827a914f0bcc128476b888a1daa452c14709552276222888a9137228444f84c0912f013c44ac31306a511e632384789127259c53f8a4c911b041403481008bbf1c2c2ef488b8a660ea2055c25101560952444c113022a2b72425c0eb05f91fd65648747142e18fa122cac9029e00cc0c981d08487091412184aa8fd716bc3fa479d8b621082196c36d19e22b2c5648cdd0fc60cb467c8d0c8dc70db43f5461f8c3e1e722a7c61f0a9d17462e886e2871f212c2e8838e873f187c1cf45158ba21452354c36d0d5117ee6de85fa86f736f41bd45d986da01742ec8d74870736f41c146bb9b7a1aea19dc36d0675221e1b6832c860301741b6830086730db419c439b80ba36f41b6839b1cc10d761b68dbd00ba0d721a0c05d06da36f41a0467b86da017433d45d786da01742eb45f980ba36f41b685f886d301741b68dbd06d238f2339c05d06da19ca2fac36d00ba17d2442c05d06da17646b7438186da01741c0434786da01741a3437986da01741bc42e586da0174172438d86da01741c68d4a8d63002c35846af80161aba37ec36d1b7a017437e46fb8c3e1bea265c61f09951a9e30f86a68757187c1d546eb90961baa374c84b0dd10e462e88390873b174474c839c9107212c768488190963b4a43fc16308c121f6182866c90f7074402181d690f306640ce82dc834f13cc25641a5834a069c16e4877959214fc0e8803d00821b5a438c52b1ac50c6e42b831b15b921b6564803d05e61ca2435c031075d21a66aa82a31aad219e1f28039075d219604985bf083d218634e853490bf0b840ea485d98fe1c4c63e485b86060b4a42cc05d06da33c41c0485787c20f8c56e485587820d341ee47d58b7e1f52429c3e71c5d) (q (ReplayFast.packedGroup 6 0x1f6e26184f90fb51a667758ef5149517f634c84f88b4316842e3859a8b8716842d38adc8a2b22d44a88a04871f170c52d84aa86db2bb45728c430a2901765768c4315ca29841c78dbd00ba0db42fe8e8a90b32b9462188588c3f2bbc30f468595da1a122eccc4315ca1762364caed0d91145e57685168603310c180439b95da310c5728a6107350d066218ae5068119ee6218ae50cf5175e6218ae50bad17e65768ae5188629842fc4673988619ca2facc4315ca17d2442cc4315ca22121c0cc4315ca0e021a3cc43068d0b9662182e48a5f2b94297438d95ca310c1c646b195ca1ac2005cae50016349c69e46fd95da2b946218a610df9130e57784c289f32bbc27c4b2b95da3902594cae51a492c9e5728d2295a72bb472149438762011407185728c97192c56983b08c97250c32586d6964b053c2d784b48ad314c43a889b4809301242b4459d8b3a2ccc2ca43c387861462569c44715a500b6019802c9643026c0814b1f888e0ea258ec14508c10da60a785af09550d765728aed18860d743428af106d1205657786a710292c662958d3e96272b240a481d9015e095a588c00715b92c3e6b08d2b0cf10a6e14d8adc961b19f41b24b0b968a0e9a584c3c1075d2c1e5648145160b14fc0e84b03828e2a5a580ca17140d2bfe07580b305f92bee42087a70ead013603c804d126d2be61e083ae95eb14fc1d34af3829e2a5a578c3ef1c192bbe5678f53151e3d52576ce3712ce38e2357cae51a4a1aba308cd4f0c212bae36d8b610dbd0a7e151829f05f92ba60c68aca95cf05143964ae59a32089c68d4871959a35046a688708b3316642c94ae389662c6c2574ab19dea39ec5584ae180760f941d64adb8e1200941d44ad991ea3be248fc445123d2b462228ad0958f163c5634ad78cfe17ea324c64900822b2256ac5ad09652b4e02086d695a300e41d94ac78ae60bf40488258958b16bc12b464f8e4e052c3274ac3959e14d45c7865a827b051c09e4ac18ae60a021bccc4306f12a4e69a8d49152506e641c8e18836b06e40da8534957f0254128459996a6166242ec7af0f620bc214cc3c10532215a1bcc37905ca21746354abd8ee2193255dc9bb16fe26f255cc10f02360c6a55bc6dd0db60c6c02082f703a10fde71083f71c452ad61b28d5f1ae52ace05782fc95631d9476f445385be114a557c46508bd175649d85d4955b05142554075884201d421445d58d2623ba0b1c1630ba91456530851506da36f402e85fd1d210d9653083648bf729842fd436794c20d9a35cca610d710d66530835886bb29841ae434194c20d021b4ca6106d12aae2d6846509652aa6527869e954f0c0c16545a98b4616a45224aa58b520c82472c8c711c92a8e0b284ec9543250c32386d6953f016c3e44a9d829e0b7c3e6808b04a12a6e4108818953325c44e947d99ac6184430d87d8952f16fc12849898a8226244be84aa952b340c3cf8d04952714ac6af4979832e25e43204a4b9e0e3c242b38ed70e010fa67808f0313b6292a0c8ce211c4606441f4482794b6224a40ec81d104e2b7a548c29504fd0cd653883349517001417f4a89811a03b2542cacd060a09f4052827694632b3c2038a310d3a104253ec28704ad29ee05684b294f313044494a7385be24ca4bac07704f9148e4ba852286c7026c1b14a7185160a1456e4a6f813626120aecacd050e057413d4a6b87ba2bec1ec4a678f6e1ee41784a658aae016c1e948f9889623e2531c9330c3a0bf238dc7510c9914462af8511140d1c5638a871b0a3d29866c082f71afd0ce619c8cf119f1292e78088b11e0529260d682fe816b094405a8252948f2b2440f87f48f0b0f243c24a45840207f456e4a438d160df2520c2fd0ae6024451fc4410b7201ac05e4a3d866e1c242304a3b9cd23be473f89f711e9243e544860c8ec308643b0466190821982264c90f099128e612b8933015e0f0251bc0950dbd28d61a483529467024c12848d191a22b3a518cacf080e0bfc4378658945f095c516cb0504b128ae6aa829f1aad109e2138b05085128964a88ace9443227c45084b8943b0b3458782d28d6f022c06046b38d6e1acc6aa8d571a9a350459b8d3e933b1c242d68666837b1b640de86d6930f0b84440c22505ad1bae0a386708ba3223c4c3439d8ba21baa1bdc39d0dd50d961b2837a86770cec68843398672344a375c8810dd50e1e4408ee487070e0c6de83871c15220e1c18e0690730e0c70245158a2a220a1c8ce9507210d1632483448abf157c56542f785ee20e456447fd802a1ff2392c5bf0e491d263a48ac88ebb06143ae432f801a0cba492c179133911ee23d8924941f23243c148b18a1e22c2192c443064928363d7873b0ece19323cdc79b1a0919d6354867494171a2c504c6a30911281649d892a820f026c0834a03911e27f44c34a0186120b72346c7ab0d1927be56789ef00da254403c845112c22b2a416c4f70ad620b436d49ff9142227c178410982122c3c0814961861625824fec53d0a722b724fdc0c90ca527e62f9859493ef3a4c1c849f592fa25dc2ca49f1959e22ec350841093df0f1456749eb833a27a602c856893c7150c19049e185c60b6456e47fd8e561ff24efc65705b92776323864907512756564863d0fe9274e39f864c939f2b34181815f0501271e4e3886f13712736535863a9383) (ReplayFast.packedGroup 6 0x74c56481551d0e2b3c28a88a3113e228456580411a5604ec2af8a0715fa0cb45668187043e0c4c56481e90c56263455d816703ee06dc0d98ac50b5e0a2412883c1083a2bda0f4cac905be1ca20e9c14f0b5e12a40e9818903d607a459f8307045627fc1b28acd013a040c1408849050e15cc1e08b6a83a72b2429f85af029e12a45a48afd0abe074c2d78ac9029e2a3457782df0ad207442e9835b00660f6c59f83c1045624ca0e9cacd062618ac10f81d300662cfc04e810310920f045a74365829e0b7c3a8861d126623c455d41d3959a0c4c5648b49075a074c1ef83c103ce15cc502432d9142227c577897f13fe1c6c3a8898b157504ee70683e71bf2337444383390d5e2ca41968b271a721acc62a8379171634d430886b90d761b1c33b8b871af20d9c41c8e191c5e2b4c3648c6b159615242ae8afd19e22b243f181551dd62b3c30c8f1315d20cc4183868b15de2b346a083130c5614ac10f86790cfa0d943f48b2b1caa1b3c72d8e691cfe27dc1bd813b18aa337456483870eca14fc0a78e7b1cca39445c785fb0bea257c16f88110782192c0e8413b9df21bdc40a8b3f0a7e00cc5a48729076a0eb40e9813b07820fcc0f38a04902b159c5e18f0b1e822052020c93b1592233c02082df0e512f2632583ac975b357c5864a93975a2a4a1f9c3f30ae52f1e72d8e64978b027c2084bc38982209a5e0c11b07812ede0a882508bb317641b24b43911a0f024d4c9511255240e2d683c90b3921f62d7882d8e1216520aac88f02a916a6200890282ab2b2456581870b52055443e45dd8b1e16c45204155959e24ec56585a906062b240c3855f0462055453f89771352226457e802d08a62efc06485790b0a228c1e3856f0dc60f041ed835b136a26fc0b38401047a14d42ee840700062b9a0aac155167a2b220aac5a904622b3c56583031592061c41682df08a62efc06580c9078a05542f5889908a2228c57e8ac5168614fc384828705120a1442b8b49169e2c925b5c0dd07b52d3e5b583da905b2b2c2d483031592061c2298ac901922b2c0c3802d105a2cfa573c3c105fa0d2c1ed482d959e24ec45183c5129e251c0648ac91596061c01686930b5208c42af882d1576059c3848ae717422d3c4df8a8f079226725a7c3c906a126a60c3802d05be25dc2b18b4f01922cfa2d4cac9167a2b24565818706162efc5668acb159e0c2c49d8a8d1592061c2af8155166a17ac44c8afd005a2f0416f85630192228c1e38bb7157626fc0b3835b03ee0f6c0fd81fd03fe0f841ef885705fa16a4150809113512f060c3802d17820b7c2b14bc1959a256406489ff0ea22edc55d4bbf85be08941694bbd8b5a0f244fa4249849226da5ddc7090b390da63848368977314bc33b4835887a17422eaca6d0ba919fe33d852b0cfd20b64168a13106a27325dbcb3f13961c245bf47db87560e7c3ed4bb5875613e25d9c0870e112ec61968b26975f38b45954bad9746357a312cc7f024231f227cc4cb073e130c312838909f20cfa58bc3c10c1d12ce2598b17095900b6065802c975706145734ba983fe01ca5d3c8b109652e9663e812582460492521ca4305e12e8e30d8d40914b22942fd45e99e023c0c28f850f0a1a17a25d0c0c90196266c0a28a3c973f059c4de4b9d87722bda11ac18504692e6e1898100973300cc1d64b95870e3be25c9c6490dad22965b0867e8f531ea44524b91895e2d4c2544b8f9bf238341f38b38832b065436b48b193b622c243ec0c310f92e361bc879118a92e2e66e8ac916eb2b2c67887e316e92e2670a8b7c89e316d427884ac970f24c42958d5e960b2b2401e8b04970b0c6417e4b839aee0d9a562c14f158924de02a89369703343459343b5876a0ea243fc3df0761050e0a1887e96ff14fc5924b7d9c562caa5bcc08d07810ed61da83a696d3357c5b443f387e629c25bac6130a5d2dce114822b05b92db622883bf1256111c57b436f87be0dba5b5c0dd05f92da670a8d7306ca38025b3cb3b1e052c561298b1504a92d962978d3496c70d6c4df4b618a5e19e25afc39f16bb189427c4b5b9c0638525acc0950c412d5e7158b2b1c9d21464288b2a89d713ac5264b5595920b7c0c381d896a30a7c00288fc968f091438449319a6a24c2122cac905be0912587c8f51e822d1a498cd3f126235245874b4f950228845a6ca5b14992d2e6b983648107020c3294b4980760f941d64b479df23c2c40ac3ab102904960928adc968708642da828b0c0d2d063f48b2a95ef0ec457b83ae967f16bc0a7853f0e1212aa59ec97d12ca1eb629f83688c3f1bb447a87ad0c3d2cee286850f05f922963a889d28e6f1cdc3a68abc846b08d457346858b5e22921a0c34107ce1a1245ec97714fe22f259cc6810d091eae3d487ab05e12cde44682fc9667026c17e4b31950215a2597c14708c119863df8660963f033c1d442fb85f60b641694861959e242c4304aef8f7a257253bca7715bd2bb62a88aca95cb0c244ff4195832a1b6a3f4ce0d1bf20f9c3f44a6192761b5a4aec6a314851f6e26586250fb5209e45c882690a338347018e1510a118364ae860c89ef13dc4df4a4b85ee2094589429f9aaa0a7c6ab4a0581360a024ebc30d05fd1fde5758b1f0db50be62e387f6809300bc02442db85b60be416949d193a2275c56f45698ad20bc2272c7ab09c9)))) (q (q (ReplayFast.packedGroup 6 0xd6c45483d288cf0d3c2334c2d87820a5c58ac091162930ae10c82df0b1d30a622885a515fa0f6a613c2190332051c3964c258eda2b22085c10b020a2b3c04f845115062f8e463863694670b842d8822514652f2611285b1015519ae051840f0cd60bf25c5cbe30a692446488891915bd1fb65c587ed15ad24fe223893f07610e6e1cd896900ba23ae30c8e4688f302540498478915f23ac08544939cfa1d9202bc7b3115d014653583d700a2015c17e834b05b90a0e1438282805300d401481028893254422443fd832a124a1fac60f17910a66143828905320fd41fe82fc82bb0574611c2fd07820d345354c218122303458a4c1f91be037c06b8a6a8e73054439c4633917e18ca60ec3cb0ca5306e31a8968983310841d48b93812a2e4a5dac0750bb5297652e8893918e224a0c5cacb0316154458c42ed85da095a34cceeb1dc23bd434c8f0d1769305e2af834907a630565a283d4982702442dc842a98230b7423789e990f227a25e7c6a9159633c467c8bce821334cc4388d4f0fb101be033810900f201bc211406780ce01b42114c0f8d2624ec36d4c0d80f601c42114b0186562c02357c20915950e361bc86a919f22e0469a838d0d5e14ba605c7b106f930262d784650b29301e04f86389643175c590432d9a820cb22fac5f51e012e6e04e8b9a980b021c45346978d2e0df25ecc00d0792022c3294b4f959e25445a747ef9a06341456587ef17b1300e04f86f9020130060a88476963307fc02981f2928b17cc3c346ff9a562b346a0852b0735176649c86fe8a5f0de43548cf91702184c29789451a56175c2ec8b1916192fee1b98bfa97ff173c2cb44f5829a13d42564bf98b6a120a51fcbc3147d23360a68bf90951229e0a788a68aab1d9c2aa48c3918623325fec1470ac92fee0cf846d0aa217cc299852c83f32fe425680a9014207e253dca7b09552fde5fb82dc97f302c405381f8881b103438d4bf796e602fc0414bf587ae03441e944ed869a13b22aac55508f12fce04f8ac291570d6c45583d297a30c445e84bf1832e101a5bcc14d16f12fbe02c82dc943f145c3664365943e0d925f6c68b06352fae77584da97d30f8c3074be7959a087c2e3828b04f90a5e1ef83e5052d0fae2b983eb14e12f963f28a9505fd0a7640f87470c810a5e14e829697c70d6c2d24be19076180a430cacf151a21825efc34d05f928fe2b98a3f05f92efe09d8bbe84d309841348256827b086c09e4bdd86462b725edc82510312f6610482fc87f70c4c1fd4bd780a60f5a5eac45112550bbe1028adc82a72b7453882ef04a905060a081530e6d0a3e147885697a725443164bd182ce0d4a3aec1510f761c6a14ec2a1053a0bf2281c50306390a0e0ac8282845308a43ae4bcf86522dde4278b8082b7056c0fc465f8cbe198c5bb8acc947f023451f4bcd8d4218da5e5c35b10ea0f62551cacd0b9e059413b45378b9e2a8a1bbc53706ed0ca633a83291109261e2f980c3130d29be0878a6e97870a1c5e147358e9a1cd25e1c14d0ac9261e0cf830b130d2dbe6af836683d731fc63e812112be07ac59349bb937e2dbc4dd4bbf82420bf227ec4fd15992e962dc82fc970f2e1c02088b5159d2e8e71786c897332b5c30d83fe80832bb40204b8b87fe19ec30d8ad6971307ec0ec4b878aae2b2a5b6cac905be2db25bdc23b01921e225b6c14f03ad2d9e1ba8b98969f1a9431c4b3d9c1a0f9c5c4438980060a7a19fc389067d2cae31c8b7b0a692ca6410881891df23bc3aa4b27974a31fa590cb0d174617621c8ce7b07211fb63f681f0931b220c70c423795da2632040c23701012bfe63f856118f923be348890b11dd1ce616f825087331ce4326437f86fe0e62569c02d08f60cda562c2e50c252a7671788d49527396c34a4a79813a194a42dc18710b528f61728a058a2a31aa4e8c5b1012609524e0c187177d2636020855715950f0e1df83c293173b8477a8f0d0756132c1c4833f16ba0e7c2668f068aab1a2c2aa495d80920b724a2cd2b1a6619dc5c349319cd639fa27ccf0709f10ffe69585d715ae2c6419643f9846e0ffa1f9c95112550a6653883f907e50a5e14c829710ad0ffe566831307fd0a6e6aa8d570bda0a6a0a1c18f02851d1651088e48cab1d1432a4737802e004c51e46eb802a003454e4661904a198235cc97b0f5e1cda234c46904421baa1c1c6b907050d661ac83828d771ae435d44c386b21aea1c4c4c307110dfe261837e8d932b4c36448f195a6395246acad31ca50cee19d8b2886730ce459443679af20d9a442cd0f164d20564638a788e6712cc4e04227844e1cca2e0c2f70b81050e10d81428ffb22ec4ae47e9929a114402d83d68f5300443fe423588ea08d23acc96b0f51139634484e48a231504288434582a20d1237bc7bb12d61d443ac46af952624c20c9c07b15fd00b60c9802c8cff16c41e48666806f00dc08881ff009e01ca2fdc67f0bf5010644780408cfb1c24481464b82222352315c22b010e09422fac9d11e05174e0288121020910762d78594876b0d2c32b404195922cf431980408337022c0cd4083812e020a1b2c9450dfd06260c4818505b90cb644285fa808301044368aca83d714240f4c50705f9074e5b38f0082ab171c522413b82362c82020cacb15fa05545678ac90abe1454451889f11422db4020853f1692) (q (ReplayFast.packedGroup 6 0x266430e8245149a0f0417e82dd11a22bdc0028b1d088e177c3e98877101a1992121c541142a090a323c727081d153656580bb0b5a0afc447847b0c8e0ad441087b30ce201940308a250842153447b467185ba20043978acd088e18cc1f64647828a19c2243ca7f159d0dde0a785bf16aa28e457b405980b20b1415f82b10a7e0ddc40b88110eda16b432387730ee2121c31986c111221e0c567464795e6053c5b68095147224fc43b43778592016400489770c8e0ddc56546478c46228444f84c118a62aa44498ace8c671dcc3b8848712561b9c3c5889088cf250449184ea80b301643e387c513fd016602c86c3159220943b688190dde24ac4638ace80b32b24412876d1032223c33086ef0dca21145658acd0e221c3c05d82c5057e0ac4273863f0bbe0544002872d1142016420e88d104be2b3c53f405988ce2b2c16282bf056a0ac403288d105ba24ac47b8059004a2504360888b075e0df463889770b5a157c51184eb1472103a233c467118e2b3a233c151125623dc2d686c1113e10841be806105e20b7439d802504ae0ebc1f28572883b0d445678a7f17c509be3448a0e817718cc44780bb159a09bc0a8814f15921db456788bb13fe22843dd855484df0afc16480c3058a0ac42d7841d01762b3449d80c9019624cc12880951596119c41286d70c9218f4137830913fe22ec567426f85ba000413783c1159e0eb41e288bb0a821fa42af8c6e88cf0b14158841d12762b240ec846717421c9c0f38b7f01ba038c53588988c67030c05d8acd05622b2c49d88cf0c921ca431e8acf0f4e227c45d880a8aab14c438d4467959214fc5bf8b8710f60bf406e80e31186195a20ec2c5083a003c565441d8196032416e800101762b3416282b50aaa100c450846706a22b3c45d8acb1662016c20e455581960afc1648784883b157c05140bb8196032420e82c9019602ec00b8902883b0b746138aca84df14cc576852c8177030c05d8ac9104a0afc158841d0b5e09bc55085551436191c04a8bb70c7d09be20e85af057e0b1415a82b1190624ec45f892b0592032405d8ac9159e251c4a7863317aa3204412876d04de309c565426f9336100c3a5859f06a2195c1da8a8f12ee293452b8a510e6e2a3c565805b104e059c130826f136a18844b0855f012a2ae4621482783ea0d4c2ac851107720d141d6473792ee1db412b838f04d215cc2888896883b2b3c39b40bb959e209c15f82c5056a0ac464182c9116a223c29f83c508a222640618c870176223c44c853f169224ec4108c0f119e1924565853f00b6052c64240bb965a16bc0a7841d05120a1c12880bb0782025453583f5104a08da643c99b046a2b2a642c13b15cd209e64088270f59199656687ff0cc9320e28a8ace925300ec4944c818f8e1f144ff4c7b8b5e22ca63cc83d103131de2d6845f139612d20d4c1ef03520d4a63ac147002e2dcc2d7893298e73bac26f4b8d951e29fc2cc4b2b951e2a342cd823115990cee19c833b110e1aa46778b8d19b52bf6565805b0aba07ba4f4cacb062e2caa063c0c7006227a20facacb03ea2bf40fb4449959e1a94546844898e3227c4508c6f867a14c45034c6d8b9a17bc118859a93af1f944eb87ee87db1efc1f64b2b9596157402d844f07ae0f0405880a703dd0c863b6832b154e2b2a175c2eb0641194e5958ace890718d400187a4847308e458e409781262f22042c085012e194a14ac55f1369076e28382950905052e0fd814b03b51fae63f87eb18f931a621a841e98cf16b42328bfe90ab215417e4c6590f2128a631cacf14fe18da268c4d106a531863b28a93952639f262fc21917852d3654188b912da2d32259c46509e612ca62ec7150be9311608d80bc8ebf2b243af863e91030b7c4404c418cd206f45244c2f8c921b7a60bc28b0a0e120a601c2f30fa92f6602582dc977f16fc6204a8f951e2b3a117c52b045e2b32596c5af044a181a590cc2b18890cee19d8d030672221c66e8cdb165a341234bc3710d2d2c66590852e8fd71c4c5df474b843e1faa1c6c1770e950e061c0838c93d300444f4440d82ea1032525c82114952bbe58c8aca931708ac5ec41419452305a007c00f02810dde1b98376917b262c34c4737917222f22c9c00f0e6d13fe27f85928103101404048ab914630ba233c37108cd11c61888c02827b11c409e483788a222aa1b2c83706c922ee45d8aee8f4b1e9473842db84620b6a62dc01d00321fba62cc023003e1fba004c957144e0022275c60909d5298e0a782df044a298a629c14f18b12e7601d8c528d2f2e7432b46838d061a5a62cc53f0c09073e0e78ac88fa716bc3e982df04d1315e0a682568fe72b3c54687f298a70f941d74c51863218d2554ca551551313e2af8a06956707d40158ab291af2b3418188d687bb0f6c57e83dc879b0f3432c4c4d906e18ea625c1510e7e095a10ec08b043a0942624c79f0bc1060e14381fb0305311e59d84a88f4b39cc4b987a4988b0b7c5708a40988701f405083c100a116ee2dc85ba8fa32b2c18585f08e971d2c3e84c418122094a61fc1fd041a0d0a108c2fd0e4e08441a14c3d843e29c412b4c3b87be0ebc451402b83ea00ac1a94c3987a20a444444c37964607ba61ac16706a530ce50b803d159130562ab805b182a2992618c075126e10a2560cac1159902060448080985f) (ReplayFast.packedGroup 6 0xccc47b8451087a0c942cf8a8f159e251c4a7802906122c0c067837713fd00a616e87a906a20ed44bb8a4d008a25dc567859f151e1304192812905f21734014826716b2200a014c261012a02441be809f052a0a64142802884c3188414c828504c600a2094c977159e130456688030d462b2c04a853503a2016c57980ab084624640378ac907820adc028883b0abe0faa022c9ff1596016c03780450b3e0be42e6826104ae05440a6864d05fa059c56581f506a604a41f64045959a1034598899f0abe1072000c8a100020f245678b0318ea2cbc0a38045012a095c41280a504d21b5a000c8a1084201d404a8acf008a209400086d7049a192457c441587921054581441d87260f5a1f6c20b15b909861308a7103ea04a455940298ae627f401483ac852b095c1408167052a310a1f5c7b509c50dde04a880315990cce4b38595118e2b3a134c3c10c920eba126c00f1595090e5678447008a20940008309124e090c1848927165e0c244ff8959159a057c5654243960631d45978147012a095c05283c115ee0ec41d785410c9230bc12085e1035a227c4ff824d0982090a126c68310060bfc5668005019e09342cd40578a8214cc503400185ba0f2400083b50b2a167c03a8977118e13045478a4d00ae1c8c57b853f038e0f0425a85c90c39015e12689dd0bb6291c02b424d92ee14441a480a3081e0f0417e81b380860eba02bc3330c3a053425a404595922bdc29f8057159214fc1848145163a2ab449381d9096a28e40d9804505e225645668bab1595015e16e83c90002165403a83330982176c52e8b12808b25bc0b3805709fe12f463b804483672a3c53f859a80f302ec06582c5057e0ac43b9876d15962b241bb8af70a7e1d241e0807508060f245d08acf17560514556816702c22b3425a8953151a272c2988331008b21cc4dc402785920b1415f82b1008a16b42ca8acf00ca259c20183f317a6111c44f88a10486009c567830905e2283c04a86891605009e16e80270e5e3092013c2b1057e0b1416480bb008a16b42ca8967159e0fcc5e9889f1142090c19284470806019427f82b505ba009c012872f07520ebc564853907be0f941f08bdb10822b342d085cd15ba06cc56583df0a7215041f5826902a205341268c3f0782107c03c832284d3096c04a8091141e0f042988511014506ce2d681b31481090e19284470b5a13fc42e897f159a17342fb80cf0f0a00941d483af0a720f841e081b3829a30f2067cb2f028e09a203ec445007a1c8a022c2bf0562011403e80cf10221db45658ac90faa2bcc04a8aeb0db6111c1bb40cf80fa011415f82b1019e01f42df8045058a0afc15887d515e6053c04a80910a7e0fb45258244819f2b2406784790485033e5648661159a20942df82bf056206cc2df82bf05621114067886718be0ebc1ef8a40836706cc04a862104a202ac1448151078209e42a0863f0d96121c56741b3904a0c6c22381b287db025429f83c1127e2ada121c5bf15e6300412841b38b7e0fb45758c2f159a0ebc1ef83e50ae6315c520407d83662084022807d0eda224456486890a7e090c122407d858a01f41648acb03a200244bb87b31536188c41e841d090e2b3a20ec93508cd0eee04a898283a314cc2a8852c83672404567407d80fa2404567407d8a82208402282c5056a090c122809504f207440eb83c100fa2c6c05d81b3088e121c56741b38a822b2c15f83a9083e00940d9807b00da2b2433089cf083901f60e880451042150405d82790486091404a82c5056a0ac40fa807d0776129450b8651004a0e5421083c88777074416282b5008a20842a080bb04f2075c1218245012a0ac416482bf16da0f0419285410f6619845088a190eae20f4422897715aa12742578437083e108c22388d1077512be56683c107c20f8c25788d109d624d4567894b125512be60684230b3e01e42e68bdc890f231c4d4441d88420f221ddc9a9159d075e05480a103e907462a08acb058a0ad415881d10e92029c50b84ae83a315042e48045104202ec13c87b3058a0ac42a085ad08be262450b81d103ae0e5461888d1159e29fc52642798762111c02c4245985e1fda053c0b1014e07d2121c445163d01661d686490c1e1b62022c0590a82090c5648a170c0a01641218ac914221c3c388876d1436285c1dd8bdb108a09143048a1915be1bbc372882502a202ec2a085bf15c60534126841d088e1b040228421083e1f3c3fd88d104f218e220ec92b118e2b3a122c2431592198456680590eda0ac415f85411436285c1dd8bdb0dde16fc3028ae3029a09143108943088e24ac4638ace87771f1c3e289fe848b025404980910bb60f0422383ad0c9212da121c0590a820b2416282bf0562121c121888f159602ec2d680590a820b1415a824507761ecc223863315361b94377841d11a223da1ddc3b107be100c32b80750d2e0eec3234245857e0b14386870b00b2121c41080bb0f6616b4565854d048a150458e8bab155a059c566891d13ce0fb2122c9ed15361bbc122806500c2108447b88c7159d091616e872f11ee231c567424395e616fc0a7809500c2181c121824518a6203c3df84b5142e21dc5668447128509164bb824515e602440a785bf0a82100c1da84ab096a285430e8ae105f909162df860715e6024404a814f0a822b8462984b5142e))) (q (q (ReplayFast.packedGroup 6 0x1acc1948d371a560b8410c80c30cda228c2728801031e06ac6778cf91702340c62c83c9076628f456743b3807a0b8406184450ff60ecc49b842689cb227c45087ab05ca2b2463584e512ce2b3c51e844506651396272880a86772b2c19d49599a822b34005852b0d69252e0058d390d651f6629f814a86770cec354833912962b3469f861b0d762f3c69c8d4d0fb1252e4a583030002336c173803d03f6223c4ac494b86761aa419c800b1ad6130c3598bcf1a710cee4a5833b05ca31ac66e876d104a336c447896f15960c2c06182e7007a07ec4ac496f959a210440c87bb0f7a27fa19dc33b0cd925662228093187625561e880ec8cdb35ac26180c30c360c14336494b99b6061c565494386ea00340638aca8c3734fc566800b0d6a1acc30d8d2b1a6d22e645c8ace865b175c19640138026262a49fc3490abe2b2c0f78b2304c524d618681d2915f087c5e14105820a1144457441d862e113c20e468588ea1a120d4c1510e3619345668167062606a2196cb990659240602d8b9a91a305fc0bd8a30919700540068b731809188e50886228c2b257c312861503e1230e03982fc8acb02cc2b248bb804200641708573011a0864310489781860c14537489587921e1a325c0c30c95224e565855702ca1f4c189805b186d222e01f803d0c7d206e72386ab15251c3e3d3881b0e1d0fbe59e83ef16f91a062d78465043e2ffa2a9cb7d175e2bc4340436b889e154c1b5487b95ae316c54a8b508e4b111439247d39596016c2ab87d290ef00bc16e487385ba00cc6084855802a2cfa360c9470d81214e352865a900b022c2a347ff8a962b3a116c373033e07420b1c22d02c60b7236ec8050db9066e064819a851b1ffc1468acc908b08b453c43439592285c1a14827986e0d4a263c4c7104d20a670683e70d8d209e26783d289ef0d6c27b41f390a2393a068c55f14520d240f983d315960f5c06887269023102c738480f888a0cca406c0870b8120060c384808357061c0d58cef1a061f123fdc10f15111b4e567832906f2315436985151352232c04985b1088a10823fbc109170507ee565818703f51fce43c8aa68e8300640108a408d8b07ec565454398a21e92126c24d1ce10ba617485eb0a862a9223ec4050e8108a623e82288d7b1af43628af11c31184e1bc86128fab05942d047d39596059444a47cf864e08da3e3c95f0c4a2e140f847c599f22e023d4c93b17d90af615e827105262b7a259c021003a16b425947978462216a3c5ca7f117229320b6c16d14e22fe23c1c9b9172e26da3adc46f11ee1cba3aacd4d1ac51d263128b508e6f24ac46489fe8e47228c5704377942a0dda388c151145a312a387c83b10311bbe54a89d68177260405d44d1898e1342373c8bf131d1b863aa89ba8963285c25846d9917e24ec49546c1926a24aa271c55f0aa2138a34bc81b18f107ee0ac81fb03e90e7e216841e86ef30cc2a0837680ef38344418e190d7a214c28b88d51cd21b8437486ed1cfe27dc47a8ef91e160eac265837f16ba0e7c7838ef51dbe1d9473d80771cc919ee28883d68ce3024412d4665918e232c3c346519ce239cc2188b1112210d8e1b18acc8c8f0d3c53245a18b422b2a31cc8250c1918ce352895104bd18363b688188c0f25443f9460592a60cc459445f78e9e17264e48965137116f645d89fe82c32b2c02d8acb02c216862ab835286ef2c2c1bb454d91922f3227fc5bd13c512f60af875a896f12dc4ff43998e9a0e6225bc85d04dd12d61018797159112be73884311ce512961e0855717ae215224ec3c1069a0f62242c06b0882258223cc841056d119e011801f159205243938b5488b7173420ec55d06d510562dc8091181a02f21dcc9b90753157c5e5439587be0eba1bbc54118660ea2199c0930b621082130ca131052250452a863a832338340c886c680ef38041304069959607d4393806900ee0a02162c26f12b50afe33d852b16190ad63b887588563157c6384299913227fc5738a00852b2a1c4228a270c1909a661a89d284c7157c51a4261967a393a000c00108e611d44cd4065850e116a030cb5315b601940308420849b2444739424387be0f94520413b829e21ea094c14d14f9033e564853f16a61bac5a340bb8eda2f6a03ccac9029e2c12014c1671419000645185bf0001009e0a883428003226444780270186032406580bb05920b1415f82b50562000415882c90176032406580c3058a0afc15a844700f2090c4504001800200a401380c310420b2416282bf0562205c3b6807915960ccc56488f70a7e224422887490d121e2c36d86d7013e19244b08bc1075900a600088211596016c01486490dae06f404a8689008a16542cf84210f662a3c1ca83a1019e01bc1ee83d7090a0d6c2af8acf13ea29745d389be80532b2c0e88001064a04a409d8689008a033c565805b049a01bc014424d87ae0eb42af854118e104ee565805b03a2208436d86d70c7a0ccc495889f08a22174126806f02760f245668acf06122552126c02907ae0eb42af85490aba15042888c6f12ee1e2c04f8acf12c2200c09285a1159904a602d8ac9160e194429f82dd079207ec1d6865707820edc03740cf86662f52022c3c915c900a61e0824d01460b741e483b90cad000600088110eda2b2c564872917262bca000c001114210542ca889f0982) (ReplayFast.packedGroup 6 0x63c11c40c7801a031a1fcc17708190e661bc860486c30894604435d9c8e0d7440d86950eca1a644b4839b09060d84706430186022e021bbc68d13fd0b9e28b86ce849b18d43c9824c80e701cc447429d8b960c5c1b541978ab207d20c6cacd02ca0fe2039c1970ee62b3c3b8807312b61ec41374073913a065c3b68ac9031a2b3418986c51592111401e88a3072a0f4444b8072832f1dac44e8acd032e228c173803d088a0a74087808f000203b214ec03d088a259418983771612281c0ac893e832f1dac567889d1146227c4508ac9142e0a744b284b1144e2154311881f0e8e065c42e8001148e20641278399116a176430184b70df2146a25bc8c307be1fa41e243999592285c14e881f113e228442e881911462b3c0008a47007e27ac4b284b1144e188c3a38197088a30ec46186f9096e09bc1cc8a990b6201144d789ab11be152c56148c3849e00fc02d8acd062629bc337884d077a1e8c10883d10782230a44ecacf056a254c4ff476b913a0dcc3b54af98d4618da44ecac906e61d1c40f8a170eda222c44e464f959214fc4ac864e896f227c25b48cf9276233a38bc5cd08391c5662e87170e292b9632186de956731ac6788ac48c9f193c17e41b385ca33e4572867303662aca578caf115390a3e14783c095171f9454a8a8a93331f044cc87f695eb31fc38f8c7c95df0f9401b47238b5e11aa027c04f093d189e577855f0a22189c3914af391460eb2039c3c100e60bf2578cb6f03710fbe7018e1507dd2bb62d784f48fb30b9c01e87d88d2f1ecc34b4aeb9aae0a346aa4ae98032006c1fb4ae596ee0de2545ca8b0fdd187e4fb8f410c3d208e23d89888bb3208c50985d880fb00f4222807d168a2bd256dc7ff08512ae62e3859e93af2b2466d87e513ad28e65dc8b6e84930c7c2b0423384660922514c231157121d66a08a3915990d8643a8a29137e08f41b041b38c0a213c5b2405580aa06ca55cc30300020b5a55bc7b314b929de5b286b085830b0453b4ab39a9228d23d1c31904121e8a556ce4715392aa65be87f6954f16b45dd4a37946e0302126c24d0c692a963c18167127d2a862d68074953730bc1d74a9393120226222808914f92a464c68a3c9513150431f480b8fca07c226ece011015135626a84dd06a50fb67388e730a8610e421883ec94732d9451c49a596ca2ee23cac4350fdd09ae4d2826a849b1e54126447795921d1c23b480b8ece202a543c0a30781298601e864914c1274e23a8aac885316b4214496b92d6274a53ec5ad0841135e26b84df104d29e60008d6a94cb08c45424a4b9692228a51fc5bf0855118e2798462914b2b346a0852b11491c762d78a3e8e2b1c5428f871d0be928f61f38a9c9473352451ac52b156925d6566809b12e928b62e585c515b91e76049879c87f70fec5664a258852237c2118095088e208436b4a1592be1fba039c1ff00a601ca508c0010b0d1d2e700874a84db09b413a810083a311b40e84a0185e20cc438d497592ea26124f6c26318e1279e56685c71521042e01a810a93c7155c438490f944e243a111c0c90446020a4eecacd16662b024ebcac516c126de1448b1490172a74405899995e238524c5cac1013e318a4c4c0c705b904ee56482df02750eee3248c2f07761b724c0c3df0c1d25be42b83ac92b30f7c1d6488594a21582340c1ed0d0114b62f9846d0a591556450855513fd118e2318ae286f30de44428cf10c25252e5b48b7c904f209c5654943951e173c4df49378b8e173442b48f180720eba46acbb9156a1aa4441c52b108921c6565805b0616028a42ccb61109e19d242ac55f0aa2281a429c5fb16710a7614e8ac890972b3c2038ac28cf319e443848459a7e2d8241ccad514f6212a358cacd1a8214ac6a48b6e82db05b44428cf115890ece35883b286b3002c33c86b310e20d6214cc8a3053106a60d48aca84d325ac134430186760c02405ce3111a91fde71888f08d9338c436447c19c5e23c235ec8830d791d9e4418e1a8eab20e435e474b9072386a1b3cd6106cd1aa66b08b4a86730ce469b4679867234e2005c339001519de42c86768ceb216433c460590b234d21bcc3790ce90b961bc86a882db0b9433a416982d205b21c0c7a70c090afe1c082be82c725240b14741801a211239fc45110a507461b981d08e230e0458c46538ca62e2a369c73f0e2119b600f874080cb019456646338c662b3a303c607159d16d62da8c16847311d411c438d94fe2caa063c375018d05e60bc838c8c3711943a5440d8f821032308c01110a90ba622182e88c1b28644a08c4c873325ac1cc44bd843612f22a6cacf12a21532007c199001d084e68182131a090ece35983b286b32e0c1ac43b38fee0d6219dc2e50d510ca65668d410a561d520d5c1ab0676221c19c89430c2206ac19d88870672002c19483b315922b3c4a9892513fd0ca66958d370d661aec084832905ca31ac36983391a5634dc084860d176118465668d4112b214ac35d8d631a9a34dc69c8d2b06520b946358acf147a111430887b10f5e27fa308c26f1142256c18483c9066518361728c6b108218343dd87bd13fd13963d381770ece1cec20643b383560cec443833907660b9463588410f4e0b84594875715d201e21d9c329129634e435d861116ea34d20d5c33b110e0ce400589431ad6130c4a5861b12b2)) (q (ReplayFast.packedGroup 6 0xe24350474983e219d2387c9690de5033e0678c528d9f235455a86730c4a0a7a350cad703fe23f43198c6a865b1bd445e41ff9a562b5c3a4832c809f07fc185804e8d2f0f94568468d85fa14e426541618616058232fcacf15062be2307cd031a0a0a9c3f7820d099508264fb8ad90d9e23ec3748edf0dea3bd478682088b4f39941c842eb8b4e0baa302c93107230e4427ccad91e160eac36788fb0dd23b7c1c38ef509f1140e3848c26840f14e41f1820688c3211c4ab890e88b3030c24044498ed60de2044cf13075501ce0398acf0a2a0222148c291051d081e103850286ef15245e543339bf213741bb408980e6031c222808906120f241994089911e111456789ff060e1a84464851b1146024c43384450b5a0224634841f080610ec3d382fc88632b3c4628448868311cc1a0435f8b5a20b21a0c3510a99084610881ee867720fc4238ade832f065c322427b96c2285442c427199e20d02040c43104e101ce039830b01860204170843e81c312843074081833a06641af8acf0d1a2b3444f88a10c960204547869681030d7c567865f113e2284325889911461a340d0888f033222d40618081114601cc566889706be2b3c32f88b50bd617cc02d87911592030c3a38a1712ca281c3118855144e1b4422c84610c0622ac5e5811301ea1c02040c0e10102180a070cacd112e17ac2f78b350226038406d83af07be0f8c1e089371872056413d408186be2b3c30c8e5b07ce37e40d580731ad631ac3c88cdb02da0cec33c8b830eaa38340dc8ba30d9a3a1c76b86e9159a225c564890b0c620fa4040887519e22b12040ced71bf23a1c2f98f131c022d044cc87c313ee1bec34c833f0bfa0eac785808110461812380c3c1126e1762368c9391066273234bc3c901022672346cacf00e61e44564892512a627fa32fc0730616030c22b464b94be25dc533878a8c070c2c2c3898508a2301a22ccac90c0620ac22c86408c132a3c56146059dd62b622e1c9fd14f513f6265836e89cb0ebc45142718b5a1ffc21c800304e1132e216843315b9118632c8ac308a21b421d3ca17143615045da435f80e60c2c06187250806101443c82e1087d09c64fe883880fb3b5c265407380fa2b3c28a807d159e01cc08780010b0e11441e241b18b5a10aa039c073111e14fc57788a31302181417e407380fa01cc5678ac9103e016c44781b106260e9c22888ed013e02741af88a31142248413889ff046214c450680010b0e031c32581670226045408b870905320a1c13d85cd0b8e27f453d805907c6170a1d3cacf078a01f21bbcb41074d09c6450889f0d1a26b20d8cac900fa2b3c566892506ed056e72780eb81d63c04781850f0d6a1ba473286c513ee2b6437a80eb0d323c0c19f89db0bfa120c38040b18cbe13f40b3831103e9023e393815b05f901f6436807d08e611d43c9407d80fa067c2a888a30a6614b203ecacf00fa29fc04789510f66231c3b68977052a1a5c3118a4d018e1824450892b114609c405889510612256c0d88a0e81630f243c983510799023e03e8073111e11142d6889900b602c423683730a66260402d844514f6176c1e8808f0002206a058c0b100fa139456787b3118e1db44bb88130c46296452987570e1e210c20488a112b624ac35182bd082102c63b6897700022b34040830314de031c451870910ce176c2308511183e0bf40ac81ef015202c42564793818e0f2454946d1813e2a7a265c6d10fe20eac2fe84cb067d1dae42787c48e633b5c73286c513ee1dac56c8edf0dea23ec34c8e7306fe246c2fe83e9125d0fb62fe833e874f393c07542ef87da000c17742098d321e4a075c6b51cca1ba436287d48113111453e407d8b5a2b3c075888f088a01f44b384050806228c450889f018e219c42e83c90f4e0c244ff86a10e62146a03ec07301d6223c2228afb159a1db440f8acf14fa10a45508089012a0e9c03e85411146228444f8303018e21745538a0f058e27fc298873b08aa222c3208167161208240fa473186fa107c63487f881d716b422280eb011e043c20f806d00b61cc2075c88f088a03ac56680810e4a100c45184610e1221ac3d383c08e63000429244619146223c0398403159a0204222876d0b5a207c2ed85410f4e0f041d7886b11160f24398815102be21e423047a7801e26221d3c4450b5a0e9a075c073111e11143b685ad103e2b3c3d389250e4a101420188a3113a219c04a8989083e11d400783c105fa0ebc075803f0e650e9e461883900720f941d348c388ea1c24237891e913b200c4ff481b9036107a180c16d109e0c0240dc06d0a491f663e187d58dda27dc58747a392362a2a30fc6cd0f861ba430f479386fe0eac2fe476b9dae1b443f883ab0bfa0dfc265c4cb0ecb1bd437d84cd1dd51c0647d83ab1dbe1fc22fccedf0da10bbe7388e730f4a10e421882ee86db17e473e836c8de71c047844387870e1bca3a0c3871df51bee47a86f28da323d477d46c59cd63a0235ace690da11ace7348e808017002c35a46a780161aca34ccf410df519de7a086a68bfb3d042fe437d812a0df2313c9631595062e0c5862684d31ebc134426b8a6228020b5c9a704d505a60b58168882b01ac22084148c0b061c3ec445b8f462b2a18ac31508b517665328acc896f1f54565440d93c62b2a1ccc0c90e8108e61cc8676831f) (ReplayFast.packedGroup 6 0x3b5c7238415153a1fbc17e882d11aa18942af8b410bae15a42748e4f07de14842418e6513ee0fa427c412d8612051c4ff873104a1004e56585af159208944158013025a16342be8473083a2b3c3b680010f7e0c2c02d88c7026e0ab443c830704c61144080805f04a21e9a09bc8c70d8225dc3df8639108620ec3b68623111e000418582d705c60b644518136825b2b245658013159e1efc31c8843107608944bb85af1502231c4738267055a055c4518199033a231c360882b12ee1db4311888f000208942d7827308a2113c22683c9025a167a139c30b00b6223423883c107ba0f5c1ad855f15860a4c1f54267918e25dc47387bf0c72210c41d882b0eda188c4478001061608942d782d705c60b6446386c11056228c133857f083a04da133c8a3118e1b04000882b0616016c2cf8847111a20b42af84e307d6294441f4157829a18742564137826e11345ea8941088e2b7c18f8a02826f1db400088250616016c508888d105a157c2a4851107d60c7c42b812504f103ce49885a680272b3c5658a2111460c2c11289770b5e2a0402d88c711ca03cc2c6857d08e611d420e899b05a20b3c171832b10f20c1c4ff85550ea205440ab8451089a04dc4718bc50025055e02d810100be094c14b83dd07ae0d6c2af84a681e72b2c0798157033a06641e44157959603cc2bf841d08062884564888f1bf231541728d2b067231ac66d816d021235ac5c183b310563c4c18582251d0e16bc6998a811dd63b5c16782d313360b8c184800f184e051c59789ff095a059c5058a090a421a8c72380950cc6117c129828d0a72396c151848303d60fa45458156826f0b8c11280130116027c12984230c6e0a5c09b8bcb0a922782131c6b71255055e1a388d500ed03ce5658a211592223c415822512ee16bc02d859f01e60cac3118157044a16bc2cf89771442239446388a308a2113c226812c82af055c69f826704da0aa412b862102a20254401855482af336c62a8acb12ee03cc6788613159220ac19586231442239446388a307ce38341728d2b067231ac0b68d6b07661b1c0848b83111e37e40dc8ba31e263a1c2d78d331dd63b5c360815712761ff430c86e714ae29444ff8555129e10bc57f8adf02f2054430b881b0fb6235441784ad1c0617fc4288e510fee24c437e89f709f23c0c3b18c5d13b2000c479831a82af33c46958c6b19b605b46998d4907ce383462a82e5067235ac1d986c702122e0c565888f1bf206e45d1882b1e263a1c2d7805b1dd63b5c7238a9d00de098c565805b0b5e2b240378e0d18aa0b94695833918d6336c0b681091ad62e0c4478df903720f9c7238a9d118e1b046788613065608942cf83b30d8e2e8c4158f131d0e25dc6998eeb1dae157c0ab854903c621543c98d031432110c21e88f702fa1f6c46a883f0536253c4288e51000e17d41b6426387ae2fd41f287ef0d9e0a7c0e987db168239441b6412d92ee16bc373892b088e11f455084290bb61e4c43c812d13fa289c1a8800703e70af41e640f3959608942d7859f118e227c45088a306162a0402d82cf05a60b8c16c884703e6309c13a831505f209cc49b899b12c2098c1eb83510a9215a44f08a0b01f203cc21441f395962b24112830b05a60b6417182f7118e1b042d7859f12ee288447288a3111e37e46b5882b1d0e07cc5b88541107e1ff42aa8151071d07ce66d8c5519e2184c69f89771442239444f88a307ce38341728d2b067231ac0b683b30d8e04245c181b917463c4c5648d331596016c7758ed703e61ff430c83c514ae294419e894f085e2154311817d0fb623541eb861715fe380c2ff88511ca20f9437e87f712621d8c1c841f399e22b2c18583e700b6391c037882d1c1a31541728d2b067231ac66d816d02122e0c0dc8a9d0c2634fc1d986c717463c4c6998ac91dd62b2c76b855f02ae1524638852107d22a2c3a1817d11aa07ca423c451089e1134373892b088e10a40968a02907f150402d8ad500de0e9c53d812b13d20f0421e88f710672b742a487e8905b028c1e083d6905711b411648238a7e16bc375c6eb06d1207e5ce814f0b7e21fc53184a890372b146958c55114a0ffc3a28c7f18fa295c442436d98d634ac62a87db0d561b144fb8ad909f21a8472d836c8e8731ac6958c55159a34fc3ed86ab0d8a27dc56c84f90d4212bc72d829b06db1ad402e836d0e851a9e19c86a6816b025405a415b9dd63b5c548815a8fb731ac3ed47318d460df2104ce650e6224c41044813855a28ba3f8cf010a16122c05a45d3820e174c17e47ed9dd63b5c4cc86b50c3e1ba43984741926a1d023edc17d0fb5041e08d81068fb70f9c59c47cb8c4a07c400289dc8ec71c543b185e8804f2b542568541004d1cc67758e7112e618643e587308f670b8c42b47a782a21552120c8a313ca0ebc32482408f27015c45185da8f233b5c35a86950dd2124c37a8edf065a1fc477a89690fb639c473989731e0e246c1f4421d843e04a40a78933078208745b38b3e819f033c56447538b7e1d4a3b5c3e7174505f66958c550c262d840be436796de220c1b347578ad61ea23a1c6e906591d0678083e9091607fe1448bbe82fb1fb40be81fe834b100c20281a48d673b843a0424d8c6a09343a183428d43189457a854287df396c72387c30d6639c47398e65086a393c1f7838995ae))))) (q (q (q (ReplayFast.packedGroup 6 0x35ac5c18acb040e061c139888f159a350466d86a707063a1c10c8f130626016c7758ed701e60f5c5fa83e507c608f42b9801f029a15bc09481d3159e396c03b82ab062904de1b88136840f0a342288acf1146223c46382070a7e24ac223881e840f336c139828d111e396c567844f1d0e31541728d2b0672004c19486a71ad62e0c1c18acd04323c4c56583131a823bac76b82c30036007c0a682870ade074c03b8549040d0b0e1f38c5505ca34ac19c801306521a9c6b58b83070620a47068273051a223c6fc81b91746396c566852b1a8231ac66d816d1a66352455a8e0116822664567844d089e11447898acb1dd60b0c4478d6b18d6336c0b68d331a922ad45a08e871dae315400e8021000a1e940e987c313ee13e47328e51171e2b5c33a82a303e10b0e36c82759d0e0f9c1728d2b06720ca43538d6b17060e0c4148e0d1bf206e45d18acd0a5635046358cdb02da34cc6a48ab51c022d044cc8f131dd6391c7278e650d8a27dc15483e719b63c4c3128cf104e90aa62df82191dae1e9452084f905c60b6428542a399e2275a146c0131596016c151814f0a7e0b7c494828d11450a8e45180131596016c07983d715962b34189805b014608f2146cacd05be14fc0a782190b7e30ac56384a904862daa09bc13708dd08f62df8acd04320f04121836305c60b6449b40f398aa0b94695833900260ca43538d6b17060e0c5668d4119b609cc74382191e262b2c1898eeb1dae15742a4888f01e6006c00f814d050e15bc0e98acf1cb601da079c28d1c1a31541728d2b0672004c1948d6b17062b342958d4118d6336c0b68d331a922ad44c682731592157c4478df91c022d044cc8acb0d4e0e0c414876b1d0e3c4c1f3831300b63bac76b8acf1cb6186435a87c30dd227dc56c82a31596004c5678a7f1c1a31541728d2b06720ca46b58b83159a14ac6a08c6b02da34cc6a48ab5131a37e47008b4113321a9c1c188290ed609cc743821912ee3c4c189805b1dd60f7c07983db1ca20d6c5c789b5137e2b5c0b3823d0f9619d2151c7eb0cea2b5c5c78e511cca23ec27c832d1e023c0c4ec86ef19e20e6a03bc8291c1a14ac6958c6b02da34cc6a48ab5131a1dac6fc8e011682266410c8a2f05c601dc72386190f8627dc27c8e651ca22e3c56b86750b8e2c9a03bc5790b8e01dc25789e0851b35ac0098acd0a5635046958c6b19b605b46998d49156a09cc4478b411c8e393c7068c5505ca0ce41948b83131a37e4700899915961a9c1c188290ed63a1c78983e70626016c77580f30fd62b3c72d8cf104eb3b5c74382e51a560ce419486a71ad62e0c1c188291c1a2b342958d4118d605b46998d49156a26343b58df91c022d044cc86b50dd229fc7238e4f043225dc775861304f62b5c5c786ab0d8a27dc56c87910af21bd437187ef06b903ce76b801d0042074c72d87a501e509ce565819f1596154429983730a5904de4cd8b9a80272b2c0098137111e099c30885af0a7e11443738acf118e228c47b89d30e5e11f416e42678b5e053c00082df044a2a7c016825100be2cfa081c5e51092040a09bcacb00260b7c2b18013005a032459f4099828e0264256412d8abe20b2040c7e917ea18a2009cac91596004c2c2858b0b1217cc04082c90bde0acc5678977118e239c44785af02ae1efc412876d1032210c41d86230616016c451812d08a22f543738447057a10543c983cd07820ea2096c05b020222341e0827281032b3c0098acb061616bc2c2858b0b12016c4638081144204b409b82ab04ce04dc00982ab1596016c2c2858b0b120c2c4638081144204b4228810a84cf01ac2208524821716bc0ab888f1146231c1e0830b00b6098c47b8879075e0ed41a8810b05f904de565805b002616142c585890be625dc56485af0616231c0408a21025a0f9c7068c5505ca34ac19c8c6b19b605b46b583b30d8e04245c1888f1bf206e45d18e5b0e8a227c22684511d0e17ac2f78f1315023bac76b848105b2142c09b897312be21a411c8ab516821f043e189f709f239947278e4711c6282c301833d0aaa05444244137913e288445188c712ee16242c285af150204dc50588d113fe0cf42aa875102a212b44588abb1372157c5438bca826f0b642f585ef025f16bc49588f7018210a45018247025e12b2096c88f114611442d782af05860f140ab812d125610544cd84470cae0ed41e782fd00aa103a040c01315962b242d785850b1616242f9830b0bde25dc02d81370202223404082ab0656055c31183c104e50206565813700262b242c5848105ee0b64185805b0202027c2c3888d0be625dc3a2889f114228844518a81010224ec50586e714ae29444ff833d129e05e431185610cd20c6c321869104cd020646385ef0b1216142d7882d0abe02041ad83dd0782053405384ac84e7027c46389771502228c51088a1113e1d141eb83db0abe21541ad8a190c6e14d42b4894f128e0a4c5058adf000e0202133c7dd1095020654085350ad213a41be8081084504de2d78acb1592004c2c2858b0b1217cc1578157118e223c06580c905863a1c1858d6b1e26336c02d88a31442228444f812d05ba0d441da813714160cf42aa8b3102a2157c499882c826f315467886131cb60f9c70682e51a560ce4635816d07661b1c0848b831bf206e45d188c71a662a04565805b1dd6) (q (ReplayFast.packedGroup 6 0x391c1d68443153a1444285861f102227d2013cacb00b60c2c0be8001111a004c66d876d0b5e0894080809f142202cc013814d001e02d44be847304ea0f5c098800100ae0e5c0968c11055a017c0554131919a12a4156861c816b053411285af0f0e12b420c8270804f22d44c7876d104a223c04083c107ba0d6c2af82fd000a01dc49d82250b5e009c4be81370a22105c0f98959171a19241a282331881009e2d7838d095a2b8c0138ac302a215041198bf081672b2c00988a100b60c2c0be8001111a074c1f38e0d111e37e462a82e51a561a9c19c8c6b02da042435d86c71a661db441285af044a040472d82651e26027c5088e871dd63b5c7238517016625f423981f90632008c0a6827507ae0f4c1f0835506ae04cc14681b9153a187c31a871f0c8604c405a86de83f337e41f385af1dd638341e082fd040e0f5c1ee8005026e2a742af851106b6111c0dc8059075a07cc35887190e3e0d14546823305fd02ce5658225061616bc02d86650f0e1014201887905ae0b8c139814d001e07e453d84ad182215742a485110a1202cc3248531024a094c36f81af06f90aa63248c1082af05340ab861d095225f402b42a397720d9a146ca2b18b234ac635816d1a662dbc5598bb884eb05342ae85490a2212a4284861d05c60b6441a89e084e70f0417e807707ba12b457180d7028e091c20f83a1182109b61f38e0d1bf231541728d2b0d4e0ce4635816d02121aec363851703a6004c7758b83037208f454e8273040d09962f9882a82fb2b2c0be802d05be158c0648b3e82fb004c1128acb061616bc02d817d111a040c24280c90196051c15787090f0905f61f38e0d18aa0b9469583391ad631ac66d816d07661b1c0848b831a663a1c0098eeb1dae05f462d8625068e23544c6876b04ca0dcc7898e5b111e37e45a08e01133203ac7288b8f19e20ffa132c3e71c1a31541728d2b067235ac6358cdb02da0ecc3638109170605f462d8d330c4a0d1c46a898d0ed60f9456584fb111e3c4c7068d6b18aa0b94695833918d6336c0b68109170634cc1a388d5131a37e47008b4113323a1c0098eeb1dae396c0758e51171e33c41ff417d91460f9c7068c5505ca34ac19c8d6b18d6336c0b683b30d8e04245c1801302fa223c6fc81b9174617cc78981d31d0e3bac76b826504e62d0470089991cb6056c35a8e470dd218643ec426595960c2c02d801302fa09d4080809f07ce383462a82e51a560ce46b58c6b19b605b41d986c702122e0c4478df903722e8c2f98f130bde17ac0e98e870b5e3bac76b83c105fa1e9403b83d707ba00142a4835b1cb61b3437486ed0d320cfc2fe83ab1e162b644fb87c3153a1f047238b41116a078c6a08d3f151a14ac13682650a6a2ad445b8b27047109d611285af00b6032406582af0e12055c5738077013105f60e983e71c1a31541728d2b067235ac6358cdb02da0ecc363810917062b2c743801310563c4c72d888f047a09cc0be88a284e734ac0b68d3318aa316446a8cf10c2509c60598252847b37e4706898d0ed62d0470087ec843b0324281899a83c705b46998c551a922ad43548aeb0e9105f617e8acb00262b2472d882b1e260f9c7068c5505ca34ac19c8d6b18d6336c0b683b30d8e04245c18d3306163a1c02d8eeb15ce01dc5fa821d0132286c1678df910f2078c0dc8b9b1a0633c45d18acd1a7e184c0be820711aa21443e0421d878220ac112830b0b5e016c573807707ae157c04c8101059e068443c8a0700c627d204cc2250b5e0324065899b10f21c2404c8b2e840f3b5c0e987a50c3d07ce03b84a8826f2fd4288887e81e73b5c0e987a509f101de1e082fd01ba0f72009c07704e62b2c0098acd0b5e223c079853f05be0872079c977159a2b3c53f88c70b5e1b04447831300b62b24412876d0c46081c228844f089a228c5ea889b11ee18e452681f3026e007c079413787c62b3410c83c10486026c09b41f3959e25dc1d783b10c92150428880570bc22f2c513824f03e5081e56680010626016c5088101111a027c07988a30eda209456788c714fe25dc1eb83db0abe138c288835b137e09e431b85350e42253c15d87b4826f2f9c4f040f38b5e2b3410c83c10ade04a417182d9126d01de5658207030e09cc4478cdb1d0e31541728d2b0672004c19486a71ad62e0c1c18acd04323c4c1898d4100b63bac76b80f308a2113c5678e5b114629fc463823d0036007c0a682870ade01940e98077013e15241f18136847b3b5c74383e718aa0b94695833900260ca43538d6b17060e0c4148e0d1596081c0c38273111e37e40dc8ba3159a14ac6a08c6b19b605b46998d49156a38045a0899901e6396c35a86e9159e11342278f131dd608f430c87c313ee2b6413887c313ee336c0b68d331a922ad45a08ed718aa0074010800503a613e47328e51171e2b5c33a82a303e109c61388c5b0c4a0d1c4528b8f1ca2399447d832d19e20e6a138c18719b62b3410c8d6b062614ac6a08c6b1c1a34ac15489dd05fa39940ee895f1ca2340c138423d9c1a0b946958339065235ac5c18df903722b342958d4118d6336c0b68d331a922ad47008b4113320f9c353838310522e8c7438f131dd63b5c72382751c9e00740108e650f4a074c3024137979618da079cacb040e06640098acd00b604dc2df8c5505ca34ac19c80130652) (ReplayFast.packedGroup 6 0x33a004c013159604f40048ac90eda25dc5678a7f118e26a444d8639149a099441e8623057a146c37c413d959e231c53f813d111e2b2c4bb8ac9002614544d4844708fa05c456780131596145446389a9088e11f43608a7f027a09944bb8ac90b5e2d3c319874514420a4c0ab840318ca017a0b8c16d00b62b3c28a88c71352111c23e889f114608942d780c102e20894190833d0682017a0b8c1711542016c18182250b5e017c07d80fd08e601945da83c10cf505c60ea84a30fe60b8c16c8247033a11cc25587070a22211c49b83d682db100c0adc05f18c9055e3528461088e250444f80c1084e02541be891b067a27fc311817915be1a7c17f882f15c904f6566801315022b3c4638b4f1cb62b2c2308d3f07ce383462a82e51a560ce466d837902121a9c4478df90d761b1c6b58b8303722e8c1328f13044a25dc6998ac90b5e3bac76b8e870a2a26a436081371c8e1d144a08447080a100c54e829310f233c4217861311aa2d845a08e4f1cca1b144fb8ad90f222e3c56b8389143a355411f8c68826f2b3435288c7150225dc4d488a10d82227c5108745128203041be833d05e2188c2aa82150cc60fc415c833a82672ad4434813281673b5c35a86e91dd602ca099cd2b11aa2ad4098c22f151504b67008e1502b60f9c5be4125850a0bb2067ceeb1c1a3b5c51e80eb0c3e393c1f4886907ce252a059ce4f0411004e0098ace813300ec16f872880ef34ac635816d1a66352462a81e3156a1aa4002829f0c4a19d202fc0cb0439009e065819d059d004e112805f004e11441e285af024a0acc05a8013024a17ac02f82b31596009c22883c51c8e0f9c706888f1bf231541728d2b0d4e0ce4635809919b605b408486bb0d8e145c1328f13019e0c2c72d844d089e3a1c7758ed7016606e454e80eb1c9e04b45a08f010a0a074c28581eb053604741058239175a0c8c03b8674825b3b5c7438acb0026017c0138451078a391c1f38e0d111e37e462a82e51a561a9c19c8c6b0132336c0b681090d761b1c28b8e5b04ca033c09285eb016606e454e86b50dd23c4c2278eeb06661bb434c833f0bfa0eac7858ad913ee1f0c73886a10c1e33c438840b583da1052059cc5505ca34ac19c8c6b02da0424228844d089e02d449180b302e605c414d8b27025902ce6958c6b02da34cc55980b2816b34ac635816d1a663154172833902121ac43b688250e6e25ec3dd871b156602d46828a8b0efa06f2096c23916dd0496565801300be009c22880cf0eda04041718acb0026009c22883c51c8e0f9c706888f1bf231541728d2b0d4e0ce4635809919b605b408486bb0d8e145c1328f131cb611342278e871dd63b5c16c850b024a25cc4af88690c3e08e45784125804e113c22682d90a16017c565801308a20f1472383e71c1a223c6fc8c5505ca34ac353833918d6026466d816d02121aec36385171a6609947898e5b1d0e3bac76b812515960f1404c8cdb019e209400085af18aa33c430980b312ce19942398475025a34ac0cd808b1a7e108c6a4860f06cd04b66088649016a2a2c30781bd088e10a2092c1b9047a2a7430f8e710d42183c678852e82030894000830b078a0b5c0cc819d079221f45de88050336022c2238acd152e1d7439b40b59a560a8a059c6b11a5624ac36088f71142227c4a08a03056e0c7c2f68843085e28e202fc05f116a009c228898e81630b7c4004077850a34fa02fc05f111e17ac723809919b601da04cc5af0a7e00b4375407787ce383462a82e51a561a9c6b58df909861b1c28b8acb0026099478980271cb611342278e8718d63bac76b833902da04245c181b9153a1ad407586e91c9e2d0403b895f0d421894041c7c303a61f5203bcd2b02da34cc1a3823911aa2ad4153829a80bf009c228888f00be22d44c7405f9596004c013844d089e114402f8225061616bc1678a1d0192032c17182d910fa1c244b384030b3623dc04c812b1405017e7238acb00260c2c4e08cdb044a009c226844f0b5e06640ce83c9112a21f40648083011620140cd84431a7e1fc46958c6b02da34cc6a483e71c1a315417283391ad60ecc363810917062b2c00982651e26396c743826d0c4a19d4354823c80b311b40e8813d03461e12013c8a307ce3834565801302fa223c6fc8c5505ca34ac353833918d6099c66d816d02121aec3638ac9104a000402d830b0202027c1128a110b5e009c16382b30bd617bc450889f00b20f940908035023a047c02383d7075e15242238add0db6025412a8a71054a2b34546897f0161016602d830b0002223409682671592227c450876d104a336c1328f13111e37e40808225142216bc02f88b51276263c0ab894f1592016c1e0807715ce02042a480b312fa188c288885500b22864124812481672b2457184ad0a8205440a38c710c7e0c1c154405f83a61db404f85af1dae391c28b81571cb634ac635816d1a660f9c7438eeb1c1a0f043d283dd0d9a0d6c37486ed0d320cfc2fe83ab1e162b644fb87c3153a06e43588a8d12fe2b0c2b48ab31006077c54582a2804f2b2c009805b02fa22843b685af044a396c1328f13111e37e450883e71d0e31ac7068c5505ca34ac353833919b605b408486bb0d8e009c62d83e50c4a048401a811d023e0f5c1a382390aba0d9c0dc8ba300be1ea429885110759017e1d78eeb1dae))) (q (q (ReplayFast.packedGroup 6 0xcc03a807700921a0424740498ea62b24566804880ef01b403a8e5b10d225cc743800908ca31541728d2b06721d4c66d8379021234cc1f38e471c1a2b2c76b8d6b04ca0ecc5c18f130d8e145c36686e9111e37e40dc8a9d0f8627dc03e8edf11f639947278b41156a352401386811a7d01d601980090b7e119427a875315922b2c2ab84f300ee1c8c0d382fd0a82051c1a6836f00ea14dc5678435088e0e1456689a9094a2a3439f88c9136231c205ac49d05f901b60048acb0066033c5678091004216fc2438983087601b405a8acd04320c0c0b28ac0819f2b3c5658009006611a4243844700e902d64638a83169d01d62ab807508f611f45f740b381220a8421b80bc80ef14cc2314033959600240598033016a089402d8076816b1d4c56488250eda089423285bf09ea11ec14e8c0912ce101443c84690616000460880830c92114422688f7019d01de2df855708d20acc05a807588ca16fc27a872307820bf41a683d908de0e1423e4033816600cc789800908ca2b2c02d8c6b0b7e391c2ab8e0d1dae31541728d2b067235ac03a8e5b19b63a1c1bc810907662e0c414851707ce13d43d286cd0dd2223c6fc81b9153a1f0c4fb807d1dbe23ec7328e4f168201dc0178d3f12be173c0b284f309da0bf2059c03300122b2c059875315921db41858825159e11942df84f508f6155c23482250002020c4638451089e2f5422688a311ee11f443c8c110c92033c2bc858901822a841d38095078205745048a6b09be27b2067c2250ea6119400982d705b2280c3cc84f1155605445444075861601d2059c4650b7e155c2348225061611ec27a8acf133602cc2bc85890bd617bc0418451089a228c06788c708ca0b6409740cf89021054085815c816711a423d899b08ca16fc27a830b044a0a7400981d5059e0b640ce88790792022c11184230d1a1c8a041c05b182a22345ef4075844a16fc0a784b305be061c499808e80670994565402788d20c2c0138894805f34ac66d83791a662b2411c83470265004e17183248013002429f85af029e12a411282df104624cc30e837500660f0444783ac801300240098515159d002672d8acf005e391c0048c5505ca34ac19c8cdb06f204246998ac90b5e0f9c0098eeb1c1a2b2c76b86a704ca08942f585ef00020acc1638f13111e3a1c6fc86bb0d8e145c0248acd1a821ac4295866d025235240dc83c1153a1ad43748075159e0a543b6888f12a220942c4897714fe231c243862311ee226c45180c10c7229341d78095107a0af461786e50a3501d60968bad00ea020c2c184050806309c0598bd8810734ac5648acb0092350456680010b5e066c059808300961c22041ccdb18aa199c2e3805916c233c430940759cb63b5c3d2808280b3340c68282a70c1e08342f18428809310c423c88a0805f004c723800918aa0b94695833919b60de40848d33159216bc1f38eeb1c1a2b2c76b8d6b04ca08942f585ef07662e0c7898e870d8e145c5678e5b12a2223c6fc81b9153a01642958303005e03ac7278b41156a35246a08a8d00ea15dc2c1896703da10142018c2711ee181c5a780b310f20b7402f8c110bb60d6c16a8049072e14e41ee82d9089a03fc4fe8a71050607a423f40759596336c62a8d2b002635ac7758ac906f234cc0048e4704ca0f9c70682e506720ecc3638517159e396c0848b83111e37e40dc8a9d00b214ac76b8f131d0e00bc0758e4f16822ad402d8d491a822a3435286b50dd217bc2f582250b5e066c05980cf0cda01d404882d9087a108c21b843b10ae2b741bb8ac2819f336c62a8d2b06f234cc0048acb1cb63a1c1328f130bde17ac7758ed7019e34ac62a83791a66074c62d88d519e2184a067c6ed0d320cfc2fe83ab1e162b644fb87c31ce2183c46a8cf10c2502ce1ba850308dd00be5658eeb00262b246958c5519b60de469980091c8e35ac13283e71c1a0b9419c83b30d8e145c5678e5b02122e0c4478df903722a7402c83031dae3a1c35a86e912a23c4c2f785eb044a16bc2c285790b1225dc53f88c7090e22841318c270d8223dc451889f12822a8421383a70bb6183c29c8cf10c2623545a08e4f1cca1b144fb8ad9005e2b3c4638a7f12ee2d3c3198a211232055a017c56f114a0f040798b8f075e1a54017849305ba0cb41a889690a9a0f3419e8c6f0872188c513865080b33b5c74386b50dd2223c78985af1a7e352402c8589026d01660758e4f16822ad45758869145608bc24183e90fb100260098acf0a2a0f9c7238e0d1a56315466d83791a660b9419c810900262b245658009019e04f4358876d104a089c5668059111e37e40dc8a9d0d4e0e0c41485171e2635046a48acf12a2396c2d78eeb1dae3a1c0598a790606040417182d9055a056c4b3840511ee228c38b816d114615ec2e38937184e174450183af112a15042578649005e18fc30f815103fe074a0b6c59b06c615bc384804b040d056e16c805b060616bc76b859d0b32066c23a85c70b9a21f4237804b0e82187c25787a513c227f42a488cc827b210421882b71141033e0098acf0a2a0f9c7068c5505ca34ac19c8cdb06f235ac1d986c7159609947898109170600246998e470a2e02cc6a48d3f019e10140b640cf8b5e16740cd847302b502ce72d8acf1c1a3a1c4478df903722a740598b41156a2bac515822f0906) (ReplayFast.packedGroup 6 0x1ba472386ed0c3209520b1c23118ce11ec20281628567087450f84dd1ce239cc4b9879510e9070e0e18b9084af23ec0c6c257031908562fd88fb171e085473241b3971e08420c6ced70111056e5668acb031a056a0b2cd41159a3154124887502ca06ca155c90108a224aa152ca5f12ee2b3c3c587b70f7227fa151c9fd12dd0a7e3a38342853b24ec1fe87a8811317e43b2823301120cfa136ceeb04d902262fe82410112133477587e08537297c4bb85270f161edc4ff42938c920eb2146cacd04620c0c551428393ee042c56c87e11e0e09c213dc9e10cd909c637a808904e1091e5548b5704ce040412342759c8e2d5a111caa9042204044fb8ad90482088c73286e90dda08a41bf82391e0e04cc3f04273869a16420efca6903bd09c611c8229067d09b611f808904520dfc11c85671e0d09ae114823906fd099e72d82228177210405d42478dd227dc123426393ee042c12bcb950dea08cc19f85fd0ace090212ac7c3046627dc12a833e848f2b6437d824704820fb212acad9048217f2040c451129a0202126c44305ea13fa0b0cacb03320582124c2e508922b2a044cf0d0111091e785867684833c2c044423f9dc23bd211ece030ecd08e67898b5e84673c4c34c42299e26153a113cba30d69088e36486b4843b145c35a421997461b3210ac5531ca108465be8e50841f27cc120409981322b22105c97f04d505be1c08ace82d305bc0b4420994321b42103c015073107fe016853f13a60b72027c04f159507e662a869512d21a843d28c5b073507a64478a4a8287293c53a8a4c816b00b40a182dc80fb08a403e401d95960c2c2ab83c1003a1dbc3b488a303d1007645088a3142e2b2c2ab805b078202d40f4801d0a461cf40b3821083e72b2c20682ab10f2022c05541e9918e29ac3f4835b0cbe256a0f1cacb061611ec43c82cb02c2266a0b8c47b02e1077e4a08a130c7507462d6853f13a600b41e441bd85ba0df4381411d823a14ec56e41a7852e30b40a48256834710140cd407d933602c2015cacb0aae0f94029802b00fa21e2013cc5519b6184c6a08d2b004d067e723810a83072b243218c4882fb09345644163805a058a0b6cac9106205b20adc15b159505e631e878082e70c0456541719596061c0b0899b10e505b63b789d4808f011c002827a82cb31643f2861482bb2a944dd40f382b203ca0adc8790fa5033e06782f082af1a3c38c86da827b053c16f8670826f21d43f3413391f623ac085404f830e013a098c99b06161e22097c5a3157104b634486d682171aac6304101978e1b12079c149030503ae4348130819f12e424c8682811f34ac66d8d3f0cea2b34564887b07fd018e39e806281070bdc4128a1c8013002444c402795ae009c002804680db20bc32240638ed20fe2013cd2b159a3504295802680673154017895f1a56315466d83791a662b2446a803303022a2a023ccdb18aa275c3a440339a56315466d83791a662b24017880b11a9009e13d8ad6803f059c2534009804e002428a8ace8013009c0048acb159e24ec00f85af08ca13d41e3830b08d211942d78557182a0d3c4cd8a9f0b0e020c01a811f023a0f940368c1100c60d8433385eb1459007e5658009008e009c0a781870a7e0b7c494855700b60c2c567801f08d200ca00fc01f0046023a03bc01900361292023cacf004e24ec1e380091596011c60a84ce80930b643d940479596009c28a830b0012016c49d88bf0aae011c53c892b17aa161c451888d010216fc27a404780122b2c23480270a2a31ac49d8c5505ca34ac19c8cdb06f204242668e0d1dae2e0c0248625111e00bc6fc8e01131a2d044cc83c7008d01260048acb08d2009c01985bf09e9011e28a855700b60f9403e899b0036223c00c86191d0e315454f84a506e611bc1e58e5b0f8627dc312800307ce3834172833919b60de41d986c702122e0c6fc81b917463c4c185805b18d6155c60a8587153e2e6c1ad8047013e34fc425867515d62b5c5c78e511cca13e463981ee80671454185893b078e228c04186471335009e0138e87159600242ab803307ca01b4024846500a601f462a82e51a560ce43a98cdb06f204246998ae91c8e3834234819f033a21e472d8f13112a19fc23e85eb0bde0b1c2e7843d053635ac69f83b3170635243638ab50a2e119403b84cd1dae2fac25d833307462aaa03bc3d9070a12fc56a406d89de14e41074027959600240248465006611a401380010aae014c1f2807d061601b4006867f11460f6426c802a804f2b2c00480490aae00cc02983e500fa11a423283e50aae009c185899b0bd617bc21f806d05b2003423e867f087a1714516879913fa083a03ac46f17b101265658009006601242ab805307ca01f4234887900ee2b3c2ab805307ca01f403a407793362b3c44788c700ee018c54f852508a2228c01a88f7075d012656580090066014c3a98ac90092033c3308acd060612da067c00108d2155c02983e500fa007400c830b00da2b3c03b80630cd501260048acb0066012203ec34f06e20f6203bc8c70b7e098c45187e88093089423d846907ca155c185899b159e0b3c16a88c70b1217ac2f782d900da022c60e804880eb223c2438447114611f443b83ae80db11bc4ae4049844a16fc04589fb100a108c04f843d0f322aac4fe83850872194a019c06d0012)) (q (ReplayFast.packedGroup 6 0x11bc0ed40b79ad631541728cf1049219e45c18df90082259444c8e0d03722b3c30c83e706b21d5456585151cb6086463586931062077c50b80f91dd601847438d41159a02dc18181fb0782072a05bccdb0c2605943f38aa90f8627dc1bd818d11f639941088b3914da24ec3a3883118aa1e041e28c0f0c92253c2b588a312b226843f78863039901667238a9d038e07fc29f85390922128466d85970c26396c2e3822700b22c9c43a80b70fce31ac5ab81011cca27dc1bd818d11f639c425782ef13fa068c1428c2705b211bc12d8323012a106c3898a9a83ff2b2c5668303046200942f785eb0082016c4b281c703fe010450b8acb00b62b34181818703f60f044518ae105fa20c457b8959088e19240df812d0562103a0ffc8a3008220c41d683b10c92111c3fa812d0ed227fa0e3cacd0782071c0ac8937040a07d40f7855f1601076e2af8050839b1f1c2fd41cb91460fd209ecd6b18aa0b9467882490cf22e0c6fc804112ca226470681b906b21d5456780f91dd601842d68e8707ce2b341188acb060600844b9809b017a391c0cd8c0d153a2a3c14082e71cb6059c3e189c713ee1bbc1bd818d11f639945ab87e710ea184c09e8cda817b2b3404d80210032010441880250bd617bc1188acb06061a4c49d89ef03460a24048858117ce28fc4e780bd188a10f423781190daa24dc4fe8292838f2b341e08159052209fa0e2cacd046207fc2b1809d03962a1446941738b5a08c429f823514f6117c1e081c5038e20041d683711335003e201840510f2105c02d87810c92228c1d788ff0782003c1e4412f8f020aac15440619596010456785ad004a3a1c2f585ef07ce2b341188df9060635046b58c5505ca16242c28579113204bc7068c6b19e203e41248eeb0cf20d645c186c70372018452e87b70f7227fa030c0610af216142c485ad159a08c4181853f03f6117c15281c703360f04579406199b6184c0b98acf00c201020b9c19b1cb605cc0b287e682e7391c76b8e0d1bf231545548b5704ce040437489f715b239940e6853903b63c0478183e903a607ac4ed817b18b618d42fd88fb171e05ca0edc9f715b21bd462a828304822ce4114833f04723c1c3f088fb1ce21a8430785fa839b3b5c4fb8ad91c8e38342d68df918aa2b5453d81cd0006316c31285fb171e042c34a82830fc23c0c13889db18361bca0e6ce4718aa0bf40e985070a020a0c593805910a505ce3f086950e1e09c20b1cc5505ca05cc33c8b830e960d643aa8e471a822b343f38b5704ce056c12381010dd205ec4fb85e90112316c429810a82b7391c72d813b953a089c3748b57048e040473281cd07d104be28a8951106216b44bb8a7f118e16242bc812f0a4e228447b85410a7e227c4ff842918e20cf4533880708ba1cd43ff89af0b5101065668acb159209ac6b58c5505ca33741bc8679170637e45658ac90fc633c430988750e962b3418181fb159e056c0b18eeb00b60d643aa853f030e16b40128e870bd617bc1f38d411cb6226470687e71552089c09d8e470c3222d428a80410f8631ac2f88827081e27dc0b3820104060dec0c688fb1cca084459c85fb12be185459382fd1392171c21981db0ca904ee3f38b57020239944fb837b031a23ec09d87a484d7061c18184530c22017a111c19b0aea1eb20e6c9f712e6095a0adcac9004a16140ad87ac83372b3404d8c0d0ad9056e5678a5d0f6e1ee44ff412f8a2a254446385890b0a228447b88a3113e299c52e8bb481f311ec0ad4025959a2b2c07c8025094606640ce83c90cfa066a07ccacd1596009406480cb0cfa1c2461340b79bf2315467888991c1a1f9c5ab81011cca27dc1bd818d0586098a012cacf113e22845338a5d0c96228c5658acd004a128c0ce819907921c5c02d88c714fe02dc5678acb159a0094251819d03320f2411881d50b5a121c12580c0816f066c251819d03320f2411881d50b5a0c0c3f987090e0e0d440978105016e03ec2148bb501f227f207dc443087a23dc49b8832804b0b2444c8e0d1bf235ac62a82e5039a336c1bc8679170606e41f38acf00c2391c54e8acd0196032472d83590d8e087456583030462016c38b8709004a31ac46386c11d0e29fc4bb88311a82228444f8a6714ba293476b8a5914a61ba467881e30c263bac0b287e716ae040473289f715b21bd4111894f124210bc07d87150db61b7434786430a3d088e6fc82c9113238346b58acb159e073406580c919e22b34181823100b61c5c384802518d6336c62a861302ca1f9c0f18eeb1142227c5338a5d1dae228c0308e5b1d0e0b941bc8679170606e41f383590d8e16b44638a7f1a8223dc1118c271599088e4cd83c906a2195c1a58aa1176a04bc0dd87ef07d214e429e8b27057505e6181819902be01fc2c940fb98aa088c1208b8f04d617ec78386a11561018649d8179113e192a012c5ad1132231c4bb8acd12a2149c14d80fb01fa228447b895b11460c243b487b708aa00941e48a5d02ce157c5508bb5025e0a041eb853d051d00962d68c7100ae15c4030802507920e9a0e6c2c9159a08c45658303030e0ba416d8797039a072c11a802d16f60f24383846f126e0eb2164cacb159a2b2418189c0858723ec5c78e711ce625cc3d185fa857b0e9c550857d0bb20f0215dc5fb171e088a15cc4470e6d09565548227048e) (ReplayFast.packedGroup 6 0x11c460540b7816e2bda03dc97b05d216b4565853f08be2ed40a8843d088e193424381670b2e31b40aa81f480eb223c28a88a300f501860128acf00c2254c15a89fe80c3009441081df12ca2b3c55b8acd00c22b2423b816d0eda188c2588a170e8e0a7c00083050462291c565855f144e0d24451889f0c9205e442e89eb1032093c2d683c900ea2b2c0bc83c904620c144b5826902ce0ab416381ef064a240c38b8599187e12442e3896e80eb249c4ff86c1060e1a246058adf0e120d7c238831f18da0b1c2f5807480c3009403088171146009403080bd004a2b3c0308acb111e1dcc3b8853f124e208416286891816027c02c40bd8662227a05bcaa10781016602d80010f920ba4292845105720162030c02500c21ebc3d889fe80c3228c4b28025104220645678acd04622adc5658187031600b411a83c900b60c140fd82e90b5a0184000888f00f602dc4b5826902ce157c2a4855d03ee019c25881fd0c9e1c9c32484cb144902de0168acb046a0f2402d830503f60ba42d688a113fe249c183868918161c24439899d013e11c463683b50b8e147422682fd0232189a03dc53f10421a4c49d8c0f14c20f1c4ac85d280c32b340128305104220644b28acf0462223c13786f10a2a2b2c02d8235030e16b4030818b008201ec324896b04d2059c2af80670962228c327406780ce3034140407b92b6228202ccacd048a0ec408d81230e0100ee1f2803b1751002e6a08acd0a56002a012c89f159e00944a98059124a27fa03ac44d13450166567807500b200944a98ac90b5a14fc4e98acb0616157c1a48187081e074401687d1172e228c44788a113fe27cc3d581a908be11cc3848337133602142b181b70c9d01d644f8acf004a01d4564892512a627fa03acacf004a254c03a897b13fd01d602c8acf0a7e2b2c03d802512a600b40e88187151a228c44788a113fe01d457089ad0ea208ec06480850c9e2aec2408b3b038501ee567802512a6013c564892513fd0166567802512a60164564892513fd0166567802512a601645678025029e14fc56582250162032c064870918ee0c2c4b28a8d009e057403d835b00e1026e1bd818c80f714fc0a2818f18ee2e7a038c70908de01c203ac709114622844ff856906120d6c038c3c913bd016602c89fe809f2b2c02d802d030e0ba41858ad308f605840b8840d009e135c2d0849f0262266c1e4808505fa13140fe82010bde13f2023ccf118aa336c3098047159501864a8840512ce0f24447875a80b327cc3ac4041946e1b72012c88f159e2b2c5668d6b18aa0b946fc823107ce00942f785eb1d0e16b4020883100c233c407c82491dd619e41ac8b830eaa01642c1840512ce100c2bb88991cb638340dc807100ea3b5c0e88cdb0c2601ec02c8acf15962b3411880250b5a259c201857700e2010449d800e80f7391c09b82b3153a1ba40b9887502ca183c613805f18d6304438583ba80eb2b2c5678acd046200942d6805912ce100c2bb80711132383420288790b063154678824900b6010441885eb0bde37e41818d6b03fe14fc2508cdb0e5a184c1e4899b08de23fc21f864907421fd43b4807b00ea1f9c43a860f0496107a03acd6b18aa0b9467882490cf22e0c6fc8acf004a016444c8e0d03720f9c020883108062b2c202887900b62b3411885830b5a259c2bb807103fe1284396846f079223fc324853f0fea1da403d8e47153a396c1ac875519b6184c1598a170e8e19144cd807502da03e477580611d0e2d5c0808e6513ee256c1bd818d0d1223ec36f81ad0a8501ee49d812d13fd01c65668303013615b446b807b00e2266c4c189a912e901666788c55159600940208059016e02f466d86131dae35ac172824906b237e433c8b830eaa03e4775806110623a1c2f585ef07ce226470681b9027a391c09b817f03021a3c0b18c6b0efe177c2238c2f0852183c43a87e7048e074c1f284e482c735ac5658df907ce0094743804100c23154678824901f23bac17283590cf22e0c3aa80591dae02dc05e8cdb0c2638340dc813d026e05fc0c081f11c8e2a740b2816282e7391c3f3813716ae05fc0bd81011cca18d44fb8256826f2a2c09b815a827b35ac62a82e519e2092433c8b831bf238340dc8acb159e00940208059016e02f466d86131dae0d643aa80f91dd6018474385eb0bde0f9c6a08acd0c32145463581651cb61f9c10c8aa904aa1ba43e18f010a0a074c4fb81eb18b608540c640bd8b5a2b3429f823502e611cc2ba899b038a228a05bc05918aa33c412485ad004a17ac2f78acd04622b2c6b588991c1a02f405b819b1542088c2e3843d19b6184c1098874816f35ac62a82e519e2092433c8b831bf21d2c18680591dae0d643aa80f91dd6018474383e7017a1f9c0ad40599ad631541728cf104920d646fc867917061d5456780f91dd60184565805b008220c42d680251d0e17ac2f783e7159a08c41818d4112ca226470681b9027a016409e8d6b18aa0b9467882490cf22e0c6fc80250082259444c8e0d03720d643aa8acf01f23bac03085ad1d0e17ac2f783e7159a08c45658d410c3222d428a8c6b1cb6086405b853f0a72124424d8cdb0b2e184c2e38165164e1f9c55487c313ee0dec0c688fb1cca084459c85fb1a06341462c86310fde183c10683c10baa0dbc4fe899506b6068c613844d1286)))) (q (q (ReplayFast.packedGroup 6 0x9845658ac91132016c5668acf118e087c53f831312ca16c444786c1000e2b34564804d15960dd41b8801e800f01642e385cd0af209340038159029224fc0928034800f002c566821f0b6226dc1e08af7159a17342e385cf159e2b2c005800912ca23dc07d894f0fd230a4003855f09ed0166564800f009900d601a893706b62f2c1ed85490a51015e02d803b023e0474570401f830e0b7c51481a30b0a12f416e400f80162b3456788c7043e16c44db8acb062615bc1e0888f00b6061c16f802d1452003c0d185890b0a12f416e83b506a22bdc17e844700762f5403480d1003d01365658ac900162b3410f80b108ce0b7c447885b019200b416f805b159a0c4c2d885890af20ba42c285ef048612f416e846f076a2c8457b85dd0a7610f401d8a7101de09f2022c7c30202186413a40298b8e1734522821f0a7e053c246812515ba24dc0144035959a087c01a404193ee026a01ac56f01e6272c4a140298a920c72012c567070e1acc30d826c801f068c016847b0e5602d2005c025159e01840058acb12a62a3445188a1113e27fc4d6853102de082c000875115920c440a8853f030e1c14016805b0b5a2abc22f81d1172211cc38480a7066e02141e08c4707722aea005c02500161ebc3d889fe80172b3c012802915921db444780610002003c0208035061225ec35c8a0d11322b2c02288c7009a2b3c0128821159a00a4564876d04622064188803512f628340b380610b5a003c022896700ce231c0208e5b07ce31541728cdb06f219e4005888f1bf21aec44c8e0d0d8e03e47758cf10c262b2c35c8c6b1c8e3a1c6a08ed7012a1a3c2118a8b14ee06e409d87e7057e2bd430a81f10ade1ffc032886f151e2fca026c9671246228c4108acd0462206418881670b5a019c36b86db032a192402b88a300b60c44566809f08e2100402c8525089e11342e384430099015e02b89eb00b6059c5668443087a01d4227807b013a0fec29285c7009901ee038867d079e0b1c5e8407593d6016c2d6890114223044384899d024604845738c6d0b8e170a02bcc190852015c3ff89af13562b0a026c1230545011656780250d822b340208029159200d44bd8acb00b628340b3876d0c461cec35c8309001e16b4410881906220004118888f114601142238075012a1b2c0608983042e180420284030a8221e41d88bd103ea0f0c357804c80eb24844a0844711462b2402c841100ea1b0c12e86010582097c0f08a4880eb30bc36f89eb0c860f2456d404591462b3c01286c1159a01040148ac9006a25ec565805b0eda208450686230e761ae40bb80610b5a2064000892b055611444a78a1108e2055c03a8095008a1afc12e871f042e0bfc50c87b510de0b044898534808b00940148ac90eda00d444c8e0d111e37e462a82e519b60de433c8cf10c262b3c4108001008220641888acd1596016c4958451111a28440ab8a8b14ee06e423882ab07ce002c35d86c701f23bac35c830902ee31ac00780610b5a3a1c6a08ed718fe1b7415f86490c861f9c4f58c1102b60114384835114fe22b4211407586222b2c02d888d11461b5c36d81950c92097409089eb0cde0a64384884d14f60ef42a0845b0c81016602d816706222b3404f847108021494140844f089a171c05c8a030bd6004a01acacf006a23244ff4035804a2b3c0148ac90eda2084000881900822b34565805b00b225042238e5b07ce31541728cdb06f219e4005888f1bf21aec44c8e0d0d8e003c72380610b5a0c4474382311dae228c4ff83070d12302c341809f08e21494146844f089a3bac678861300ea192401a8c2f04ba048c38f854300f617a408d8a1f15161ba453b86ed03722a743e189f715b20904114833f0bfa15fc2c6827d0bb61ccc09a89fc80f70f9c62a82e50052336c1bc867900160094564888f1bf21aec56788991c1a1b1c360800f1c8e01842d6876d1d0e3b5c55083e9151629dc0dc8a9d044e1ba437687c313ee2b641208229067e17f44bb862309d6289c02b8a07057a0ec203ac9eb075e0efc1db817900e1016639b89ff08a202f2020c00f159e16b4012802915921db4410881900022b34137883d15962284162853106121ae431186f10df2016446389670082190c49180410c921dfc36d88a305fe02544f5886f040e108c4ce854b0c1101664a882950b5a20841f988f70a362504451891108520eec4f583c8801f2b3c012802915921db4410881906220004566888f119e24ec45a8c0f078a145410486430c7a227c360825d08a2228c0838059061225ec35c8623080e2b2c160812f153e003c239835111d1016645a8a43013e2a7c5654029959e0094014881711462b2c3b98771058a208444789270a7e22443448c0b013e0162014c02500521ebc3d889fe80532b344498eeb00c2009456788210002206418881fb00ea074401685ad1c8e223c6fc8c5505ca002c67882490cf21aec56587e307ce3a1c118853f1a823b5c451889915c202dc70687a5088e1b1c01488a1114607440168acb030e0c4444782310a7e1bc4162824500f602541038708805331ac72d8a1f0dd204640bb897b0d7218543398a7703722a743e189f715b21d94014805b118e2f54155806f053100a6044823311f60cfc73285fd16ae09043f381d3057e019c0148cdc82332284565805b13fe249c5ea80bd8d12) (q (ReplayFast.packedGroup 6 0x41858587111a020411b4019800e002c0048a81117e296c4048a20802728d442286a8801f08945394007801600240038acd142e2b2c1898965043e016c009876d189e003c0ac8287014607bc05482ad145d003e00c800b1596001c00480131132285c45189650eda313c72d8acd0a5631541728d2b06720ca46a08cf104921e3c5b7888f1bf238340dc86a7070620a402d83e70b62087c0078cdb0c262b3c07c8e871dd6007c54785c70b9a015c1eb8bcb0fd211341e28e47153a08740128acb159e001c0058009142e228c4b2876d189e1fa42588825111e003c10785c90e9a0ae2012c4830f8627dc1ce818d11f639945ab87e7175a2d846818d05054e08344fe8add08860ec200fc00b0012001c07c8eeb1d0e2b340d180191596004c44c8a17114625943b68c4f1cb614ac62a82e51a560ce41948d4119e209243c78b6f111e37e470681b90d4e0e0c41484b1104a016c1f3821f001e336c3098acf0dc60f041eb8a6b0fd2113c22683c51c8e2a7410e801f0002228c738848309ce083c324840b13d6267200fc7c313ee0e740c688fb1cca2d5c3f38bad16c2011c6818d050fde2a2c635820d01ae1c2c2da89fd04f100660058009000e004c4b284b1144e1db4311889f1142003c56788c704c2130440a863902861b0456f824f133e0d0a009c01f002635ac07c8eeb07ce002c566852b18aa0b9469583390652350467882490f1e2dbc55a800f19b6184c62c88a5047a2b2c72d86a707061af47438acf113238345ad8aa904ce01144fb839d031a223c566852b1a56350462a82490f1e2ad47068b5b1d0e2e3c00c8211033d007e00980f91dd635ac1f38e5b111e002c566852b1a56350462a8cf104921e3c55a82e506720ca45b788991c1a263435383830d7a3a1c0078cdb0c262b3c5658df90fce2aa4133804513ee0e740c680191c8e2d5c0858e65003d00667068acd0a5634ac6a08c5504921e3c55a8df90fce3a1c30c851511f631ac73280270365004e451800b159a14ac6958d4118aa002467882490f1e35ac55a82e506720ca45b788991c1a263435383830d7a03e47438acb00b60f9c2d8821f001e336c3098acf0626006462c81590ade229472d85c70b9a15fc2bc8b5b111e2aa41338045171e27dc108839d1cca04cc0948013004a0b6402480350abe18bc29483d6806b3a1c565805b001600240038acf159a0c4c4b28b01006a0d4c0fa8e470a921a5417789688033002c566852b1a56350462a8009000e33c4124878f1ad62ad4172833906522dbc44c8e0d131a2b3c53f88c70d4e0e0c35e8e8701f22b2c02d83e70b62087c0078cdb0c26285c18980550b8e17342bf85791cb6223c6fc87e71552099c02289f7073a01342af8a23144e015c5e587e9079a06ec4f98059037616c4566821f0032008404882890cda10ec4c5825305ee108c0b38151120e25e43c14059951622945c782111cca04cc0128059000e22647068e87001e336c005800919e22b3c62a861906ca1454484896918d62bfc37f40599c8e1a540fc896918d61e942438003128205f2026cacb001600240038acf159a087c02a8579111e396c2bf85cd0b8e231c07c8d6b06262594580804d05a60bec048804901f600d42a340578092090a02ac0f91ad62b3410f8acb0dc6396c02a888f00990156005800915962b3c566821f14fe001c44c86e30782231c07c81a300b6003c50b83130abe2f2c53587e90c6e27cc04f840111ae1e0c2e4816b00060bf41a5899b10f2125c0c1840e809b3bac00580090ace3a1c566852b18aa0b946958339065235040038cf104921e3c5b786a707062ad435e88991c1a26341f38df90fce2aa41338acf008a27dc1ce86ed078229fc463800f19b6184c50b8acb062625945808c71140e00d47238b571cca01340018c5b0c4a22945c7869502662e541208229067e08e4783823f12d201747388e7318d6246c4a8891511ee059c02a81f4809b002c566852b1a56350462a8009000e33c4124878f156a1f9c5ab8e650ace0b9419c832916de1a9c1c186bd131a2aa41338acf008a27dc1ce86ed001e336c3098acb0f4a0bf447d8005172a0904114833f04723c1c11f89690d2a2ce401388a518d634143f28a8b0bbe1dd43bb8544806b002c0048007142e31c444c8acf14fe2b2c4b283650db21ea44a78c290ad62d8a00fc8fb16721e9462d88a4801f002c5668009000e285c565831312ca087c2d889b71132007c447876d0962228c627893f02be05641e08a6b006a2b2c5668313003e001c005800912ca12c449f81591146223c10f85b1136e01340074035809a00040d1802d10e6033433f402987ce2a7410e804516ae27dc732839d031a14fc47d8b490f49007e0058acd15960c4c10f80b113820b7c06580c9003e08d40a7853f00be1c240f4846f076a2b1a003cacf159a2b2c189800b00122594564821f0b62226402d88a3000e056407981490b1e15bc49f812b024a0bd42e68034800f002c5648acd043e16c44db83c1111e2b2c00480070b8e17340a7853f15ee04945a48443087a0bf40148add0a022dfa003c00b159a2b2c5648007111e087c2d889b70782015c0d1802d003e267202bc4e1080a08d429f8b670cf901362e685c7030e0b7c0008a2903460ba42ba857700ae12f417e83b510e5007e2c184bd0791001e0058009009a) (ReplayFast.packedGroup 6 0x4c56788991c1a26340038a8d07661af41f280031d0e2b2c02d83e7003200a4228888f1cb637e43f38aa904ce01144fb837b001a3bac0c6801d090623ec732802716ad00a600c8c5505ca002c69583390012007c6788249021235ac5c1800f19b6184c0028c5b00262b3c44c8e0d131a001c54683b30d7a0f940018e871596016c1f3830b142e259403b83db07ae3bac1ad855f111e26ec37089b5160231c46fc822f02ce232434187e703ea1f5c5548267008634fc5b08ad7171e084408089f706f6098c4c98995075e391c22388ee804f391c45a8a30803b2a344b2874f139217dc1d489bc801b0f94565830b0aae058453584cf09be136c015800d0cfd006600f800b001200145678899000e2a341f280031596016c46380630032009c22888a1113e27fc51080cf060e1a8c32f848906fa0ae42088bcb09a600742af874f1239009e003800b0012007c03183e500062b2c02d8a1712ca01dc1ed83d706b6157c62786e1113e1dbc0674025927622d44954005803e002c0048cf118aa003c66d8613159e22646b58027000a009472387a505ca34ac19c824902122e0c1d988291cb6287c226844f08a238340038a8d1d0e2b2c02d83e7142e223c6fc81b9153a1f0c4fb837b00523bac0c688fb1cca2d5c3f38033002631ac6818d050f360a9c54a86a508c203fc07b87a116a22ad43c78d3f005a08942d880b304f500b61e08a8b005a05dc46487370d822d3c4a089170ab100b663889ff0abe1d445e587830cb6264c30684c880530894565855702c211ec611899b00521014042402988f62b2c02d82250b620c2c0f1887903da134426a8596804b002c0048451000e16c44638063144227fc40186a311ee24ac04a841118d21fe44c1401d801608942d88007001200740f1843b0b121092002c0271c8e3154172800b1a560ce4004801f19e209240848b83076620a470687a5000e2a340078cdb0c263a1c565805b07ce285c72d8a1f111e00b4463800b0012007c565800f00b6001c5468a1712ca1b040128021000a0f7c5fa84a507b6157c1ad8c710bee26fc3a285210cbe0bfc4e189c5132229544a784090c86156c03640258016007c565800f00b6009c00388c70d8208942d8830b05fa00a4017855f02820d6c3038025020601fc1e4806e805f0c340058009000e0894565830b142e25945808c710e8a00bc4378993133e2aec0b3874f03ea0bfc3cf86430c8a0bdc0418589082900be0058009149e29544b28b01061a231c0038a8d1596285c30389b5137e1b8432f848502ce2644321894f05ee065a016cdf903722a743e189f706f600b472d801f001600246788c55001e336c30983e705ca34ac19c824902122e0c7068007111e37e40dc8a9d0f860ecc4148a1f1d0e27dc1bd8a8d0b622594186895f005e2b2c02d8c15098e00a426d89670ccd00be775818d11f639945ab87e7005e004c6358be510de271c2a6875113fd00b61e084a507b60f5c775835b0abe063463888fb0a9a39946358b5700661f9a014cacb00b60c2c0b08c150c8e266c1ad86071119009e49d83c70016002400f800719e231540078cdb0c2614540138eeb00320b946958339049204245c183b310521e941f38e0d18d600cc4c68e5b04320d945468e871596016c11285b1142e25941e2888f129e37e43f38aa90f8627dc1bd818d11f639941088b3900520f7c5fa83db0abe0d6c6388757137d00a6635805b06160bf4012895f02061214446808f028e12541578902801f002c00f82250b620024565830b142e259416f818705d2016c007876d111e000462782d7081e17bc0e081bf034e0eb2007c00b0012007c565830b00b60b7c0c382250b62285c4b2800f007617c4090888f189e2b843bc877b03922afc36f400f801616c411282e915960c2c44c82df138217bc0d383e71c1a3154678824905ca34ac19c8d6b07661b1c0278eeb02122e0c0c3843f1d0e1f8c5678e5b111e37e40dc80351c8e2bdc007845101e203f447b8c7d18d6231c33980490051003e0058007003e0024565818705be2b3c44785b1044a0ba41858899138217bc0d3802d006a003c57b84471142227c546843f0192016c50b896507ae0a640238c4f035e1de43bd86d68093004c3f34035800e2b3c546800b0b62007c11282e900122b2c185889905be27042f781a7030e10fc064804f005a016c50b896512760f1c28a889f07b60f5c24288a106b6313c17e8299008e17dc3bc80050d160a740da401f959602645678035111e226400f8acb00b6001c546800b0b622b24004896505be0c2c0c3822505d200040168881001e17bc1e082fd15ee10f444f88a112fe011c22882b906121d4455e81510da61ce40ec808b148a0b741a58590808f129457383db07ae0d6c2af8569060e232435181bc803f2b3c565803512760f1c28a83c5003d00d60058ac91596061c18587e3159e226462a82e51a560ce466e8379021235ac5c183b31052383417489c11d0e223c2f78e5b1bf206e401a8eeb19e2184c00987e7008e2b3c0058acb15920b7c2d8822505d20c2c4e085ef034e22d41e287e9046d011e72380290b121614596853f016e2c945b68135087a291201ac22508f601f2007c2250b6230844cb800e804f2b2c02d830b094a191c0b0899b1119009618580cb033a012c59b4013934a004a00fc8b500b6))) (q (q (ReplayFast.packedGroup 6 0x222c05f82dd00ae2032035c5b10126223c222839f083e226406b84331146008e22283df012621fc53581270aba14f40a940218b5e0084011845118522b9c06e80d7095a051c05f85191112171c0b440699592015410f8c0280cf0154170821f0e3901060058bc8802f186456740118022005c020406585c2002c04b4005800a0952015c02b001d00be005802e800700140014063800a2252030c0050cfd00a6005802880bf002c4d9405d844a00144fc405980161ab2028c00b1465009e6958026809f1bb4027824100a20cfa005c00b001d014600285fc809f0014119404d800a166a022c0050b29010e0028596807f02ac5d24035812616c41708bc9018616ea016c0bf12a9001602a80590002001404985af1146223c3928445044a100c202886505c2025c2dc803b005d00ae087811108d5001602c800100aa2b3c01a802d000a286c2a0805d01860b8411285af1146260456580c700b600641e8852500d60bf41e08039088a0eba00cc2e1044a16bc026400580b2015402e82250002030c17085af000a1104035898506162b2a002c02b00b2015402e8225008a25dc4518c4f0bce00045678035111e030c17088b90b5e001401580590002015402e8225008a2b3c01a89770bce228c62780c305c222e42d78393009e010c2d78059000200642c2803e8087016400080c3069229fc56583d7018e0c2c0ea8043020a16242c2819901aa0f4407a83b513f60b72002c34914fe2b2c18581d5008616242c2819900320f04002804f075e041406983d101ea0ed44fd8988807f217c565402b80b201542d788b9044a01740228acf000200d40168977189e228c44f88a1098200ac49e82e1018600fc1c9892b0fd22b2a01fc44100d6261418886388057016402a8225113e2b3c00080c305c216bc02888bb011a1104499802b159a229c2e08151007e282c3af405180b2015402e8225008a25dc44f88a10982313c2f38001159e00d406182e1117216bc3c5834914fe2b2c063830b009a228c56783c1000a013c3f483c711b21962026c019176602aa025c5af08ca13d41e088f1184500d652d804b08ea00d45668c271595012e02c896d00aa0894022800100120b842d788a30096150429c85110942179c356862b1266013456688af050a0a2c1e08051089e113447c8a0280970164447800111460134566804a808b0004565804510d9017628a8ace805b00b45644059959617cc236822c80af003c06c80d3022a29c431040558016003a027c8a306b622a4535404d94422d32025c5af001622ec4578b16809311141b9846d0a662b5434b8193083d011e10d8bfc803f285c00f40418792203a019c033159500b600e8ac90c2200b2019c0470066010400082e1012600a42df8001088a00040498421018e0f22023c04900820004061804b008e00843f18ac9152a2b3c6828d03096a101c45a82a7041a2a2c026841108a2161c08b8115128e253c02d822506161e6c62c83c10012013c2ae85ef07aa0c541ad88611599013e56e831f0f6a228c1ee87e906b6157c0f3886118e2279c343865c809b0004061830b013e1a745f38985153e0454227800915b9012e1128acf116a1f8c5648a951a0a340c25a84070082000402480c30616011c0108a8b05c20a9c4a680090822027c3c685b717ce09dc56681e503ba14743b085ef111101263f18ac9008e008454580410002340c6828a95096a2b3c34d8049159e1a6c20388b50a35012602489670e4901262df8093088a31a428d4047808200046828d03041a0a9c3f780330b5e02344d982a105c20894220806b01860c2c02d810d089a113c0048adc808b1db4195804385c21162020c987001d00ee1e0886a804f2694013401980320534256403592da1d12019c00b001d00be3e688b305b900b61708ac9129201e2015c0c30ff500a61108b02804f34ac5b780eb06cd007e56482f30a8230cc0e7401d8b5e232a00cc0ad0ac9003e00082651595003629c8be8801701cc5654009889614f42f582ea800717cc1708945044a000a003ca051589000e0d282cc8003228c0008007001600244b2822515960c2c2338a170eda313c1a4887100060034409400780022b2c5678d6b18aa0b940058d2b067200242338cf1049204245c183b3142e0c2c11285b11456316400d89651132383441483e700b6223c7438df90372000c0068a2f04a60bdc16f80950116336c00382250b6211ec0f981e2800f184c77580130fce2aa4133800f0032002c2d88225001225941858467142e226402d8003001a094c04a800f18aa0b94695833919e209240848b83076620a4706888f1bf2316451782df19b6184c00987e703720f9c55482671dd63a1c0038a8d0632145430c8c6b1cb61f0c02088fb1cca08445c787db07fe34fc57a81f110de271c3ef884a8033391c5ab81010082042c5c78ad71cb6399447d86a10a86175c3218c6b0e1a1b7a007c00b08ce00240038063141227fa006c1d7015202840d08c4f03dd000e05780a503de07d40d08c4e8003002c004801f1596001c1858a1712ca16c402d80030eda1bdc05d88990002188c4508a07189e27fc44f82b71076001422880070f7a289c56785bd124e1a8c1be8737057210444a08911083d00165a183d680073154172800b1a560ce40048cf1049204246b58b83001e336c309800518b6) (ReplayFast.packedGroup 5 0x25940108623096223043de8a2700b62b3c54686a31006009446d89051212238440e863b17c22062012c411106e2b0a00dc00115920bcc00f80230022006c18481850086223c1e088a111460c9c012802b15ed006e564801f0036008c008846f08ce0f04012888f15ee00ac45a8ace8057004449e892a804b0f043f48ace803f2b2c2af8965096200040068011003e00443b885bd159d007e42a889f1142007c4bf81510e361f3a00dc307001a006c56480218dee27fa00dc00100aa0bcc043822b060e22640068023002224ec56785bd004a227c1e381750ee225c4451820b1596054439c805b003e09642d58c4f0fd22fd41e082970e4e029418b8afc801b2b2c00d8acd001a014c000896500460f04008803715921db450b860b189e228c1eb8451004a2b3a00dc01b159a0084000400d8046000400682fc80472b3c00880010a2a0094228810f14222b2a002c98d0009005e00883f7002e08645548022801737e400080c300123bac0088acf0c32396c743800b044a0b840dc803b0dd21f9c55487c313ee2b640278f011e06143c28683d1012601442228b03006a011424581b1006201842bb80628013089402a8001018611942d7804d00b2017c00482e115da024c222847b005227440158045007200c41e4805718260e941c588990096155c565402b8056044c08a83d10a7209cc56e404d844a17bc2e5804c80bf089400082e1111e228c02a85af00ce0164070825101ce03941d74059801216bc14b805916f2017a033c30f0bde172c1b54057888a024c2d8868507922fdc41c81b0808f228c44783e5007211141d74045812611140764043959205245c440058fce001201dc219044e1864556402f959a35040198b610a562eb2008c00100aa024c2df888f088a2194008847d0086089417080290b7200bc237803a808701940004027804e06e2011c6e9004500a61708028804728ec027402180ce003644c84450042008c44783df11460e5401885a5088a16c40498acf116a0f7c06b842b07920c244ff8acb001a1fa41f988dd13e1008e010844500aa024c2d888a3111e0e5443f8031007a049c564876d0a2225f4011842b0792024c10f80e918f5008e04985b1043e10b42198413008a010c09f813902a500862228055012616c410f879d12ce107c21680d70866008422888a30c5a008c5654021888a024c2d8841f01ae037c45183dd159500360338055043e01ac451806700aa01a456788b5111e22641ef85af0eda016c10f8981001a150429e80470aba21544be89650042263a023c9810a7a00341ef805b14d61fa41eb834b1256113c226844714e20cd41d7886b008e)) (q (ReplayFast.packedGroup 4 0x11140498029002e16bc20181b1002a006200dc00f00aa024c0148225002e16bc2d980c508e6100c44784450362006623783b510ce00fa001c00f012600a42d7846d00ba000c20185b28023089400780550126005c31080110b5e012200bc2e1001d003600b800d0046000402a801d05e6053c2d7888f159600f4308853f0312052c49682fd06d212a40718b66802f226402a85af19e22b2c01180190002223c6fc8d2b19b6221c0088e0d003629e401982e1044a031c3e280170fce007c17e8acf000e26940178a8d01262c0c1e4802100020b8402a822501262c0c6958011159e001c44380330f8a269401788b5018e035c4868071169e0054197809f00b6009420880db08a2144a012c44501260104016839511450086222842a803f000402340178002011c56480551a56336c443833919e200cc3e281091d0e008c000888f1bf206ac00c81911c1a00340048eeb1dae00440e98acf1cb6001c01380168037008c000888f1bf206ac00c81911c1a00340048eeb00aa33c46958cdb110e0ce476b80330f8a3a1c0848b830372006c0e9801f19b6221c67880330f8a015469580110026001c567401f8fce396c00b401b911e000401c802300320f044518445075d00660008055001a2b2c0638018801b2b2c00f800d0022006c3b68a171146) (ReplayFast.packedGroup 3 0x565800304ca0002001cacb0006261c061830b001a115c2f7888f1146016407080508007000c0068bfb1595000e008800f00aa005c2d78ed71a563a1c6b58033044a01440328c0319b6221c19c800300123bac5658cf10f8a04241d98b830036217c4478df9088a1d54005848b0b0622647808c131c1a0fdc5678e5b000e0012005cacb001e024c0148015001610144c4400b80aa34ac00782251806336c44383391ad600cc0018cf10f8a0ecc0848b830022223c6fc8755088a01942d780171dae304c1fb88991c1a2b3c0038013001500160098004802b01540078225111e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880080008000000400024000000000800200460a0100820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880080008000000400024000000000800200460a0100820000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880080008000000400024000000000800200460a0100820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 68, 77, 79, 85, 86, 90, 101, 115, 154, 157, 174, 203, 219, 231, 235, 250] 0x4000880080008000000400024000000000800200460a0100820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 34 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 33) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 33 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
