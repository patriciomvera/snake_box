import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b5)) (leaf 0x1622bc558a7)) (.fork (leaf 0xb615c2a853) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021f43d86d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe21a433849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2844e895) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b617c2d84b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239454869)) (.fork (leaf 0x340580a012223846010) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61cc31853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c62cc51883) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1622bc48831)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623445883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b42682d) (leaf 0x12a824))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e470881)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2781f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722844c889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1cc2b837) (leaf 0x106605262))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 2 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xe616c29843) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3746689d)) (.fork (leaf 0x20220430841) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61b43582b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822e45a839)) (.fork (leaf 0xc21742681d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2744a815) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21d439855) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc53827) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1762dc59833)) (.fork (leaf 0xb215c2a819) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3a4728c5)) (.fork (leaf 0x15e27c4888f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de37c678c7)) (.fork (leaf 0x1021c436869) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce12423843) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f899) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1141d9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac33863)) (.fork (leaf 0x1da2f4588ad) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15e2ac4782f)) (.fork (leaf 0xe615429813) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x2022043f861) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c632c61883)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744a88d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1722dc5a839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1aa2644a893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1762d4598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11b806))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x5b036)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619c31843) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d81b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e43a869) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e22c4578ad)) (.fork (leaf 0xea1642a845) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15224444809) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c4b88f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1762cc5583b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1722dc598a7)) (.fork (leaf 0x1b21e42c857) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14224447889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1322240c809)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xce18c23827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744d895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b634c6589b)) (.fork (leaf 0xf61cc3585b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2b44682d) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bd)) (leaf 0x1de2fc588af)) (.fork (leaf 0xb615429843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x202304588a1)) (.fork (leaf 0xf21a433829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b616c2981b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3b47586b)) (.fork (leaf 0x1a625c49883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec39853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ae17c2b853) (leaf 0xb5563234))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d639471863)) (.fork (leaf 0x13a2444688b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d636c6584b)) (.fork (leaf 0xfe1bc35867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x85)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842e851) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1de3ac5786f)) (.fork (leaf 0x13e2744d893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1328b4))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xc217c2d857) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc2a835) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21842c857) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde1a433827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d81b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023e440879)) (.fork (leaf 0x17a2b45282d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1a616c2b853) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043c871) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61b435863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1722dc54839)) (.fork (leaf 0xba16c2a81d) (leaf 0x120890))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa25449815) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1e62d459893)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d2394718c5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c6584f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x103145) (leaf 0x79072)) (.fork (leaf 0x14227c4e891) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17a2d45689d)) (.fork (leaf 0xe619c31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1622bc54831)) (.fork (leaf 0x1aa1642a815) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43584d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22644b889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1dc39867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2b45582b) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x16e29c4b837)) (.fork (leaf 0xf61742d81b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16224446889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61dc39853) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x16629451883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x110619268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b9)) (leaf 0x1622bc5388f)) (.fork (leaf 0xe615c2a853) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d21c434867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17a2844e88d) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b617c2d81b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x10e1e9)) (.fork (leaf 0x16625449883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xea1541a815)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1622b454831)) (.fork (leaf 0x1ae1642b853) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d6394718c3)) (.fork (leaf 0x1962ac45883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x20238460881)) (.fork (leaf 0x1be27c4781f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822f45d89d)) (.fork (leaf 0x10aa13) (leaf 0x123896))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b22e44c889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x20230440841)) (.fork (leaf 0x1d62b45588b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xea15429845) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1722d454839)) (.fork (leaf 0xba1542681d) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e2644b893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba14426845) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21642b849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15e27c4788b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021c434831) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4c821) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1a433863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf61cc35863)) (.fork (leaf 0x1622b44682d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de2bc5388f)) (.fork (leaf 0xe616c2b853) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2022043e879) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ca334628c3)) (.fork (leaf 0x104169) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822e45b839)) (.fork (leaf 0xc21742d81d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x15a2744888d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822f45a89d)) (.fork (leaf 0x1c61ac33863) (leaf 0x124898))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b62744d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e42c839) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822c4578a9)) (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2844f88f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfe17c2d84f) (leaf 0x122894))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21dc39837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15e2b45588b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e2dc59837)) (.fork (leaf 0x1b617c2e85b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a224447889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61d439853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x19222424809)) (.fork (leaf 0x14e29451883) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17a2744d895) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x63e)) (leaf 0x1de2c45782f)) (.fork (leaf 0xb615429813) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2022043f87d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19631461883)) (.fork (leaf 0x1d21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b616c2581b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x16e2d459893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac3382f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x114a27)) (.fork (leaf 0x17627c4e89b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(finish h)⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822c4578ad)) (.fork (leaf 0xea1742c855) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ec35863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10813f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc217c2b84f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d42a835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1b21642b849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e27c4780f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c234448851)) (.fork (leaf 0xf61d439863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x18620c21803)) (.fork (leaf 0x1822844f821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822fc5789f)) (.fork (leaf 0xde19c31847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4d893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2b44682d) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xe615c29813) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043c841) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x10d1f7)) (.fork (leaf 0x17a2744681d) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722dc4c839)) (.fork (leaf 0xba16c2681d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7a0d416825)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1762dc59893)) (.fork (leaf 0xb215c2a849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e2444788b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de33c6584f)) (.fork (leaf 0x108a0f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844f89d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe61ac31843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b62744d81b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3983b) (leaf 0x133836))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1b235c2c857)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822c457831)) (.fork (leaf 0x1aa1d42a845) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846f8d9)) (.fork (leaf 0x13623445883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe15c2781f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da3945686d)) (.fork (leaf 0x1722644a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1cc33857) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62b4558a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1b61742d81b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a472869)) (.fork (leaf 0x16228448889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc39863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422744a88d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x102a03) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1be35c4f897)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b7)) (leaf 0x1622bc5588f)) (.fork (leaf 0xae15429843) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021f43a86d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2023045e8b1)) (.fork (leaf 0xe21a433829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422744a81d) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x12e25449883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e635469893)) (.fork (leaf 0xf61cc31833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a2540e815)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e22c457831)) (.fork (leaf 0xb215c29817) (leaf 0x11a804))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19623c45883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d633c6588b)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c470881)) (.fork (leaf 0x1be27c4b81f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1be17c2781f) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22844c889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1dc33837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762b45582b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 3 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xe616c29813) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x12622c41803) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1131c7)) (.fork (leaf 0x1d61bc35863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfa1742a84d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13e2644b893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d439835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde19c17827)) (.fork (leaf 0x1622a453889) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c436831) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f899) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17a2b44e83d)) (.fork (leaf 0x101163) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2c45682d) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de2fc578a7)) (.fork (leaf 0xb615c29843) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2022043f841) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x102169) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13a2544681d) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc21742d84d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16a2744a893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b2354698c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1762d459893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2b44688b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3346284d)) (.fork (leaf 0xde1ac2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5d03a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd619c31823) (leaf 0x124818))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1762744d893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e43a859) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 87 [83, 95, 119] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1622bc56831)) (.fork (leaf 0xb215422815) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19224444809) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1be2844f897) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1762cc4d83b)) (.fork (leaf 0xbe16c2b81f) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e27c4b817) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be3646b857)) (.fork (leaf 0xf21dc39857) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x720dc1a833)) (.fork (leaf 0x1762bc568ab) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1722dc59897)) (.fork (leaf 0x1b21642b819) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16224447889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x15222414809)) (.fork (leaf 0x14227448821) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1bc33827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b634c6585b)) (.fork (leaf 0xf61cc3583b) (leaf 0x134838))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bf)) (leaf 0x1de2c45788f)) (.fork (leaf 0xe616c2a853) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21e434867) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1a62cc49883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x16e2d4598a3)) (.fork (leaf 0xae14c23817) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2444688b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a2334658c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842c851) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2744d88b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc5588b) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1622bc568a9)) (.fork (leaf 0x1aa15429815) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d232462889)) (.fork (leaf 0xf61ac3184b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x10613f) (leaf 0x10ea1b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17a2ec5983b)) (.fork (leaf 0xc217c2d84f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722c454889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2d459835)) (.fork (leaf 0xf21642b849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x14620c11803)) (.fork (leaf 0x14227c48821) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xee1bc33863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2b45288d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de2bc4782f)) (.fork (leaf 0xe615c29843) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2022043c861) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61b435863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742d84d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744c895) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1762dc598a3)) (.fork (leaf 0xc21642b855) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d2394718a5)) (.fork (leaf 0x15a2744680d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be33c6584f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x10c145) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844f89d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1c61cc33863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2b45582d) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822c457891)) (.fork (leaf 0x1aa1d42e855) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be2844f81f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644a889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1dc39857) (leaf 0x105603262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762b4558a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a224446889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda1341680d)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744d81d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10117b) (leaf 0x110619430))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bb)) (leaf 0x1de2c4578a7)) (.fork (leaf 0xae15429813) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2023045c8b1)) (.fork (leaf 0xf21a433849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b61ec2d853) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16625c49883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61cc29833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1622b448831)) (.fork (leaf 0xb215c23817) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d6394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21bc3384f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842f851) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de3ac678af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee19c2b837) (leaf 0x10760740c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba15426845)) (.fork (leaf 0x1762bc558a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1aa15429845) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18622c41803) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023e4748d9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1722d44c839)) (.fork (leaf 0xfa1742681d) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xda14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x1722a452889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642b819) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da394628a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021c428831) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11620c05803)) (.fork (leaf 0x1822844f891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd219c31827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023c440871)) (.fork (leaf 0x1da2c45682d) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de2bc5382f)) (.fork (leaf 0xb615c29813) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2022043e841) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x120810))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d632c5586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde19c2782f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x102145) (leaf 0x73066)) (.fork (leaf 0x14227c4e899) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1822f45689d)) (.fork (leaf 0xe619c31843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762744d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b235464859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1aa1d42c855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0x19226444809) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b63346588b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1be2844f88f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2781f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc2b837) (leaf 0x131832))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b61742d853) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23a472869)) (.fork (leaf 0x14224446889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae35469853)) (.fork (leaf 0xf61dc39863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba1340e80d)) (.fork (leaf 0x15629451883) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ba2744d895) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de2bc5588f)) (.fork (leaf 0xe615429843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2022043f879) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21a433829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16a2644a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3346584d)) (.fork (leaf 0x1de1bc35867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe61ac33863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x106a0b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xa213c2684b)) (.fork (leaf 0x1762bc5582b) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1622bc56891)) (.fork (leaf 0x1aa1742c855) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6789f)) (.fork (leaf 0x13224444809) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023f47a8bd)) (.fork (leaf 0x14227c4d897) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc217c2b81f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d42a835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1622b41882d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642b819) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61d439853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12222408809)) (.fork (leaf 0x1c22844f821) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde19c31827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2f45682d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1a61cc2b853) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x20220438841) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2744681d) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f22e45b839)) (.fork (leaf 0xfa1742d81d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba35462855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x15a29416825)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf21642b855) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15e2444788b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c43786d) (leaf 0x12c828))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e821) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe61ac31823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4d893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x20238440861)) (.fork (leaf 0x1622b45288d) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e22c457891)) (.fork (leaf 0x1aa15422815) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023846e8a1)) (.fork (leaf 0x15623445883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21b42682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc70881)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x1762b45588b) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b617c2d853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d239464869)) (.fork (leaf 0x1a22c448889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b635469853)) (.fork (leaf 0x1e61dc39853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde13c1780f)) (.fork (leaf 0x1c62ac51883) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2844e895) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x104a07) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe214426811) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb7a212cb0d16262d9220fc1bf040910661ee8bcb07b1105e12a85d6881b0e341c381fe881305f427a43f585e208e417143f384560b9a1f7c2e7177a0b821f6c46108ba080a1e7c45f0b6e11421e2c5bf0b250ebe4e383ae878728345028b64877f108421181fe876306e44d483af939608121d6c5bf014e0a1a1d5c12d025e080a1d4c5c10b250e8e2c9839d883a106c0ff439785222e9414641b9934a06e44d443938b7e2d5a1c8c411081e07fa1c1c3e307d2080a1c0cffd20190b4e1698e5686ff0b4c72a437d85a6394a1bdc2d31ca10de61698e4e84b7096c6b5437784b635a21bac25b1acd0dce12d8d6486bf096c6b1426584ca35721aec2651ab50d6e1328d5886b309946ab435584ca355213ac2751a7d0d3e13a8d3c869309d469d434784ea34e21a2c2751a6d0d0e0058d2e86830a9466e433f854a336a19ec2a519b10cee1528cd6866f05ac65d427b84f632aa19ac27b195109f613e8c9c857709f464d4263991a0aec1318c7e86670aec63d4331968e0d5202ecb4b00b90cbe48e8b54865b309c4fe432b904e2fd441243298dce2302190c41703fd0c261b783d485f7001c46988a112150bd63b3876916c9016602c805511f21d22179c20d0d2e25f434642d39c96000472642a1949e2944100427799661a8465a42759a6608cc69a42659aa2354c0bfc17f16ad09866a08b9f1a8509766b68d6f0365096e6af824b1ac105b66908d1f173233da085c10b1a15002e0058d1b1a1609640058267054a346c0b68ccd19ba33bc00582a502d6346c0b68d1d1a06341467b8ceb19b60b4c665425999c22e54671416d9a16330c5c58cc480170bcc0b682a519be099c66882a1198209ec658825d04b60984132827504b2002c80590091881002e0058c4e84b3096462e427584ea319a132c26518e909861308c8484b7096c64a425d84ee328a0b6c2a504ce05ac13d827d19e633d46718cdd199a333c6628cbd1956327417a826304ba31f463f8c7918da05b463542f5991a1cf464442f3854a099c0b58d071a1233dc1678cef19ba333c169ccbb19662e0c65a42cf99ee33845c88ce285770aec634820718d50aee12e8c6c854b334c1238cd484cf05ac1508cbe82d70a9415d826704c609746478c91191231f463f8c7918da05ac63542bb84fa327a152c27b19590a86150827d04ee3282150c27b195d09f664b8003193109ee652820d194d09de12d82671925096e130825b19050986132826118e5099613a826518c909d613a82772012401c61f42778016313213ac25918b5099e12d82631901096e130825b18e10986132826118c509961328267200e401461e42678016312a132c25918b1098e12d825d18dd096e130825b18c109861308263200a400c61d426380163122130c25918ad097612d8c5f04ba09848008fff186d09860058c4484bb0964629425b84b609748019001187109760058c4684b7315412ccb4b18a1002e5a38c42801300245f6800a84af00245f5800a84ab00245f4800a84a700245f3800a84a300245ef800a800f00245e2800a800b00145ba8006849700145b98006848f00145b88006800700145b78006800300045b68002846700045b58002841b00045b48002840f00045b38002840b2d345a48b6084072d2c5a38b5e84032d245a68b5c83ff2d1c5a58b5a83e7002c5a1800883bf2ce400541dd966e002a0eccb2f0015075e593800a839b2c9400541c99642002a0e3cb1f00150716567800a837f24b400341bd9256001a0dcc929000d06d6484800a835b240c00541a98f52001a0d3c7a3000d06763c0800283371de400141998d86001a0cbc6bf000d065635d800683271ae400341918d6e001a0c7c6b5000d0636345800283171a1400141898cfa001a0c3c67b000d061633b8006830719c400341818cde001a0b9c641000505b631e800282d718ec0014169800e18dc0024159800e18d40024157800e18cc0024155800e18c40024153800e18bc0024151800618b4000414f800618ac000414d800618a4000414b8006189400041438006188c00041398012188400541378012187c00541298012186400541278012185c00541258012184c00541238c0e002208dc6030011045e3008008822b174c00441118aca0022087c5630011040e2af80088203131c00440fd8706001207dc381000903de1bf800481e30df400240e986f60012072c379000903861ba800481bb0dcc00240d9868e0002064c3430001031e1a08000818b0cfc00040c386760002060c335001102fe0ce8004817b066c00240bb8332001205cc197000902de0ca8004816b064c00240b383220012058c18f0009024e0c680048113062c00240818192001203fc0c7000901f6062800480f7030c00240778182001203ac0bf000901ce05e800480e302ec002406f81720012036c0b7000901ae040800080d301fc000406780fa0002032c07b0001018e03b800480bf01d4002404980e2001201ac06f000900ce0368004806301ac002402f80d20012016c067000900ae0198000805300b4000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xcee2f58e44866b0dec19a86131c690cd62f58e4286670ccc1ba80d51a920d6a199c25d1ae90aee15d837306b20d1c6a342bb84ba35ca13bc33b0bae09dc19a82bb066617b2293ca4d0f1e215c31f41d19e6a284479941cf839e074405d8526836b23b43a681b5103d0e8e2de83a28a6b083405385348c1f3c2c78685690c1d19e610686910d1917464e785d084af095c59a4677841a022c041460d96ae16f430646758ab22a82339c20d019a029c04145cd841a17322a4c29702ca15242a24567808a159a27fcb5715920dbc27f44c184661302338c20d0156020a337c20d0a6914760b8851c8cd3002459e44b9801212e2333c20d08f1197e17883f28cbb114c5e684548ba7038c10680a9080e08dc2e9465b80f601b4228465988ae2e2422846578e4e2fe4396465385be2eac171459d8b3a2ef42cb40cb848e032a27ac4f516ad19465368b548c0b095c302464d848e1b1a1a5c0010695192e00186808c930944520415b8466056a266c2510999191e12587ae8c8b08340414643840e00da1c2c005070913de27b8b568c8313fc5ab44fd89fa2d5a27dc4fb16ad067e125819e80f3000c03c463f84661e0a19cc007067118f65378b548c7729c45aa463994e62d5231bc2571669189e0048b3c8c1729a45aa4349841a1a3219ec0090c1509f6280850716c503561a480d51a52347c3af8d2084b333843758ce281ab189c19e8d0b04b20cf4685862701aa09f467e8ce50676175c13b8335057617b41998c7716f231e212cccf719f6096413e40d599c203546714635845618ce18b82e88743283c36d832c87370e6c1d081fe84cb2d5c2e38b5702fa0992318c8c90d3e1ca2317cda11066368a316c9d113b22d92315caa1184917b62f68c8a867b0cf468945df8bbe3f42314c5df1f9d189e19e8d1484ef09dc65b45d78bae331a312c04500c60eda191c0ad06460a1a311cfab1f5a15645ab46218aaa151c5b1461f9d760fac75e461d9be622446fa461b9e16273478646199be622546fa4617876a03941db46159082089c10280050405184e718831b1c5d18467008e031be637d46f38bc11bbd183e4e98b648c1b0dbc27f4609877a2ddc1dc4607877e167a301c5c7014a0a1a2e7caaf0b9d180607585f505d117ee1c484b70ac517e61e189fc8bef27244e28b648be30a5414744f98f7a1f1410043f785ee0b7a1a1c2f705be0936127824d03fd0cfe3588748866f06c416f42cf82ce13c2152c167060207a213ac66b0cda0f6a133c4f916ad09962ab856084c31f443e4820084b725f44bc820082d7117c22d8b6282173aec1fb8ebc801709842f8825b04ca09ec6a78275067e0cdc005816b04ce0a946978d1f1a623384167810b19c634843788cb4821732ec667810b19c634843978cc4821733746658cdb19e2340c0858d16866f0cdc675834302da33fa19fc34302da0cfc6818d19001634c22f8c25d1af109866c68d8b0be209846be45f184f6352c1ae8377069f09746bb427b869e17c419e8d1904f60cfc68245f19a5a0cf46898d0b1a5634845cd8d1e867b09ec6808cff059e09f61318ce684f7098c19b8cec84c70cf42f885f704f609f42f682628bef09dc65c45f18bae33222f6cc890cda321a2f5ce3d000e38fa2f3ce77000a39e22f2ce851291178e79f84bf1e8117867d085431f45177e7e685ab1f9517667f682571fdd0d067fa80091fed0cfe19b8cf10682175c1338ccc866f0cfc2ec8277066d17662eb8cca86e339ac5ab83711cd10ae66f982b91be9175e66180af1989175668f8d210ee61dc410245d3811e020a2e8c9191359173e5508c288b9b260c34a868c8b9705fc0578879050d16e67c285051f0d16de5aa8a6f184629c22d7c19303321d2a2d6c22916c5069e40e81a71041160e47c879f10390a8e1478287014a080c151829f16c515fe2e3856b0af7146c2bbc0a5040515ae0ba851c8ad33c2c4ed8f0c8acf089c0f3432188260c822b2c6e711e61d222b1c3830406013c20c40e1889a0384229439382fe0e4c5ab856186de13d22afca45148e08022aec4bd0ab701541ea45538e9a06442a8c7590409153e116822f03fd15365b18313052a0a322a4cb8504e1151614b853b82ca09ca1d5c3ab0406010c084453982f60a1a29ac22f010514ce06b80db03fd14c625f83de8a5f2bec4d2452b9352308c4d541918e9a06443a4452787060eda290c2df05d22f0c460451f94d62d5228ec297051d146e143828d0162146614c82028a2b0ebc227851393ae14464ee820489e70e0c1ee44f184da2e0413844d5863a134e0d183ee83db1f9c0f68ba903cd13461b3846d089d132e44b889316c913264128bf1104512e651884b8898f369c6de44c59be60a746fa44c38aae0f6a260c78d0f0512e647f8b3c84a73ed41298fb689672ee416f44639e16118c786449f880a165a24cc4050b31125676f8ef2891b3d2c1288f4c890f3f5c243448b97ae166a222c4451fc1121e2228fde890716745db8592890312043a7447b8dee1c0423d848197e21d4223fc7c1154111ee37b87010e9d11e6364868c88ef16a423ac2310b31112e2d4859888931b6c4fe4447905a20c45b244459fb609547ee44318cd610c2221c86910ce0802214c98d085110ce3a48bff0e9510c647986cd0e9110b64328863040110ae3e08aa08853262c10044278472) (ReplayFast.packedGroup 6 0x34426a44c386de130a422c0af0d62114241fc4bf145a115a41dc36f0962115a372c6e10dca080241bc055007520d65218aec807700ec32148298e9e060c3a4472797ee1c9a40fc75b0eba2d92407c32f10171a7c4d2480597f226b2331c2050cc6154a401c7570d4e1d3a400c6ab0ccd1e1e10082610f321e1a3b1c36b06951d8601f8642813f1ac42194085813e02122d7c7630ec22d920c7c18f0b5d1ff6415879d104d1fee2358b6287e30fc410142bb8b7e167a131c82b0409063e0ca818f0e9505b6131816d057505060a083388ff33b143fbce9b1d5d1fd67c28a811f0d08666d082191b451fce78584731e191fc62e3836f089a2f7422c478785421e1a3f7cb5704ce2f2c27e47ed9ece3de23f4c34f06ed1f9e6d088411b451f8e6e48dd08fc30dbc2de84568a273c2c2898f0c8327064c0c789a88fbf05041014197935a065c4d247dd92362ab43d542438482090c0ff4235846a08dc0ff47db9b4220e46d147d9815e11322d7c5af13511f5e34b8200827f348468f813f028a080a3e7c63f04011e1e10087870c7d1f2e7818f18810b021432247c59e323caa3e1ce59065e396a3dfcf7d1f191ef638a85e3088a1a641a7848706ed1eee562862689ab0bdc26a47b9863e2d8a3dac7b10f6a08023d9cdd11bcd1ebe34b83488f5b1a4c1a447ab8a3e06a431c47a985ba2ea417147a78ea62ff43a647a58eae1aa43a747a38b5216523d0c91b161626923cbc6ad06911e1634f88d90e491e0e3e983f685db0bb418582e28eff232c3bf478185162e84146477f8f6623020a3c149028e2d8a3becafb0b5608c42cc477b833214aa3bcc29702e21cd23bbc7cb0f8e08023bac0af015a1d223b3c31505d1153e0ff854f0ecd136e26d8b568ee70c6c05787488ee3290c24185bd16ad1da60b0817902b51d9e0b081a102b51d5614c8747814a0a2a3a2c69d0eae1ca20dec63b037a147a39fc8c70f82230239ec6a30cf11cd61478b8d05210c96188832516c51cce05786ad08a11cbe1a8834a8e5b0db41a547238b5208fc2cc471f89b2135c0ff421184220854101466f8156022c33745cf8f82173a38ec30102c207a238dc6df06911c665258a4d04011ad678c8f1b08c63bfc7718eea8d1b2d5c2e3817b09e91a2e7b28f7a8d133d947bb437b9eb63cdc1bd46879e223c8a342cee71e011a0e7738efa8d033b0476b45eb9d2e3aaa2f2c5eb0bc919fe6fc8e0e8cfb37e470a467b8a9a378a30acdcd1bc5184e6e68de886ab0d546de408d811a36622f3cd811b310de60468d9286e336046c94359866a1a347894335866a1a2c77e4335866a1a247744335866a1a1c76c4335866a184c7614335866a179c756433586e20cd41ac83791cc10dc61b88e98866b17fc19a86851c4d17fe2fe86831c2117f62f086811bf517862a6867f1bc915362a6867d1b9d15361aa867b1b7d0d7e5db85a70b4615321aac25d06be36a212ec08d06aa3652046c34504ba360a01bc00f001a081c02a840d006d020e10680d7011a090c04145df9072087c30a4479931a1a4c10688590d5a11e22eccb2b150901862ff806086af17f41ab426384c61ad215dc2631a1e0aec2f08d26868b098c1a285d91a21094e12985de8bdb17b42ef469b84a61a6a38ac5ed0d351c4e7c18f928e233e047c9470b9f063e42384cf811f211c167b08f708e073d847b747019e5e0dfa37bcf091e3d1bd67838f1e8de73c2478e46f19e0e3c7236ecedf1de91b2e75b8ecc8d933ae476646c79d723b3a362c3751d450b4e70d82d28d87387416946c19be2381235fcdef1c091af66f88e068d7737146ec46b99b8e376a005c00b1b691ade0058db28d6b343c1a242638d6a098c67446b599ca33f21a0cfe506810dde7f1834086bb3f947f4434f9fc63fa206ac0d51b390cce06a8d9a801703540058d9e84f70ccc6c240d58d6a0d3c1bb835d01aa09ec6a646b586663622359c3331b0d0d067f38340888b3f6422245df9f92177a34dcfc70bbd18a67e286288d333f0c31442539f3e094a2f6cf9d04a5178e7cc85ec8baf3e5c2eb437f9e7a0dfa1becf3b06f9123679c848d0bc63d12246c48d1ea11a3677c868b9dca1a2676a86879d7e184e75485e786e23a521bace6706e90dce732837286b7398c1ad45e59cbe0d621b8c3790bca179c72e83711cd9179e2f38e7a8bcb179474442d39c5a0b4a1a3ce2b068d0cee714833a8bd7389419a43798d0a0de42f58e230c2638ca2f5c5eb1c811a1670686839bee1a066f0867f9b9619f66dd867b9b4a0d7e6c8835584ba35fa1a2cd25057509762f0825d06be0d546a28d230689097612e8d708bc334342eccce519f109de63c8276870331dc13b434187020d042ec8ff286830d047fd4381870217842ec8ff08bc30d047fc425384a63ecc2f08fa884a7094c7de45ed8bda3ec42f08fa68bdb094c7dd45d78bae3ebc2f08fa48baf094c7dc437f86fe178c7a4437f891a3d521bec37d0bc63d1a1bec48d1ea50dee1bd85e31e850dee2468f4e86eb0dd41bd83711ce90dee2f38e8286eb1794748437386e60dd41b88e7286eb179c74043738bca3a3a1adc35b06e60dc473843738bce39fa1adc5e51d190d661ac835b06e239ba1adc5e71cf90d662f28e8a85a70b4c1ac86131c750d662f58e48868f0dfc1a386131c710d1e2f58e4686770df419d86131c6d))) (q (ReplayFast.packedGroup 6 0x12fc51683ed0cb929064a2894708591b0616f8b9305c91af636086bd1be637d46f58ddf17811c1611c82e88e07342c12c816c83a30744382437f86fe1c121adc37f0e050cee19d835a86670ccc6d748d381aa36c2382c8d30e0928fe4698f6c86eb12347888f2886e70dcc3e183751d4928f61b98ea091af0dcc74f448d891a235a1becf2d06f9281e0768a068ab315645ab4a158abe2852509c015142506ee36681ba8ee3136c3b849f98b8e02941cb808108a125ce25884bf147524164b78697120922d64b989f8874310541d04669958a19a241bc1551169033e06788368f072d5c1b7855909e91da63e68782834b214c34b871a834306843b4405380a60692207c4d7081d26264c4890492a73e147c385b912a521ae06d886a86630cbc19845e78d66179a51dca0f0d9e27f251ac947128a0802519c6db11de217c3bf4a29899e2d5a510cf2b06f9286e02b86429433150430249a1926a2d8c29f89a0942b0804130879f10962812509c71f0ec5281e07781fe940b1e3c31f4a03912a0ef2333c6950ccd280618b839693ff2c2431b49f9960227e24fdc2f104dd27e6427893292cb25945aa49f7896e12424fac2ef04dd27b607180e703fd27960e88702834b033c0d2803a93c3113c1b78b5693bf09741aa84c70432363a2bcc57905dd161e2028ee28af3161c2b7857900da01ec4ef84bf145a113c1b78b5693bf2f6c4bf8a0f13f9276650789fc80db01b4038826e9397251c4a2899e93873c544e0c8d71e4e123203eca771f0d01ee03d808104dd01d603a807d04dd26fe0108019062e146a4ddc72917de1caa131c82f04c526ce3e088cb133e23024d0c949112a0ef24cfc85d10b6080244ccf631ece3dfc3898715088a220c24386991132178a4c7cb050c6d1f1678187c506f9262e75d8bd31d791a1e343837a930b16545ec859a930328bc3a4497783e22dec0f74971840225124b4c6d50d26213444f4967835606bc0ff49658f2a2abc28f43a192fe0e8207bc0f7040501de135807704e1258e6f38dfc91c73df447149619602202a334c8ff0cd1146614b851892bf102c4aec5a90b3d20ae415879d1049256e4c289890401227e4c486af069118666f98df50c32227c5b2440f881e0d441c3876292b30b945c782dc92af0f6c5e483d892ab07fc299864292a7142c5b145398b8e14e24a8c2f703d5253e1dc8bc7076d105e2388416844b08841128b62929b12845b146258c2e1894101494391a63daa4a0c36f0cb124f64238b57127705ec3f749398d3a0812286c50d16ad1bbe37786ed0401182e0b3860a926f217c499cb1715d924c634a8917040124b62298bc908a1058e0b186509247248c5aa492b87060ee2494c8c90d3e1c92493c53d12392496423800304050cb64fe832d0a61248e3288c090c712486001846d0405247e1c183de923b011c0f4417982f213d248ac9d70409244e05c8266922303a407b8608921f0a3c5c3828a921b0584180826a92170884112816a92130c6c47780ad050d04c60988338920f011c29f83b4920b1b843cb43a9848a0ea2113cda11b46087c1138202920712f4056844c8aa31d5c2a840b583d202d40f549018e9a2fec3a848fd84d602dc137472f86a60ef2201c13102662d8a0afc15f02de056a1b6c40306da1cba47bc0fd040523d6368872891d300fc0d781e891cf0e4439148e39f1a178c34c488584960812402cb01101d1ef640289a68c47188c7bf871311321ef2380c6230f7917b631185ec83a30744380437b910a07441bd45d78c46175a246c1d109191ace1c086b28bcb1f0c2f2435b8f860d6a2fec38104ee17f470a43738f860dca362c7c30d890cce1c0833284f70e0413d408d84ee0e0404640d58702035233dc38104ee19ea2f0c38104ee178219ac2770f860e0419a437984ee0e041bc45ff870209dc2ff48df84ee0e042fe8e0e86ab0e0413b835484bb0e0413b825c868b0e0413b834482db0e0413b816c8a9b0e0413b854d1bd11aee00586ba8d73002c35c47158c461c52129c62304a51a6e311869a8bc7188c2f14705910a1c12381c8850e050df60e8837c86ff0744798837e91af22147ae48d3910a3d7a36bc6d30dae0802467c17b02b522fe18b865e917b0db422641bb919222ba01ac1e9006a07ba0dbc1b7037607fa45dc17d051d070e1728b9705cd07060e081c303fd22e62628e00916f2a9c5558b64916b055c3308552916712fc51688b186de1132457c8f30f9a2302456c98113060802405ca0f101522ae18d88ef04620e5a454cdf3056e37d2237c46708de2d8a452c3e900860eea1cac67516ad0e3e1c7839503fd11d62e08474914306ac1fb475f9a421d7c68f489d91e6209a44dc31505c922667c78f751ef1225e7c288471f0d0b8e18b80d105c522561f283e716c5224e1c1836507bd10fe197843f0d42269204cc09701322692448c091053209ca447c61f1d9122362228699090e220a445c50f16ad016602c8642911312fc51783d48d6f2d5457d89170a3d002e1c086b70016363c10c400b8666002a442cf5709b63d621c0cd4102ce350a13bc381009609da441cfeb0681220637086ab069121fe06881af106d21d60d885378a9614da439c62f1af921c65ab836f10db152c27a486b835e00ea430c9dd134500e602680390c85211e5408a7f040912a6254849089ab) (q (ReplayFast.packedGroup 6 0x245c405410194aa2d8c1de81010921190e01f864307920ee234cc4631dc5188e34c8486891b25bc5168a3a87032ccc441437b966628fc492862284b322e412c89de86b31d9445c8259091909de3b282591172234c1bd87c304ee0e041ac8f2291332ccc44c470196661c02340c7650d0117f612c88b90bf91b763b286dc892b1d9424a408d84b2023233dc259117219ea2f0c2591172178219ac76511720964469833486f309641bc45ff84b222e42ff48df84b222e446f435584b222e41aa425d84b209720b6c25902d9131e45c84c68a9b22e412c854c8d7722e435d400b9172002c6e28dda888b2ccc22244879666121a484c7651db5223645c8dc2908f22e46e048298eca3b723d0ca1d0f411dce52a8a02806f00fc01b473d8db623021d3cb330d3622320d4c16512ee02ec138419d8a1a091c423419b82ea0a5c2b587730515046e0cd819d0a3d043e0bd890881ef120c11e839c80630b5c1688b470062233c02382d7057e2d54018891d0dd20b6c16582d101be034406d8b47169225ec4a289470886290c57d8aed0b7a24fc4a4836f0a660e741b68a130b3e0cbc1a68b4d0a3e18e40df81c90352043c1b780f710da2b243e08674821f043c3c68a350e7a081400182030afe11cc47886ab107e20a2087c92712ee07a4087811b074e1f341b78aa10cea07740e28b3b0a620f7c30685f9095a142c0038b6280631ba416b82bf05b60b4406f80db16aa2d1c5a4897b128a251c2218a4315f62bb42de894906de059c0b08533073a0db4509832f069a147c2a18aaf008e02d44a88b4d136e283c4fe84bf00e6080c0188b34969b0cbc3de4b4b8cc221045654b49874605ec0ad81608c17059c3288c330c152d1e06d80d70e3d24762a18aaf12392d1628684f6968719f419d4b41933e15fa59fcbcf07652cf625f8a2d089d2cde467816081ef16f459b407f8e3e167a02fc07f00be03da59dc4bb06792ce60be8734966f282c59b816503e12cde0498266941702f405c81f082df246c505415d82de05740ad4b35927e13ca4c5c98b1d4d2cce5ab8fd30b923f5235cc8b91b861ae2598cded0c210ade0bf85c90fdd0ace15b82b30405269e4b78a0f135122e66db823b1b7106366ef8deb1171062e0c6818b134d17162e2833c965f01141f4894e965b27cc4f489ac9657250c7be4b298cfe1792041c0ab080e020a593c1ff0a660e743384b25809a255a591c455171a115a590c3ed080a11023a3c5c10e8d2c7e6e484c51ba2258a588c31701d61ea2191c5c106452c2612c8d0b0ebe0972148c51905210d1612c834495ff374c6f38aba8933170424c4ab5815a2ad257cc8d71d652bde0ff8af381561132578c85110a60802156c383055a22524d1c9a31856269a1a2c75f0689282e50589ac95d7281c258840095d30d8c25d83de93630ebc4d889b5105124c63de89310a552b9e2fa8a5282f32d5c38f836f02f12b963ea863e95c7059c28f433785de08e419b4ae182ea0a4a56fc72b0e5226ec025830503d129562498a54910b11b44eb88848083010401881e695af0dbc2e3890295a702b45674ad1867637f470945918b22162416f47d9953e1eb42e087d8959f11345ea844e87e70bbc1f9415f816a057c01f81fe935f283c4d74acd8456070a4d7c69f135d1236469848d07021f0c13b83591e510cee469833a8bcb234c2f2434791a60d1a361c8d30d850b4e46982d28a7314e41204885910a080a565c7cd11e6208216ec31505b92b265ab836f0c1a02cc27a46058b4a1812563c4bf107e01cc07b4933930e24ca034c06700d20a1a561c06700d61132039c45700e61132200c497080212423b3c2ef0ecd223e75a888e957f1b3446488c0940b291c5024677847e1074054867691073bac78286f713ca1c2438a84451106121c34c85e31f1a3df44a18a211e321ad455ec61b1ded1f8e70086110c3a1f8a286c50d1116080a296c5990a5a165a55dc4c51bf924967b18f66919b222c49243f18b4e1812085cebb1d7a042c1f840f5918623345b2406180c203d2492c50d12492ade048810881630c5c14680b1050d21b65ab886d0a96295e059864092731ab43a443b192720ec24e3c9c714ad2ad618b828690db21b45ab47b1829605343d8878d0f3e1c624dfc0a1137d2ac614d829516c5244e5ab817512252aa642c82f2954b0a5c0ba890e872b152c1ca4aa387be2df41ed4a9f90ae21641004a9d8aae016c1ea4a9b894e253254cc79f0c7d10262048b568a2f156428b8aa08813155c2044a97949e2fbc3a248d39c420c1470f40d591a603545488d9681ab03546d74a919b42368c5d88d8e8ecb3b4c4bf8ed08e331c643e746e38eca1dac102402d806200b40f846df94862d521b0c361069510265ab85bf0811085e36f86e30401084e10b821316c52a26521844315d92a1634a834894ef004c0078b570e3e16fc0bd826694e7080c28c809514e301d403d806d019529be7818f7d1e3228844a144b39afa179c6d58dad0432363c1b842e189660b82536ca11135129ae202816b08a929a60b2821f03dd298e130881c8ecf08ac3b34a618d9a230252fcf151e2e186c77b868294bb0bc429982de94b709c403b80bb070523ae475875b0ea5296604b826a94af24643de4a5589362d8a529c2f101be0b7a4cac9950a3d293e34e87570e55027e51b809e9493) (ReplayFast.packedGroup 6 0x9e22e6c49f1dc63bbc1c089090ff20cec7098aff163e2e442638b0b0d3e27843ed81b9015a17546858b4887033d8c77b8f030dee27945aa8eeb0d6a3bfc510838084f33e146858b8f0ebe09645c940c984722d5c2de855712e60dbc17785590f8609e45aa8949128e25140648a4315f62f0c5208a8b15da21ec43e8877103a20943368a69166a01cc05285910aea113c368807b0b9a2852064cb5704723dd44b987c304f22d5406484c51e4208e42de897306de0bbc70584e51f0a3d8c5e6884d1f822f12426c945128e187c7498d7d04f6035435c888d19ee0d1425988471bae1af416986c51d4e1b2c7ca8d0b0ebe09646e98b311c2e0d1c46b8eb31d9220a436e8b8f12121fe419d8e131bfa184c4268dc88193131479082ef1292226418b83ef166e032244cc945128e187c7498e0b1afa09ec06a86b9111a33dc1a284b3108e375c35e82d30d8a3a9c36585bd0472127c77184951f822d547ca8d0b0ebe09646e98b311c2e0d1c46b8eb31d9220a4777884d1dee3c0c37b8b551c1637243098dfd1c260cec3fc89091dd61ad477f8a2106fe0e067b1838112863e147c387f51132143c5e8c92113852f36360858112052f1611c85bd06de0bbc2c2858d09b20b7c0398ac30e3e1034474802702ca2cd25d9c41d17652b860518473089d213650a869f10991f0e11c85bd06de0bbc20a81c3089a0a0213ccb550a8608e45ab85bd1eea15647908bc31f8209e426d8a47093e3b8c2628a0f16aa08e42de897306de0bbc7058f95129228d434a8bc50a5602b43e18023003602b418b851915c11f0e22784d108e6158a13cc55916ae3dd417789730b7a08e42a18b55178613147e08a0f1e4215047058f95154225244a282610d2a09e41f782e5179a08342de836f0e3e15b42c0802700e60f743e181a907052f3624f8ee3178a03245e3c161119d2f1630f8e931afa09ec06a86b9111a33dc1a284b3108e375c35e82d30d8a3a9c36584950d2a3d8c5aa8b7b1dee342c3af87c304b237246e98613166237f470b8e13068e0cec46b87f91d3624244478eeb10523bfc7778b8f1e063e143fa86f70d6a282c49089e514423c544a189c111312f0e5218aa1148225145a38260893f16a424f4bc181de190a5dfc5df1b452eee50382de95e710745794b9d9772004401f815f125529ae34b884c84f308e42aa854706de0c2c13c828114d6113c2958b9d08d218825dcc39d142607fa352cec512110f06023895087670f041d946798d4a19e219cc3f915610c461888338929b01c4040892c91c73bdc20285891dc63f0477787151e06111478c835d14420d044a188e3090d190e1c686428ff722544a643d18a66011c4aa81ff07a601341e483d10c86115c03983bd0a7e080c25087fa929b25341de484d909a220245fc0d1117d0bce42682f2976b3c2c7868b4d08e211a4112438587c60e125d9c0a908992ec642e8b46973b168c238852b0d421a7c136c26d173a09ba5d6c4c71ba52eae5cc82029753131c30a457787da15da442cf0b1e1a1fcc4424ba78bae18a42434ba39d3a3aba442c9dd11092e7e34e89dd0a551446771861f19ee0d146be83710966211c6ef8511171a1a625c2ceaf1dfe1fa676289091dd5064e3ab81930ea51a667538ef71afa3a4c3fc89091dd61ad477f8a2112863df47c685e304a611143f484870c52175c7c48f791ece270434c8f150d021fcc23685eb044e2e142f24b9b85de068c4bb4b9986c60f8c1ee40c98b8227b4056841b069603242264b9392122bfc5c94b85970a19fa5cacda11b46089c123883897272e343fc4b919bbe2c7c5858510971f3bdc7788b7c8a23377c57f8b1f098e1a7c3ed87e70a5606e4288457788ae114c1b18576971b384c19d4087810e191247bc45700e623da5c5c36908992e2602283e907712e1e05680b0970b33dc685875f0cf52e0e4148ef10dba2df678186f70d6a27941d3ca210e12250c7be8f8d0bc60e9a5bcca31103d0176336805c86970da41a54b758712295444a83ba96e716cc2d185988ee70e243b94a0380e60e0a1f8c38914050c0e18183f0940729541f88a0296e31fe448443bd877a2dec1dd4b6f8352080a52fcd7d1e2a297c3f9846d0d02089c2f585ff8bfe17923dfc7bf0e010a260568ab106260a225b6c54b16ad1f7e7c2819d1f0d1a667768eff14be1a6478a413b867204ec3ef4b6b882a127406f849096d3168c13741a58d5a06922cdc5a30b352d9e2f5868096c3212c4268200855337cc1548df4900310b4400427784ee0cd477b861b0d0d2d7e3bc857a96bb00142a841358142080a065c0a3026a119c06546578caa1d6432b47398e722d6e39b882096b31e7c31f4b5396ca2396472873c8d5f217435748c191de23025a4cd8f169106160c287288ff33a9c749861f0ff128163e4879f14091abe3578a8496930de45a44b51875e1a7429547a18d3e1e825a7cab104e5197625f865c833f05940cf4b4d8fe6080c236cf0b08da3c325a4c4c710e60962331c8030cc524867858f0d0fe624842894b478d2a2002599c9c70761218634e8860943b2ac439a48399072210410249df89262ac2159cdf3056637d24dcc551106e19844dbcbfd0ea5056e0b0815a924b105424141838306062441047a388161e8a469c2eb06160b9245cc9b9134d220e175830d05c91f0e42688008ecb)))) (q (q (ReplayFast.packedGroup 6 0x1f3446048e38e5e37f245fc38f0ec122f61b78a0291330e0c1de487d8cc21d4a43dc081089d21de05788b2909b12f45d947fb928e251450a47f982ce18ea3ecc697134900de07380368f87089410147af950a0802397c61d1bbd1a0634085e48e4b0014371471383e2059c28f470392ce0b7a37bc47313511b7e67b8d7d1a161d7c12c417382e62bc235cca3f1ef91ad6258838916d51a6617582e88d032ea433f467d9d263a9c30f8b668ccf3df41be8942830b061439246438b66165a26ac703068a135467b46298a660fda2edceaf0d49052669081491a3d00ee01d89348baf13146fe458b8b1615c413544f39e163c34234c46908e22d8a237c5bd12490f4e11c84d909ae2eea1e8c39f10fd0dee78c8eeb14423bfc1bf89c306f50ece70b83468607122407680ef0e3e120a179cf850a1a3e1a01dcb570aae00ea081c5db09360c0a01dcb57007625cc1b789490b7a06bc0d58bb915e500ee5ab810300760bcc4a483b3128a251c4cf88ef127e0dbc4a487cd16aa16f42ac82ef0db625cc1e883d3133e23a40b38bb10abe2a6410043d3873a08cc5d88a3487a3113403980af150a08043cf881d104a19b453484f2876708c45e38b8906de16f4177897315e6175c5ce864300420b2c2bf42f396ae040c01d84ef129216f4179893f128e251426d89490f9a1564477899f07661e7c572881d104a059c3368b8909b213b42de82ef11d229a41ce897300e62eaa1d9cbb114690bce118875509ae136427685bd05de25cc57981ff007e0ee405a83828207156408187d316ae00ec28885431542136c179419b954a066a179c23905b206bc0d583a28207040c49f42798b7a07fc1ce88bc820708e42ac8b5500762d5c3e685431542291c51a820d1292291413c84db0b7a040c4a3899f168d040e2eb855711e60c042aa836f16f61504081803110d600e433683c9103a0ef40bf84a104ce1d545588a0b04061cd4185827c84f3150c3e68aa11eea2d545238a4509b614447e085bd0472127c179841504f217d2179cd7d04f603544468cf7068a12cc4238dd71dc625cc5aa894906de3c844a38a35141e1a542958bb11bbe063426282f315c202b455284d10ac50bce753861f1d2635f413d80d50d7222341a284b3108e375c35e86c30d8a1b2c24a8f951a161d7c12c8aff1c320d1c46b8eb31d9220a4777838112121fe419d867d0c2a372457881ba807700ec49f40c99b56211a042c3b3076900ee5ab80c9047200ec0d781ab04a600540458b26807708e40648b570c523a9c30f8e931c1635f413d80d50d7222340648b5704722b9c04288bf0e0612cc4238dd70d7a0b4c36286cb1ec62d542a085431e4216f42aa854706de0bbc77b85591f2a0034103800f0022036c1c6803b14ba0b9c01c83d307920c2c1de87fb1422128425285a30536254c7718945092a175437082f30a8e15543fd85bd09ca160420b83d10a561a5c0d442f38cce1b8414086ab089e0bcc237846b16dd199e0c68e17068e235c7598ec910523bbc78186f713ca199c7ba870911c63c2c2388f0c8ccf0f442268597035202bc42c87ae8c53175c20e808b01ae19c22f5c21f03d9175e38f8bc704a5021611c804705de1c7405a85d7073a094c06b8085070618244a445d781b6190a2eac55f04c22a82288c5430dbe2a82064c93f019113a61908af6890f0f8c3974439846a056a064c97316ae0dbc2de80c9035e06ac1ce844d04a602aa13cc54315421dc45aa4253881a2ee2064c23916ae16f44b9836f05de2bcc06485f507120b7c077871f178e2ee2064cb5706de25cc2de80c915e613a4064823916ae16f47ba89730aaa151c1b782ef0a822dec12984150bea113416f88d3015603bc5ba871f0f85094e5aa85410a86187c7538e931c1633dc1a284b3108e35f413d80d5111a375c0c68e17068e235c7598ec9105213146ef82390b7a155c4b985550a8e0dbc17785591f2a3c845078947128a09e45218afb15421f2413086d504a616a420284570fb210e2129cee31262094c36085891205094e7b18b5516f6187c7498e0b1afa09ec06a86b9111a33dc1a284b3108e375c35e82d30d8a3a9c36586dd1b1e3bdc685875f16922bfc709833b0ff224247788f030dee1ad44f28a2112863df43898eeb1dfe094c7b185410b7a25cc30f836f1c1621643ec86670b1202bc4698699089e11a44a942539b92185452f867f138217947b385eb1ef21a047c786830bc6094c222835d0682121c31485d71f123e2c7c287f50d12282c2ea44e996aa08e47ba82ef1c163e547908a0f129209e42748f9504f225cc5e244e9978e2e7414c80a514023d8c30f8e931afa09ec06a86b9111a33dc1a284b3108e375c35e82d30d8a3a9c365818d1c2e0d1c46b8eb31d9220a436e8ddf1a16155c3af8b4915fe384c19d87f912123bc477b8f030dee1ad4510837f12863df43898afb098a16f46c7836f00e61d5405284050b1213a42278f850a211f0e2d1859e8bab248434344398872116c2e6cab104dd09e65078f211ec62d5430f8e931c1635f413d80d50d72223467b83450966211c6eb86bd05a61b1475386cb031a385c1a388d71d663b2441486dd1bbe08e42de85571b1e0dc44b982ef1f82173430f8e931c1635f413d80d50d72223467b83450966211c6eb86bd05a61b1475386cb0dba16f41b784e5179a) (q (ReplayFast.packedGroup 6 0x1e8e33689548eef1ddc3e740cf819e03340ff40df8b4e037a003c00716c916562628b430c2a165436f477385de09aa391c78f0a3d1c062d58afb130918ce11c844a80cb2db4032459585de18ca1bbc5ab15f616521a7c34f06ed1b8e2e08af28c6727b4319444b880a112a369c695134903de2de80f70745199e53c82048c2334843718d1e8307060c43e460781322d3a2fbc7a317c60f2a2d8cbe30b29166e1c489f68a2305b41b844239d922232210c4210846281c3814449882a1eea218c3bf07890f2e205844a86f7242477542e18346226a14dc5a7094e2862126ceb31d921b74378837a80cb019449a41018b52025c13740df8b46100a032c0df00ca011c2ac803b02020b8424e824c82030404032849d01be011c5ab8b27010a150c3e6867509b611ba126c0850f9a1442029c05303fd0406246803a81bf08e4032803b164e123424e8a5301be0e241de81ab035e0f1c1df8490813b16c42cd4065926a0934521855902022d5c3e685110a8e155401d82e115f624dc2df810304720a6c03284ef0ae60a2c39187f90da627d2032cb57049a290c2ac81010f9a144401d8afb126e0b8459383890f6215542a38103053608e42df87f905de2b9c30381ff140e1c8c2d18773061615ac174839700ca0274380429b85360a543b942e195f6156450786db128e25142248a89088628ac5118b0d137a2a143e685d5116e231447242af861617c2080c24d055e08e42ac8b57164e15542a3810107121ec417785bf15ce281c17087d3035e14440818239140e181c3d485a306161dca157c48d007509362fb824d172224ac5ab84ef17c6136c0818e931afa09ec06a800b19ee0d142f38b09108e375c35e86df1ba637b430886c50ebe342c01d861b1f2a2c9c1c485550a8e187c3e682390a2e0abc1e584db0f9a145c479823905de20042a385550712136427784d717c6040c50387f90e3e0efc2cc85a30ee60a54185829305d2019404e85450e010f2e6ef8aff068e235c36487231b9218545a18e9b111e1b7433383cb146e0ef44ef84308ccf3a9c08185550a8e0abc2ab8d8f0c3e13947c28f751d2618545a18e9b1d5e1a9457586f30cce1fe2495cb9116ae2c9c237472391e61f340d28abf10a228d2380c92b04e5199e08182af1ec613645f18fc11afa1c7c1df87230b323b8c2d18eeb0ee63c145ba8f190bfe0d6c33e87090d0a1c0478a86671f192e4e523885b0f121e6c572480190922afa3ddc5bd0b2517de5c8823902022c9c2378b56813f19ac47c809e85cb068c172424d97222e4c1268b2700762d5c27784db04721f3433a8801128a27bc47785f716321eea5c9cb9116ae2c9c237424d849a2e44593846f16ad09365ab84d7006e09340804b91891a00ea473c1ab0d8117de5538aab09b2135c5f184db0f9a251c5078037046a1c7c400820d11de267c51a873d0f3e231457285f714ce299447389ac86f73abc44686a51e060dea593c525164d2e3e1f183bc971303f41b1844e96fb2bac5be45d79b92374430985d696f73c1478c4b759b42088c6d14b699b92178459484c487fb28b437389fc86732ac41fe8338855b0ab415588948143028428d46d380ca1c7a218c90f051602bc21843b182b2054c1d846af8da61aba59bcbbf1b412c9e2fa848d00752b9e0d5822c94c7259c1f749b18f3e298a45acf85119a3e1a41ccb1710690fc66d088391b4504065ab8b5509ae136427584ef09b6151c2aa803b0ab20fc42b9858d0b0a2bec5938389140e1ea4080858509b2135c50387a906362d5426d88b5166e200456e8905145a1b3c51a87a5106e052c0a887871362081448c8ae682030bbc08183d30fa6259c28888290616040414d828b00ca09ba593c48d007520a6520893287e32d5c26b84d909d6136c2a385550ab220a42fa8a070f520bbc1e987d3035e2a841df85430b32168c1f8830a9053123401d4801862e00dc1d6871e8f6310843b141798026003c0bc414f829e050c40046c382a2218c3d843738d860dca169c2d306e51b1636186c4888b0b4c362435d888a0d721a7c445069d1b7641486dc95d720a4778488d90523bba199c3331119035606a888c868f38641a348479b5a211a563c5c916ad29ae1c48aea8487090c5934a13945a2b1a181cb9706051e1e54f8786845b08b45e34a058022284a270c4db09c1212e4be8a6a82071504081467790962812305c60b16a9033606686768a2f150c28b47f9835e2f02217c42f077900de0d780368cff1fe446745e58cfe179250fc9c10d0a3c52392c245124919ce04586728a6b348468f8725027d05261188d211a3e05240a38ab116d10e9e78183a68137023c29a40878136021a4c7ca1f131d1d9e0d1876691bf237c2f242b99d663b22157cdf31bea0ae41578772874f279478c83a693730a1c038828e91c737f45a145fd91c62bfa19cc3390a31055e0ab89b8867717f419d4b6f96aa2ab448d851e96d728b44fe4acd85de2b325b3c5490b5229ca36cc6d50db20802172c2ef04720b924dbc551136e154a59bcb0115da216442b8a348f7f1c243df4af7898e184a573cb0b135d19fe33d84c50cfd297e23284cc940717d4501492b83a624aa50ac3830775280e1228b108d5b1ab424049e1815e1d3a3f8c4b10fe112ce25988468d6b17d435a492592ce18ca376c6ed1469242674d85da9183) (ReplayFast.packedGroup 6 0x14da3dac8f30dce2422154cda31b4237cc6fa82a9114e177a191c7b516b105de0bb832295030d4c1dd49d5832e26b44ea8204938b2d5c2a584cf0c19116620283ed08b126de06a83330d66363c26a41b781b600f40db4975846213c247fc93f126a3a9c7498af891c317a458c45378a7a0e2c29b48d38d860802419c09717e90cae419832a91272d543ca8aaf0379223e18d88f9051d215605786b1051520e6449820287ef259c1fb45b18b621662082c10519ed208e1b784bd08b11c16177870489d3171c274480b82a205340b3871916a916ee2d985ba8d1f1a3c351834890032d5c1b7868c8c230dbc0eb4169807e02d20acc16902b218423d8c6cf145a12023d6c30511920b7a2e4c54918090cce1998da101aa09ec6be8baf1b4515365ab85c9163503ce36880f282af055c263430d87120c321aac3550a9906de00881b688432f6c2104799930e20e2360c85503751abe6008b548ce708fc5e243078d9a2eea14dc307053518fe42487b0897323c440043b182d20ec2247ca070919092626c8249119d122e2458592890b26445f9447d91c2223a216c22f0ce50f1626b86c086ef25d435741a592ea06921a5cacd09650aee12288d284bf007400c822683fb008c00f822683af171c22741b582fe07f441140c393221eb2019c3df00660f52050caa5177e02842fd404586962d5c3cc832f0912123c1228b57057616ac1e286a1127e24d44a280eb13de27a44f9848508fa252437582ef02062b9c2d48a0716aa065c4058b2d01860d3452186950a8a28d41308045127e10241228b57078a2d5452182bb0b4616ac2df8945128e25240b3825f0c162b8c0eb81bf150e2aac55381b506ee1554216831b061620dc44a8205083219b40d3442d872e0a3c057817f090218fc40f8add097106d60df81d716ae30441ea8c0709ea27143368a8102fe26dc0da88ff116d011613982990a320e0c022842d07bd1e6634a86c10f3110b628b83b686ef10b45ac434b891e12244f980ed13d22d541a58a0712ce2d5c116434b86960cbc1a889a504720dda2e2c5c502d514be19783510a5d304e2df8b5695bb08ec5638add0b25304645e836f07bd303e5818b0516c930362d38324981315645504b7f87ba2dfc1ef4799940e08cc51a478991c218da3bbc7990f121dda024c04903e1301e5ab8641174a13ea602c2ef165e29ca601c231156209c254ec55700b6100c54e4c018f2a2bf431d4bff87060ab45fec09504d9152611582ef0a912fee00b8011073a17042264bf9897e14c45bf83dc97ef032431784b294af295c27a4a5985e216a411c8a5897eb08e42d488fc92772d5c2df893a97e7219444040898112007c5384bf196ae0dbc43640898a32080c2788089121d0d861a6836097df22a411349c19e2e27021ffcaa50ac50fee507843e86730a5c14c833907f60ffc1014bed954a080c1c1836515452fae4bd8a3a8ee7059c3b9445d88ba0d8c41f4be9860229624b0c97b12c10bf617e827097cf0c0428c8a7102ca13c25efc0b311ed2f761a98b2083f707ec0fc83d497af0584156827097ab17044814403979e0f5a0a3c147080624025e9c5bd0e3e1672542cb55128e28d42af8a848883025403d8440849f14cc3d4824f14c5134e17b84d2943707fc20681b7836e286a3f1cdd1031a37b43f14a6385ee298a5e6c01f0032028c1f684528e531a7c507872896d71b3c5b5498191f21b3c33589808f37052c3cd4bc7896217f61b780728a9b0d143598d970192374c2a685fd098d274e05780ad0ac9001e4e9846913b6001a3ebc78f0fad055e2f0815691bf377c46f46458c8a1a84507852a978b00341c88bc3811e19125e0c383129d0b8e178822b05c5131e1a286b31b2e03241b884c70bae37242f084c5168521d629e8874977f006400d801d0bf5294e2df85968ef31de45ce8a52977723cc3bf4bb392fe25ec59d44138cfa1a0a1a5c41306952eae0558af2973b0f8c5ce4ab984ca133c5ab498f892a1bc2447cab9131d1ee634a89ba861b12741df888e855b0f8c1f482ac85630c343dc42ad85620ab25cec36307bd2d463fa8b51112d1db6690876d1a3d2e461b2820294e314645388202970b14642784a6191962982564c0f115912db602883d896d3142c2828b629593037427b42b5929a080a14fc29f11290ac615a82b10405068611e81a0899b2d5c2de8ac8826704cc266407d80fa3e12538c09114e116ee2dd8b6290e32d5c2de8870969f19b44ab4b3b846217042cb4b198b762cea584c66d00b61d22579c5bf02fa0a1a45dc5bf1175039606e80e50a61258e6e8896317192b362f3862f01912a163c6851e94f323c419f417996ae16f40bc4a53945615ea51bca250bf128ae02883e912ad2866258849093eb37f41a343a79326265c7868ee30de222341d346438b46190a3cdc79b0f121c624efcec90db91876594861d16d126f62a1851e924f26644cb8ae287330c04493434b87320d2a49bc24f01c61ea2495c3c7117923ee2fa82ef07a51c7602381ab0e39176e753861f0bb51ec647787cd11c9189e5158b1911f6189a360c3990f6108d617782350d812426335898086bb3a6c5c2434186ba0d02472c8c90e791cbe3558748867708c44af415796861cbc19d415582aa055a1becf1506f9226e18a8acc911f034c4fb47f9947a3aca3e7cf1706f9))) (q (q (ReplayFast.packedGroup 6 0x2fea1b8c34506e114de19789aa8a5b096c3d044ed95762e3206ec0dd01d2115a275cd970191085e10b872f0401139631e8b54885f283c36a87b88853052c0a6815110ce1dda1c2c023003a0e1219fc24505c10b2622b8451097e1dd215ec30b06322d8a15cc5f316ae14da0bccb570aae05e20b5ca350466103c0ff40d9929210d42174095905e192a035cdeb1c0101a653a8a7b16c9019e5ab85a900ce004c007824c80cf24fc4db800b067e33dc1a286b316ae17dc11c85bd093e135c4f68d0b0ebe02345fb8dd70d7a382c27685a9080a14b45aa8633126a3a4c2228f950bd2177416482bd05aa3d8c77b8f210da23dd47e08ea706de187c365816b00ce08e45ab84ed0bee16a42de849f0c660b5415e82c90bba17a426b89ed02d60dbc27384e5033e01a425f85a9080a2d5424f84db0da223e40358461012a253441f860280d7200c46684bf16aa1b4460289730cee26644cb89230c72182c0d4854300d501a6034824d01b210a2033cf85057213bc2a385571692374c59883b311ae3acc76486dd16fa2dc45c68aff0bae377c22d8ab10cee0a4c033824d01b2009c20c84bf18090ae67c289b7001633dc1a286b31a161d7c0468bf71bae1af47058e93088a3a9c30f86cb16ae0dbc2de8ef71e421b447ba8fc109ee067c25f82b909d63b2475988d707662cc46e9817d169113ae1a286b3011a2fdc79086dd16fa2dc45c68c050cee25242eb895704122d2215cc9b7001633dc1a286b31a1602345fb8dd70d7a382c74984451d4e187c365836f0b7a3bdc11c8fc11bbe27e40c6856b09d60ecc57f88d7171a0ae45b88b82833f0dbc2de8ac313c105ae5ab836f09b62d5420285bd0b521b441f183e9055a15fc0b5819f003e02545098602833f0fa45aa83830a1a02e405e827112ee1e5455785b682d70ab41f483e3179e2d5c0b584ef02ea30441018973012a25f43fd826e82d70f9c5ab836f09ee0f1c22b816b16ae24ac156821b033d180e1378677180917de5ab848d09db08e45cb85f689d72d5426784db1a1633dc36f8b490f6e2abc18a8af3154202bc40d88190e910cfe2d48b5701b6035c126c40517a507ae5568a2681cf23e419f402596ae009407380e30e3d009626d870716ae00c408d84bf1dee3d8c5aa82db05ae0b4416586e9057e2ebc2ac84ed17c213bc2758f951586009408d89ee804b3c845178ea70856155c47987cd0a2e18ac4a289471d26187c58f8fc10f761c7c3f9860300e6009431f899f0b0e07ac6e48b4b04992ebe08d8a2f175d114e038808108a52ebe08d8b570e0e0dbc25f85bd1586278258fc707023612fc3dd858d00e5278626c871f01b2272e01383d48f7f0f744a447bb89b6046c25f870716aa0b5c15f85bd099e136449f87cd06de2b0c38f80d9004e009444483dd0ab2145c21580b507050a1e104828688b712b422d8b228d2712c45ce45ff9b9213142ff45db889216f42c98a0f12fe27f22cac69309090e9e4e5879682371c1c5ab803119ee0d1435980d500163dd43dd8ef71ec62d5416d82d705a20b2c374811b16ae1eec37484d909ae281c600411b9f82133c26c84d71f2a27b450387cd1a163c843af88f3127e023441b8ea7165e24d45fb836f1d26375c30f86bd13c227e40c687bf0d8a1b2c08d85951b9206ec4288c048237377c2678b2f0b6216ac49a8e93127e3c847ca85bd1f823d8c5aa8307155e251c4a28af1163e302c2b58347092a235c6028a3b05720e9c08d45959d4e187c67b83450d6603540058d0b0ebe02345fb8dd70d7a063436286cb0dbe12e41a388d71d663b2436e8b7d0bb6165474d49e196ae133c49f89350c3e3a4c75388f3106e3c843e68f950b7a3f0431f8dc91816301442d8b930a2609323dfcf85112e139c3ab89e0849b33dc1a286b31a161d7c0468bf701aa37543f1800b0d7a1b1436584950de227947ba8b570f2e2ebc6be84b9068e235c7598ec9111a3c0c78c8a2112861efc1268f850fbe363c27284e704293056508897b13f916566ef859498173b8c5f58632980f25f45d84c05941e251c12d89fc956b170455a49e18b820a1c55a89e0965f25fc51d442b955e10aa2bbcb2f0aed11fe557847e870b0fb41a98384980325ec6004b4f89762d8a123c24703220e0c5a74c01941e27f2504ca0913f91eee16d82d1008a1eec5ab495d8b7a2572126cf75049a1efc74d87df04be055a3ddca3b12f625fc3dd4bf38b7a122a5edc32f0a3d2c6e4be8b46944f011c2a18b1a842b014410a820e816f02dc05d81ee9213150c29e8aa08e0f289c48446fd8e0e1bf42954b3f86ee28d258dcb3f16352f162df848a9777267c46047ff84c61ffa5d7cbbb0dbd2db61c1855716da20e25aec38306ca0f6a5a1c8f113652cb6011801f02ca08445cd489982ca2262540c3e315012c6e2a1804707692bd655588d1142e2bd431b4aa795822a9c5504b199d4e042c36542b99d4e042c15c4a2796ae136426b8a0709191d3e3ae8a270e9d18f631c8c0b0c792b763ca87fe959b150c1da467b8cf613145a14a5186a60ef225cc5d715fe12e46ef47978f822982214c02712ad036606c802b03fd0a8652882a108521e5a3f5c98716d5012e02587eb03d101ae01a81e907da00940ff806b00ce24b2031cb5d04050126016841900c60122484c48d008923d64298a34914f1a7c47a4537899e) (ReplayFast.packedGroup 6 0x876355885d0e3506ce35e81b2841f0ecc16941b3868e0b4a0bbc0531d2624d2029c053127d03360b686b28163377c262806a80a702c4029827b01aa06cc058805304f6035400581771b92375435e86c50fc6033436788af10b6217451a41b39bbe083c26286c51c0237ac6ea8dc90376214c4288a3482ef18fc058c05304f6035410e8e0b088a05dc1a5816d1a160c840d58a03073a10b44b3848d06d1014e4a48d7d01621acc06a800b0366014c1c08dd70d7a1b140c687e31b9221246be88c70dce2302107cddf0016131435f41778016375c35e40538366087418a800103460bdc12282e90bba17a40298d7d128e1b9c0bb405396ae06840be85570b7e2bcc45d851d137202bc19c8b6d097e083c5ab817d075a1c7c029420f8aca19b413a820f06ca08420d9c0b10d66035400582f71afa087470584450d7a375c1c0822b03460c5417380d716ae05f438f86d10a9d02c60d9816d1a160c8436781b302da342c17b8d7d043a091418383331b1e251c18e860102ee05b4685848d01610c1e36789471afa0c1c00581771bbe131435f86c51c0237ac6ea8dc915e225120bbcb43128902c6058817707390c8606883170cbd06ce10e81a30356363c199800b0e5606ac6be81b302da342c06882d90e4e127419089f68e4f232c47987270e791cae70584450d7a37546e484c50d7e377c0b68d0b073a10b40ff836916aa25a43fd472782da342c2468727041a21740ff841b01611c9e246816d1a160e74058885b146912ce4338a34843b0e3410e84b3043a1acc06a800b071a003470581b71b1e365c5fb8dd70d7a1b143f1818d0c7e3722259c4450d660354005800d0d7a375c2598381036d08761c6816d1a1621fa10dcbb5043608742794721815e09e22f0c71f0e59109e17784268b8717842e147039a421dbc68f4673802619ca30ec0970b5208f611e890c8b87187446f44f180f2080a05fc0bf09e1046e011811a867b170c19e45618b7a158237dcda11b46097c42087de864708043c583228dd3025c47e40538da2014a36fc555067914be3e38abe830314bc0c087508da32d5c1b58408805b0bbc0d581610059039e51680e68d9316a412646c783fe00fc50d468f90ca2d1a32cca23141119360008a188c97133c2f9862a8a8b0c042a2463d945221c231ac6db125118ae11c84588a5f1c9c39544d58eb62354453409b81c6026a25cc5590cda25ac1844459880a25721f6cea70c3e1b2a08dc01d06c61162058c0d1062e09145ea80ad0b8212f41b180b1023604ac10143d1839e079a1d5c16512e904ae097804f02550c262588308861b14bc5aa41d990d21c6a066c34b068a33dc0b68d0b019a034c18283d10bea18d40d5830c825b04b455b40e981d200ea066c0cd06de2d5a066c34b02da342c13d80cd0192365c6c7805b127e12f40ec83d7179e0f520ecc55716ad0336066848d0696368c0d68da1068a33dc37d870d0e421c5c0b68d0b0fb61f9c42183ab097a0fb44bf89fd14621d0c51284b900420d8c59b80ad0a2a26a432681d9039a2d9225ccda31b42210c0d687210e2e2e540dc8c0f16a90fb60b68d0b07da0d8c5ea43ed82da342c1d58227014612f4226836f16ad0eae2de8b56819b12341a5816d1a1609ec06688c909aa363c6cb80c9080a0eac2de8b56819b0d2c06643ab83fa097c1f6865917920d8c5e68226819b0d1467b816d1a1616a404b86fb060a129441980cd0756110600e8bdc819b08e441980d1094a03342d48097080a006409680a3088204241a8803d03fe08cc6028a4916ad0eae1a28cf7094a025c0b68d0b01a220cc1d543819b1e18bc27543478fc60eca16bc2ef0e050b462cc8be50b2d0b2e4c8868e857f216c57240b782ca02dc138400180022d5a15cc019004229ca0afc443060d055e5a4861482370294229828c806303741014027918a23445b2402582b613640ab4001823600c416d82d10e0e009c0ad800106de2d5408d84bf0ab2152c2a3855514862bd43e6842b070e2a9c4f189eb128e16f4221802506da2bec01d841b0b3e20d419784570b4e077c15f4031945e00940af85bd0e0e009c018836f023612fc0228387002e004400a803307aa0ae408985d6857f001c4d642b980220054315415f8b7a046c012836f09ea0824444894882b7005c00884d70745055e25f81ff145e00ae01589ca804f0b5c012822d0e0e00c467b83450d66035400582db05a2046c25f802502b616f42c983a11292057c6c78d9717ee375c35e82d708922fcc3e6893505723e5430f8e931d4e251c4a28f211dc63f047ba836f059627b41d18d0b004e1d7c5a48b9911120f746e984b90a8e15541f483e516620d1c36288ff0d963b2424a888d07022dc45a080310ebe0b6c168898519ee06ec1838dc91afa02742d3815716ea2d8a0afc36f0aae05e41ea80270745056e4a4802505ae056c503822c82b70094383836f16aa046c25f82d705a20afc31e85590a9624fc52187cd0a2e11fc2de8ac302be009c0ff817b02b5057e1ee86c102be2cd4495857500da01ec227463d8b7a0dbc08d84bf127e00cc012870706de13d408d84bf158600c408cc889004e0464104862b80ba0184079460b8066080a302c8f70c810be617c85dd0a8218120d0c4d90341180e4258a348bef1b1c364898b1d65175e0ff839d17150da625e80ad06d2)) (q (ReplayFast.packedGroup 6 0x9064b382410d8d20b63ef86131d4e24bc7494661937e2fb204ac66101290f861b78ae107060f84101464f8c9e1e12259c8690965156e3db8aaf0cea262a1c0c82d1062156a046c08d070113a61b784b109d121d61c58874936f142415e45779822145c2bb49918cc2195441b809517f12636417865515b9262e4a4892a8f8b2cac28987c48cbb1fcc4e145b39dee118c3e544a399ee342c3af84a2843316cc10c44618f3e13021f5c8b5112e0294230865d106d02563ac83eb012926262398b3c93070dbc01944ed9bbe33dc68580c909d925d60648de692d71de43fb428385020a0c22645c5857a17124b4cb5706de155c27b4823862a2ce234cc5bd0152208a276cde709d916d615e869916c516862d085b492c71c7c5e2495d89b6290c3598b56806b1a8401a49439afa03246e486688f4b28b43d24755803200843aa8ba116bd24ae1b7897307bd0e1e1b5838707b50e7e17781a303e10bf65ae8202829f155c02b839f061102de4c6814e80c70a5417e403580ee02dc01a806315bd1726206892a890f121c11585c8927319b4413492b80aa10623cdc0eb0f35243667b890c826b0c5c115801f004226fc5d281348e5b33dc396474386c6146a14ecdc90fe611b414e874290171fcc40549258e0e0bbc492492984b619e2486cd0b0ebe055a46fc9f509890abe11582ae91b71d743ad806891af1a544c448cb948617ba463cf891e163c343f989dd1169230634a8192901711b4113407f8b5216fc205807e846f13146ef8dc919ee08dc59446d59ed21b52334c72f101621cc12c45ef955e1edc55044df9eea1c421c0c429070112d6297818c80bf017c1de433d896a17bc19e42dd962619a2120c24105b91376132860305ee068c093831507de035c38f8b568687137426f85330685198e51786cf0cc522fe3708aa8916312f4056812a8b4b17742d2859889532524261438f871e12a2453c28911990bd617a82048bc73e542f1489f9ec61fb244dcb2b1e1a1f123ccca0d11b627fa38ac40706811c2e376889f14691bd677f861f0fd1023610c808c8d7b3d9c35e4359866a3c5c1ac43759e2a0dd2344c6891f151b5651f8f7e8d7f250c38546bd92863dfa35dcf051e351a6e78186f48c473c0c78d454f8d761afa005c00b0d7911fe7e0871488733f0434d44079f82188a1b3c36716ad031600a80c48807003c21c43ad945e100a1c2c84f0f310d1e202854e81871b54061434588360eb20a5c8f30709050e0a1814b146905460a88346845f08bc203425981920962144c8590511049e006812681930d1423f408d811a0322446c4950de51b465ab84d70da1222651689388c6b2d5c38f86d103fd181624b8a508a6b283c31a436784060d9c30244af8b7213cc3434133895e04ca287cf851f0e1fd4287853490e301a42a8429f853e0e0a301c60300020c541228b5704ca05e45d584d70d8d1f5650582908c0723c43ea8602880312c41c4840080fb01f43bb8b6490cf13640ae4865814a118449648639292255a10bc8f1042d214e2668382853b37d414e8df29093008c010810a9037170c5d14403897e100c44448119022206c55045b58b6a167a423c0690409206645f871e90172bdc397472b9b2e1caa3bccddf0ef11a3e5d6868e8fab21443ea88e48c031a94300479995fa1e623efc7f90f15184e74d86128ef32eb43bc47c7975a2bda33dcdd10cf5184e2f086128e472d54585897d04b6157c39147bb86de12f454e47b99c1600020c9c1b9032608123d0c97b15d91e6e20584970b351a066ef84c50d011e2e30f84228f1313144b147799bce1cbe2628ad08b673724397459d8c363bdc77f439b8a960e6a2a7c5b30b42167222ace9b0a9d016e336805a889f113c5ec845489f725fc4bd859285232d5c27b8be309f508de3af84a2810f038c11b8086826b04d414847779f0a29f47c345fd8b7a17f23bac4b10aae0c24105877887030d141c08d7c8b8f0dbc2e384bd15a50a6614c8bfc8c2b363c30a46138846184c4c58eae8edf1034369c71f1001101e055840717850c164c186d285bf0c1446382de87c3013c1f0475187ca12b41ef437184b614aa1a2c3450192211c54883708e872ca41138ba88e5f2bdc56884c48e5b342c3af83788e57032410c46938346226a232c3890d25084e108846508d6084a02dc05b103905be2d5816e8e4f16f41b7884c8e3716f445846dd945a2c22359c5bd093d0e6e1b784bd0735156e316826287370e6c2ad81fe8d1f377c262867b9bce27d20b6c16d0192211c54885108c2b03346cb8847070235f4288430d88fe2eb43178d7c83671aec0d9420f8016147435e818d041d0316008832f061a03144d285ab17a50236066808c8c273b2c44646019d962baa2fbcecb0db9179e51e85f68bc328f475a456191ae17da2a7c8d71d690cce1998dd48a5f0ccc6eb40d581aa375228ec0d51bad002e06a800a84b3096430944a384b2185223fc2591ba50d161a285e688530d14359416d82da179a1aac3550cf50eb600a85e0870b2144297432396c20c8a1a5c14b10150d1e431879a867315845ab42cb815a280215cc01f05710a2637082ca8097059c02541b7893a305209cc415165d04de521847e824f0e340db4125826e04e4093812505110c864c1868e85f3128c17c431d86c60e12183ca4d08510b4e5598a170f11) (ReplayFast.packedGroup 6 0x10242fa86cf127e17742f48bbd16ae0dbc266859b19ee3724007875f1a162d5c1b785391afa096426685bd09ea1834214808d0a3a1f8c6c786cf127e3a9c30f800b0c863d8c0888b570b7a22cc1424111980a24d405089491d26059c3a886c512ee1b2c088822516c62dd42634225801e2d5c1b7853911f21b3c49f8ea7091a3bdc7908ee30c3e3dd46028803126a20dc5c980a112923a4c102892102ce1d443fb8005131e25dc11287e913ca0acc26889f50fbd074670583b303660fb404387df05ba1fdc3f48eff0d7628840e88f6309a117262688e9306f5021e6e480868b3725fc2bc89731292247a204cb5706de102229dc17916ae155c1b78139073a082602b83ac83ef08240fb83ad173630140b380a08a7323c43cb885b10ba28d2268ceff09a21aec00d801f14420bcc278cb2b0d7e0f861f083a10e29134677f86bb14422cac38883650682101c1d084390fea2f443f644b78e121f2c1b28a21069e125659583a1080d11fe77f86bb14422cac26f8365069e101c1d08439116a19743f640958caa025219ec55506320cf2201c0170356100a22cc615019a1caa21ccf8f0bc50f867c6843887433e342f1439b9ed23de21c8cf670d150e3e74e85e0870b3e545d343659f2a11fa1a2cf950bd90d0e4ef869a861b17dc34d42dd892a1a6a15fc9df0de10aae4ef86f284f317dc37940c981922cc2138cbad166108d63528eec84330c6c1058938810f021c33441d389b2206203fc23100fd072e249838e82a3021c10c412197ca0d0a08ec5f30741046e51c82dc821b2acc3cc40c390b2030a051c0110689026e0a68150810f0234186400f801e2d5c0438949127e08c42df8869154a046a043c08716ae192c0074087810e028c04d838516a9026e0518087109e003c5ab85bd097a0dbc56780af01862d543fd40878146003c04d879b16ae103c5aa82bf130e24fc07b80871486217c13c8270810f021c3618a35041a0aaa043c2390b52103c126803705de08d40d5896713da0e4449b8087011e19cc08e810d070609ac09087bf03a6072c1b284f0857f08e439383e108b10aae01b89670469046e25e80ad0236158a138ca43130e1b6c57a87cd0cb22a9c4c5409b81462d5c00785890b0a103c04d827084f32bbc5868aec84e300dc57381fe849b0bbc0d488fd011e259a07bcac50c4d03ae2a183b881c7285c5558636815325144a388ef0db626ca051c00f0b522d5c01b85d304990286523879f057d02061568bff02ca09c2007cb5516ae02040078239006e136438f839d015102060718b57047202040078701006e02845218828814316f4241815b01ee10744b38233167e08d2007cb5516ae1c9c1f080e3010203ac0078017014206ac31f82348143028c07182390e02020417780370142005c0d58235096e1722075c93f097a2d5c07180a30f6e2abc08982390b7a13ec507872706de10340758207002215741cd8675148a291c2af86d9085e1cec4fe40eb96ae0dbc2de80f7073a290c075411396ae0dbc2de841507121dc4075c39509dd028e0718b57047216f427d8a0f0e4e0204177803701461a7c31f88e70189028e01b80e305de08e438080a316ae038c49f887505de16f427d8a0f06de12f407584150712040c2cd8bc71076167c27784930b4603a401d86210bf610fc155853a8147028400b81ab0b9208d2050c93f006e0bbc0718b570b7a13ec507872706de12f413c839d018a07fc20680a10146167c27789410d420d8419785a70a8e15542b187bd02ca11a4155827281c717d42468112815325bc07180a882272d545ab872707c225242f98113128a251c557893f0f6e13445ab836f0b7a05341198a470baa0e5429c855d0739134608985f5128a28d436c842f0e7630121f0c71f006d03160ff80c504a5044e4a48a0f0bea24fc5ab836f097a16f404081130d3e19dc1658b0b0db230144f5880f13522c9c52b8b9d07c1044e5ab80370d3224fc5ab8661006e0bbc39385e90bba08e41b784bd0b7a2b8436b856f08360e744b3816110ce2f5c024820308321344089811d07dd1b5e5ab8ad68d330dc4119839d15ad0dc64a38a0f146a1a541b8466196ae1c9c2fa82d90582172438f80368b931b6c04088ef129217243bf885b10ba28d22e4c93f006e2d5c3dd87cd010223bc3938239097a16f42e48233148e1e7c1ce80a10bfa14e406e8909104a29a42b145c98db624fc5ab8727141e0dbc25e85bd010230144f58947128a28d44cf80a70d2a02bc1b885d709a22b84433856280b705fc02d453996ae0dbc25e855909fe13bc52b8bcf11ee013c3df44ef96ae295c60844b796ae28cc22444618f6e23e441543bf88c208021d0c4cf10e902a60548699139a1912165cb0b12f21d9209aca0f1346218448a40a1806e094a040cb570b7e0c5c12280a1015a0b2c5c38539127e02b409a84bd0102184209acad70e4e12f41c185c90739028605085f50919028624680a1048a2c42050c0a1026a02845ab83a115ad04d65ab85bf04622a941b784bd0e4e02b455a817b0bae01543df83e9070604d2053c6d70f5d028624684b707122d5c4c685bf020608c43838037062e1c1449f86df014206ac5df8661077e151c2cd84931562243c50084ef014e0d84492498d891a17d22d6cda11b462dd42d6498b8f9a009c5a9492f91b22632434c0190269))))) (q (q (q (ReplayFast.packedGroup 6 0x342c6e4825905623d8c1778239058224fc753841b083a259c7908429011a1474064825d1dee3b8c30f8f750592283c007897f127e3a9c4fe8a25146233dc214875f1a16023428e8d7d019223e477180350c3e002c7ba87cd000224d45d882e91d2625244a38945146a1b142af8bbb04661e7c3658aa7118a23441ce807d0c321d844fa866d0432062410a42c99c160ecc4a181b307da1f7c16e89e5056502a66be825d1c16250c77b8dc90fe602a419f8d8e831306243a942c1858219dc4258a34858300d45ab800f0b7a0ac411c85b10b563d8c3b88f2119ee10a43af8d0b011a14746be80c904ba3bdc47c8ee30c3e002c7ba8dc9058202bc35388b3009620dc1b98897127e3a9c1f682c9042a3012164ce0b128620b416e89e508fe1c243f483650fee0d3c7498407155a246c1d087ab0f890b0667b8d7d001e1d7c6858dc904b200d45ab85bd06de0ac411c85b10b563d8c17784830ee2283c7908429011a1474064825d1dee3b8c30f800b1eea260475382c113d60ac400789811d4e372401a8f631e4233dc214875f1a16023428e8d7d0192097477b88f91dc6187c0058f75106e10cc40188970cca012c12d837307da085470589430fbe0b744f2847f0fd21fdc49a8e92858327f425f883f00e60b0450789fd144a28c44c08ea711f23b8c3e6893517622a9c7498947128a28d43628bbb0d962314468802700fa18644ed89f51352085437f887c8583382c1d9894303660fb43ef82dd13ca2e7c0548d8f0aae067c3294135840a246409a40a98852023428e8d7d01920ecc3ef8b37015211fa159cf211dee24d42e442159e4224d45c98e930a262be44c7821485632d5c1b7841509620e2401a846f09b2135c11c8a0714320a1416b86e2850b2d5c2de836f082a12c422680af001e26041c489f304e219b42b289ee84e30c2420c83a5007508564f28423096d04a61c784230f9628841bf8ba30fd23bfc4e18128813b068c367848d0d622d5c2ab80350342040c11c88fb05ca109c49f8883013a0c6c18f8a07112a1b741c341298d721c441b28129069d0826367817916ae0dbc2ab83a30412176a088c91913ae1ef201ac5f316aa17d424680348097096446f403596ae012c2de8bbd093e0444705863f00690446088821505de2ef4025895d16ae16a42ee85e9001e1d7c6858cf70102021c12e83791afa363c49f87b70bde07dc2ab81a3101a205c4a4806705ce08644ab41118222382c5de804b0c7e2d5c2de849f006904462fa804b126a3a4c790861f19ee10a4007875f1a16023428e81111b1e1cb41428a210b6609c4112428582220a1410a8dc8850b2d5c0258f631eea2cac6c78cf70852003c3af8d0b011a147400585f5126a3a4c222840508c63bdc47c86cf1e42187c3f183b30ac2115415f89e503a21c444e183651dfe0d0420383a11f0a3e1c37d87f514fe198c75387f7046a19f450785c31afa2a5c1f54271876603244398270844b1154112421590961fea088c2ef177a17d402589351d262d5c7b185bd093e16a40078f210c3e33dc214875f1a16023428e8f75042a372408887e316560ecc5108455044a16ca088c1a316ae155c67b8429001e1d7c685808d0a3a002c222804b1ec60dbc20284630b7a3bdc47c85f50d9e3c842ee85e9177a187c7ba8dc901021f8c1d9856108aa0afc4f2871106ca0d0420383a11f0a3e1c2dc87f50a16222c53f86631d4e1fdc300811104160ac425683d6844b18043fb893f1d4d08565ab804b0b7a2ef424f84d9081e18fc03386c7041a1fea0fbc8f1074d07be7ba846305563d8c1bf84f082a3279451084f080ef2cac1d0404b8be62d54025884b0ff5012e0258b550bea054449a8e93001e363c3968f63127e3a9c2468ef71e423b8c30f8cf708521d7c685808d0a3a002c7ba8dc90fc61b1436580351c16021c1d9807683a31ae43888365068204a6203889f087102a640d87e880ef1fdc3ef87e905ba2794268403581521f3416c82c116aa15b426d8a0f0d9e2ef403b8517128e25144cf8b1b146a2e4c0508167006a1dca03bcbbd058215b416c81a9001e23e45ab8b550b0217d4367893f091a17742f4836f0b7a25243a88c11097e30144018837172602841028167000a01dc4bb87c302ce04a4601415196aa054442587fa82a32d5c2ab804b1ec62d542b6858109b617d400786cf127e3a9c2468ef71e422ef41b785bd1dc6187c67b84290ebe342c046851d1eea37243f1815119ee10a4007875f1a16023428e8dc90fc62d5c2ab804b1ec62d542c085f50d9e24fc753848d1dee3c841b785bd1dc6187c0058f7511e20b6416685391afa2cb412c88df06e60fb449a8e9315f2108c16e89e5022207dc4b441519c1606cc1d986cb11f224d47498af908460b744f284d10fd21fdc0a8825d05de35f4557881112920b24515899100f60bcc44287090f960d945108495068104462ab8ef706de139c10a8b4d11ee1f2c25f8a21100620dc59588970e220f82025cb550096212c3fd404b801e17d420489351d26363c396893f1d4e123477b8f211dc6187c67b84290ebe342c046851d1eea37243f181d1081223e42fa8a0f0d9e12345de8b5706de16f416082d90f9a04442ac80a9128e25144cf8b1b146a157c2ea82330f3e028428b804b104a059c47481ef149e0e742ef894d0cb609ca088c2d90582) (q (ReplayFast.packedGroup 6 0x261c5078afb1666251c4a283070886235c51a40f3927e3d8c30f8027098a377c67b800f0ebe342c0468dc90f66382c56884290a3a06344fa8ea70ff203cc0ab8b29174618045aa89350cfa08d42468d8f1d26186c5bd800b06e6179c13c8afb145a283c4c38a4304623dd45ab835b01ee2d5c2df833b081e136453540f79dc6271c1d8868507e20df4595871101ee136426b858d091e0b5c05587f10c8903de1778103001e1b3c0138b57067a187c7538e0b098a08c45aa8dc90b7e377c3af8d0b1eea33dc0228ae70f52108418d830b0b3e20dc2d18897112a0e8404e8f890fda0dd419a855b1af903ce013848d071208c45ab85bf0ee9039e7ba8b570fda027c7c484af0d11027e3888439013d03265ab814f0da205e427440b7960e038a054c37d00ed01f611885bf08ee10444b1402d865e2a12013cb57004e192c007807d0d9e00b405486b10fd62c5c4a38a2d142e29044a288f90f62046c23d80b7054228d413089330f3e221c0e68b55154e207a054cb55005a02a42ca87fa81532d5c01382390b5200b420782ef015209345fa86c30d42121451a40a9804e24d42028b570b7a0dbc054883f097e22f406c40a980fa00b43678c00813f0e141a2834081370e6c21c8345069e0e147b1868880fb009c5ab85f5081e01f426c8a6a80fb17d4013862b16ad009e5aa8b57004e133c2f98874804f00b457d800f064225ec5ab80270afa163404d802d14862bec03e809e813712343678a0f12e628d41b7844d08ae02bc0888b9f11f21f2404d855110fa0812043cf7519ee10a4007875f1a16023428e800b1c161114365898f13ca1c246e487e307662be421187cb14422cac1d08345069e0e147c487ed13863bfc3f487f7010e0bbc1bc86531b1d027e01680270b0a23e404f87b70095027e01680270b0a163c2c68b5709ae1364503838906de12c450c82850f520a0a013c02d14862bec190897b16ae23e4054893f091a283c3fd8973147628d41b78949047229045188a2504661b0c3e48b59106a2a9c04d82ef02ce2c3c0138b570b7a25ec2c4858b09de10fc59340278192027c1ce802711d2145c01540278d9e106c20e896705ae009c290409f96ae16f441f811116ae16f4507800f0d9e20fc22684ef173e02bc2ac809e819307ec5cd40a9805a290c57d88290bea23e4016804516ae16f41b78415096211340578389148625ec0078a19127e13bc2ac85ef04e219b421989ee813f060c102409d868a0e141a7407d805a20a201ac55f00b900b60168b57006a133c43a402d805a00d45ab85bd0472112a016cb550d9e00b2030c1a10d8d01764cf83be805b00b42468415005a017400788f902aa1ac43a7803516ae283c4b787a50f62050c07b82390eb616c403085ab05a6271c599806904c61e743c8864709960274560846080bb1b3c02e406186ee157c2d885ab16662e4c1008931122e272445b87aa80bb003c01680e70cda00d4007802d091a027c4b7838916ae16f41b7841509620c241ee8065074a0c0c50c402d806a1b3c0168aaf0f6e23e4507804b047201744bf89fd1462289403086ab0e82251c2af8aa100fa00d4367802d141e23e43db804b00ba25fc4fe80610d56251c2af8aaf154215640fb8b5706de107411c815b004a0b5a03ec70105a600d43678a0f152e1edc5ab85bd11f208243c187fd02fe209c4178263088e24644ea4061806a23e4367802d0f6e012c507805d12fe27f411c80610f6e00d4367800f11f2136c104870100fa199439b842f0abd01f650789470ea61ff42af87591181018603e82cb00c101f667b8429001e1d7c685808d0a3a37243f1803511f21b3c01687b70096283c02e897f13fa289451884bf127e10745ab836f0472056c7b18f21152e2abc77b8ee31eea2a9c550855903ee0eb4705866d076606cc475875307da303c3ac82d3112e183c4c789e50e120d941a7840707422cac51087cb105a021c16b8379033e08246c740619096193c191405d806a1b3c016800f16ae16f41b788f90f6e012c11c8a0f155e1dc42d88aa7154216ac562805d015e22cc4fe80610cca1cc412d89bb0f1a2652030c2d3155e251c480825b103e1e340de85b714f6154a02ec2d30f6e2abc5508ac50ab22a9c0078a0f152e23e402e82d30f6e2abc5508ac5154e27ac2408433103e199412d878d037a16dc53d855080bb27f4512883f075a19b44a388eb0ea62d944ed89a90f7a1bf449886ff12321e343ff404b955e2d5c1b785bd001e0e2420a84b10ee2113455080af097210cc4f7402d8562283c160897f13fa12fc007893f083a106c5ab836f006a08e4025867716160b2c31f884b101e080416b803b040e067c1d6839d01e60824016806100b9012e5ab8035001e0dbc1588f6305de08e450782c112fe24fc75389fd097e3c8467b84290ebe342c046851d1afa032412e8ef71dc6187c0058f751b92062405786a7089e012c1b983ed015233dc214800f0ebe342c046851d1afa03240058dc90312012c1b982b1141e0b044bf893f07da27f43a086ab006a3d8c1778ea7144a28c420d841d12ce3bdc771861f1eea1f3429d8947128a28d45dd879f01422314468889d02ce01f44bb8841042902a670589430fbe0b744f2847f01521fa43e587f714423a4c595871106ca0d3c20383a1116a01ec239816e831333dc6be800f0ebe) (ReplayFast.packedGroup 6 0x14740c683b307da3a9c3fc878b05ba187c7908f751ec62794159402b941e012c34f86cf012a08c45ab802b155e1e144dd87e51542136c2ed82090e7100ae7718d7d00fe3bdc49f802719ee003c3af8d0b011a10a43dc820f0a3a06341d983ed1d4e13b43fc878b05ba03dc30f8f21012a3dd47b189e5056500965ab836f12fe10744fe84bf004a00ac081c801073903de118809516ae01fc20a85b1089213640ad85bf140e24fc1b7838909620cf441d84e914320454249849b01de06bc2da40ef8a8e0f9c1ef409d8d06026e4e087ed013610e434388c70139025649f8b5500fe012c360809501da25ec34f8b5706de12c437185bf082a20ec19e838912c2283c197852b078a11c44b382bb01de2d5c03f836f012a12c4371804b0d8203b44b0832f078a259c55782ef07a6044a077c06509de24ac0cf83e714aa2862076cb5706de12c437185bf082a20ec20782f908b629ac22f896709b21a3415d8620812b2d5403f86cf00961b0457e8a43126a2a9c34f897b1802283c5188a25128e251454f87a1010e14ac0e4809511aa1d6c394409595fa2d9445b88dd04ad021e5ab836f12f625cc37185bf081e101417c845b12ce20fc15d845f01b218841f385c4809708c4025893f1b922d545ab807f06de056c04384150892040c1c484b1067a2dcc26c86e3140e259c0e585b513e6151c1f3892a810f0bbc30f80271bbe33dc007875f1a1602343d984290a3a063426289f500160dcc1f68ea700fe2d5c2df844b1dc63d8c77b8f751e42021c0008767126a055c74988e3044a0b7404a4087811a1ecc70582e115a2055c3ef8b2905ba2e8c09489e50fd2021c78540c99e4202564f282b2810f3c344ee847e809724fc5ab80270b7e01fc0078231010e03b47718ef71bbe33dc3af8d0b011a37243d984290a3a063426289f500160dcc1f6861f1d4e03240ab88e30ff2108c16e897b082a0dbc258844d015e363c5e3883b0d9e0e247b18b5514863dd449a8aa7141e3a4c5cf87f7166e22d43f48eff0c460d6c384809516aa2d5c03f80870b7e10544bd8bc71486156c0258382812b35f42ff867d0d061f3c59583a1013a3e243f6837506b215a470588f315ea1934138866d0aca2de43a94087804e377c67b800f0ebe342c0468dc90f6610a428e818d098a27d45aa89351d2601fc49f8ea715f2187c005837307da290c55386cf1e4208c477b8f7516ae0bbc4bd8afb141e30044a48973146228944a3894501de3b8c21182dd01ee2d5c03f8b55148624fc49a86cf129225ec4b980ef1dc625144a3836f0dc63004507861f1d263a9c79082311dee16fc55785ef0ab62a5c0af839507d2025444288971ec6021c08c819f0f0503de6be84a311c61fdc3f48eff0c4628841bf80f300022bd42598a890ece262c0e48d8f0ad21ddc29587bd13861c2434e89190d72026c1f886870bfe104a079c07f1dee009c6ef8cf7001e1d7c685808d1b921ecc214851d031a13144fa800b06e60fb430f8e931d4e2be421182dd0946238c3fb87e91dfe188c510837f1eea382c17082371b1e19f434189c10d721c4404d8687101609da077c5bf080a15242bb404b96ae009c2df807f16aa08c42b5831b009503b64af840f09b229aa03fc07f16a902a618d88f30f510206214808d0a3a06346ef825d12ea1a3c15489f480ff01fc0778b57091a020403f80a912de2c2c507880f0d3e16fc12280ed078a17d43d4831b16ae16fc12280ed0bea269c0078a2d082a0ea445c87f1086602ac336896703a503be0d2814b146903b62fa848901de03b438f859281530204122848d16ae17d42078bc509b229aa04fc8d90cad0206521807f15fa003c23c86cf145a261c054807f001e1b3c5ab8027091a1b0449a808102aa1e9404f40a98d3e283c51a89a70762215c05487a10eb226d40c040a9930e2bf44a389450f0e0ebc1028919135d027e013807f0d822d5c246840f0bea290c57e809f09b229aa04fc2f9081e125c205833d0bea09141c485bf0b42027c1858895077a0cbc2008a6b0586233c49e8162813f0e243d480ed140e259c0bd88cf02ba070c4dc81e303c22f02047c7ed1f12027a040c2f9081e125c205833d0bea09141c485bf06361ea407680ef140e259c38f817b119e070c2d0888f1372078c0f0829f076d01fe03f848d0be901fe49f80271bbe33dc007875f1a1602346e487b3085214740c684c513ea002c1b983ed046201fc5ab85bf091a0f2c30d8ee31d4e0204383876702ae238c3ef888d1b1e0cf408183890c3e3d8c36688f302aa2d547ba8a0f12de24d45a88e930fee1fa420a877116e628645bd877d09260d6c59985ad0e12092c1b2834f080e0e84595837d0d0a19f42ff8d7d0ab60fa41f383e3057a15ea040c0810bea1232040c93f004e08c403f8b570b7e12341e5861b1dc63d8c67b8429001e1d7c685808d0a3a06340058ddf1b921ecc26289f506e6382c56885e716aa3dd4753861f0fbe2234349815716522e8c3f48b7b06b60bbc11885bf0796186c7718f630d9e0c0c507896f0f52109c18d81ab035e0554210843116a21df426d870916660d943ee834f0cfa101c34280a880ff12342fa8b5501e612341c4800f11e61b340aa8b57126a03dc38382ef067a040c118840b092e16a40408491090e1814255853f16ce2ac4601826d03aa023c01c807e81ef))) (q (q (ReplayFast.packedGroup 6 0x1f245ab85bf0d9e003c51a8c0110ee030a013c5550095009603f80070f9a002c00789350d9e021c600400f8bea03b2005c0070f9a091470587d316ae16fc771800b00562d54771807f1dee009c67b800f0ebe342c0468429000e1f34705820f0a3a06341d987b71afa13b42f380250f921f4449f8ea70fbe0b7430f8f21001614b474987f70fd23bfc3118a2106fe3dd47b184d0805737245aa84c5005624fc07b402b882a17d447d8592804b002c00387cd048a1f4c5ab85bf082a17d447d85928017001c3e887c9115a3b8c3e682450f6e35f403f8b570b7e002c00387d10f9222b43db807f16ae16fc34f8b01004a2d54003807f082a2d5c2df836f0962113405782cb01860982012c93f17d6283c4a48a35100a26a41b780c3007602bc29888b3167a1634239885280172d541778afb00163c8449a893f17d6283c4a480f3097e28d42c4858506de13bc182832f00c9002e00387cd0fa62d5c2fa88fb084e0112003c025046201fc5ab800700c2101404f85a9126a0dbc22d800b1afa17a42ee854905de00ac4a48bff045e1b2401f894f0a7e0794601400b96ae01fc0308405000e009c00782311ec603247908463004a24fc7538ddf19ee1d7c685808d013e37243d984290a3a063426289f5126a3a4c57c8ef700160dcc1f6861f057e27941b7845b0b7e127c7ba84a311c608943fb85b31442074459589c30e223bfc1b28235068219f420382370742382c7c28f87059a17a42ee84e70be22da2064c0250be9027e5ab8061000e08c45aa80250bea24fc36785dd0bd23d8c2df869f141e02046be847d013e2a5c4dd875d0eb6044c24f40819d4e187c67b8429001e1d7c685808d0a3a009c0c6800b126a3a4c36286cb141e2d5c03f85bf080a21941b7845b015200ac3678f2108c63bdc6ef8f7501022be415f89e5019208943fb85b309a2288411a81ef0cfa22d44a9875706160bac3188e0b07de17940d18d8e819309746ef808d0ef20d5470586031b1d01860038025004e003c118807f1dee2d5c67b84290ebe342c046851d031a377c0058f751dc603646e48b55098a1ecc4fa837300c200942fa4061926a24fc7498ea707da2be430f842305ba03dc70587b9059a3d8c06488e3121a1b445d5806081ef01fc77b80271bbe33dc007875f1a1602343d984290a3a06344fa800b06e60fb475389351d262be430f842305ba3c847ba8ad10fee1fa477f862314420dfc7b182b281b32d5401285f50d9e283c34f800705960364317847d013e193c4dd8a970eba1d6c07b8e0b02263b8c007893f0c3e3a9c49a8e9319ee10a43af8d0b011a1474013818d07662be42118265022a363c08841159dc601fc77b800f127e3a9c30f8cf708521d7c685808d0a3a009c0c6800b126a3a4c36286cb05ba3c847ba87f70fd23bfc3118a2106fe3d8c15940d996160094507893f0d3e01fc5ab8d7d022a16044bf89731352203c5938949099a24ac06c8382822b3b8c03f8ef7004a003c2fa86cf141e24fc753861f19ee10a43af8d0b011a1474013818d001624d474986c50d96020457c842305ba2d5c1b78f21000e08c46ef8f751ec6279415984ed1c16180c46482cd1b1e1d144fc8b3706a9044e3ca8aaf1616136c2f788930b6e2b1442341118e5a1de207bc8f315e21cfa06cc0a508e6184205bc9350b122d5c1b785bf0a920e0c5f580d9107d001e00380250b1201fc2fa893f004e2d5c1b7845b0bba08c42df897b17d624d44a4897308ba20fc077845f01b20af41f4857e81532dd4113809584fa0c72003c0250b0a162403f8b570b7e25ec5aa8a4315f624fc553894906de25cc277845701de156409183950bde2aac59385f50bba0cbc5f587bd1462001a025c31911c100ae0008066804b2d5c03f836f009603dc3678095046216fc50780250916101424c843b086e10f45aa84d9107e24b44fe80ab132e258c2068207007e1c8c5568acc804b2d5407b8a0f00961a7c5ab836f0d9e08c404a815b0b7e2c2c012802b0ab22b045628113001e02a45858a0f0d3e1b3c4bf841d13fa259c1d687ad0cda02dc39481850326207c3c988a310de044416b41138b26044c26d8893155e1e5404f82d313762a5c31d88db0409044e49f8cf70852003c3af8d0b011a1474013818d0016012c6be808106e60fb41188025015203dc1658b5700fe0dbc75386cf012a16fc2c9811311ca21445788c05040e12fc371871e8227009c67b800f1a161d7c6be80811dc601fc30f8ef71c1613b43fc878b05ba3dd4007807f1ec63b8c013875f09da3c844f282b28223214447a402b846200940548a0f00961a7c367809516ae00ac557878513761f9455084db0bb608245ad402b801e08c401280a9009603dc1658b0b1dc6283c34f8b5706de1b3c04a815b1afa00ac4bf841d101e27f44b38065075a1eb433681850326069c3018240805708c4054804b0056382c29a88e502e500ae013800f046202545ab85bf1ec603dc03f8ef7127e33dc214875f1a16023428e818d0016012c040837307da187c753859309b62a845568e9315f2108c16e8f7509da0322012c04b16163b8c07b8a0f0d3e24fc367809504622d5c2df84d50056156456280250b26136c0888d7d155e1e5416989bb112618ec3ae88708223003c01387b90ebe13b403f8ef7004e33dc007875f1a16023421487b9041e) (ReplayFast.packedGroup 6 0x382c68586151b1e044425a83b315f2108c16e89e5021a35f4288802514423dd459584df16ae009c5218afd128a16f411c897b008e0bdc08c87d30f921da413085910dca177414488bf116a2cdc05783a10ef222cc1a287f713fa0d043f483851dfe3e243f689c31e1a086c4cd87128233020c5ab836f00562d5452185bd022208e449f894901b224d46048751010a0cbc4b0408596ae009c1b78047114a0eec48383b507c60e0c2a08175054626dc1484083891a00ac5aa8a4316ae2bf42de8239081e1014041886512ce021406d853302d61c7c49d88a70cfd02165ab840f0056251c4a2848d16aa020c4b3836f080a116c2de886505f212940138239008e036453183f70616161404285d5117e02bc39983cf086a2682089c0bd03cd02765ab840f0106259c20285bd10ca009c1b782f9094a011c17b854303d60f0405a83530c4a080c04e890b079a2c8a086c0d900562d5449a8afd14862d5c3db893f155e1e542f7889312ca2a9c3578c09128e2b141978949128a08e454f85bd02221e840e3811900562d545218aaf0d5e03643db8947128a2a7c57e87a1038e04345ab85bd047217bc5628aa712ca224c3ca8a2d120a1c643c3817f100e204c40a81130f4e1d2c37589e70d5226d42e58855040a0c2c18c82fb084a0944324811b030e2b742a081db16d20b7c2c287ee82372524197894b12da182208cc54d06de009c0518b1d0ea2176408c84a70236035c06d86d30a65046e54f8b570236161417683f716d208343c38a8282371e0c27f817f0a16141438c82bd041a298a08cc04705ee028c48383b50a8207940ed82490c5214cc2c283ef09fe142c15e41138b5e0bd2088c84b0ff503b619787d881b32d5c08e40259dee1f2c31187f308da3bfc1138024819305d45c840a982ea1f52015c02b128e251457881ba813b0e343b7408192de0ff2033ca47085500ae246802a807f256c51686cf16d625c438786ac8057382c01f84dd1b1e00ac5ab85c71a16020430a818d076603341078405013a009c20785c110ca187c7b180671eea032412285a50106118c77b8f2114c602a4185895301b200ac033808316ae103c531830b12ce011c202809d004e0dbc2e0886516aa09142d284a501921e5455780ed0ab2021426d84d90e3e24d420680391502080c0ba8b450b6d03b61858245080a17042d285ef129224d426d8347057a225429f894e81b335f428887790bce24fc75387f9057e279438483650682101c1d08b2b144216cc30087f7126a3a4a042c55916ae0dbc27f8a570d1a09f4101840d03fe01344aa403f96aa212c3fd402b891a382c07684dd1b1e03245aa80d91a16020430a818d076603341078ef702323b8c790893f1d4e0fb430f802b1afa14443bc825f0fce1bec4428935131e3a4c57c84230f9628841bf8f751ec600fa015c4dd1c1603240768b550232036449f861f1a16033430a820f1b1e02040c683b307da3a9c0238ef716163b8c790862f126a1de45ab8f751d260dbc57c842305ba02147b189e500560de4507869f0d9e04445238113180a035c06d810505aa27ac4a4880f018a0ed40f28248822713743db86cf0d3e283c08680471616136c5238c05097e28c43718949151e0dc44f5880f0372028c1c0896714c6132418d817f1042100c3d14111819213743db8b55155e03b406c8d0b1b1e18547058b571eea24fc30f8ee3010206341d98ea7126a3a4c57c8423010a17747b18ef7019a083c1f682dd1e422794497802706de1e542e08b0b0bde25942db8c0912921d4407c8f8509fe0a44384858102ea0d94608834112e6101c4c9889b074103e617b8b69033a0c2c14a8221028100ae77b8f211a42347c28781450ed61c24442802a810b137470580c901da2d5408c8b5706de342c30a862f0ef224d408680470b822c2c1228d8f02b6046c07c8379141e044406b80db020a0b0c299871f02521a3427d81e5101e0212088c24502b6044207ccb5706de09146908d1f02b21db4381876b022603cc45081ab10ce092453b868d01f204fc0f280f101090466246811882530924314411b92b206ac12741199ec6382c26e80c901da2d5406c8d0b019a18541078d8f010206341d985e71dee3b8c790893f1d4e187c3ef82dd13ca3dd415940d981a217041228317015a2e1c25e80f7051a04ac20e80d8822b0c5c458411185ae03ee20e866e81ef034418b836914c503ce1d1815b035e18a2015c7cb005503b65aa884b0ff501e602183e9009e04bc03c88f90655036607082b4819304745ab40c39dc6184c05b82dd02a102de77186130fee3b8c37a8622813f03ec305409d86de116a04acb7b0b3a1aea046c22b1439021e4cf89290401020622c852e80ff283c4b789fc80c31f1c397404b8cfa0272022cea71dee3a4c2628ddf15a20d7477b89c313820a74209400b8d9e23e441b8877001500ae510802a807f1afc015cb2b06ca0e842038340804b25ac3f4400f84f22af4186400b8eb221f2003c0070be62d5c2678874800f2d5c2df807f000e1f343e982450016101417c800f00ce00942f4802b000e00942f485f50016003c7b18b550f6e0be46be8081127d00ae2d482ef093e08bc1f98bd309b20c2c1b7840d0072116c04a8b66804b2d5c005800f0b7e18ca007c00b048a003c2d48299004a17d405b400f800e1f34005807f080a)) (q (ReplayFast.packedGroup 6 0x8e401282ef16ea1f6c3f38a0f0d2a1b644fe84bf007e103c00b83af06e100fe0248113128e00941d7803f06e200dc09f404986de16f406e83710a2a012425084a7020e05042d585a3037218845ce8b948283252449f8239004a0bbc6d18da1045207f412f806d13f620e42aa8ab0809301245078da31b4220f442181411462303a0a1c62f134a06e41978b9500ca2e720a0c9a503720cbc5c78b9481bb07f412f8097094a16a4080840501ba2c8209fc61d03fd005e00b801104a60e741a685fd044d04f6351869103221d4c4f1877a82671c7c11c8b751b463684114897b12fe25bc1b0822717a6190c2fe85a7025504c608e8b5681bb0374229822680df001c5ab813d00de0af41cb412f96c62a6c1fc8132825b1bac37383ee825712b45a7412991da0f0a08dc025124e296208cc85f106902d62a180b481f33e1445a815301f1044e35a800682231ad400340bb898a377c6e480cd01aa02c405d410d82fe209a081c09100e209ba076c543155a02d655780470169034e749861f00a61b2a05fc27f07e501c6038887a80d703543f1806b17de13aa05dc16d0cf501ce50581f1012613da02ec0d3025901264e789d107e100c649a8b57017e152c4a2894900ba001c02380ed15b22c5c2ab893f0ab20094180807315aa2b6c60f8ac700622d5c05f855711f225242a58b17127e001c02e80ed0ab22b5456d8a11094a00ec19783a5083219b41828102806300c43508485146a09843cf8c090a2e0d2c26481ed0bd61892018c2391292152c05a803b065e150c28b8ae30fa625dc1358273009215d405d8030816b0edc1c18165016a0f441394103928a26c451a40ed96ae02fc2a585570ab2001c02e830100e62b5456c8adb162e307c25f84b1079a0f1c49a8047128a040c50881b7094a1b8437282610f3e00ec28b834b09920cbc0764103808e251c1db854316aa17543708a0f13f903b60f381970bbd02fe4a4805d00e62b1c0768103000e009411c830116ae0dbc49f883914ae02fc26b857312ce06a2081cb5706de00cc49f40ed95b625ca05fc23f000e022c52b857311f902e65ab855d173a158c38f8a5680bb2b645aa80b900ba15642f7405d80ba16342668073070610543db810281732b1c5ab836f00ba163443680730b120e0c1c5863d02fe107420d81c10a96001c11c80b9158e2d5c1b7805d0b1a21b403983830a9610543e08102817329744ac8179063609d43db8a93103902ce05c80be80bb017431e89c5016601cc1c18b57099e152c3db80ed020501763db8007004a0bc411c807316ae0dbc56c8adb183e2b1c5aa8aaf181201741c18a570ae623f435086c3110228d202ec947128a24fc4a48b5516ae001c3db805d01da08e44ab81030b0a136426b8a5d005207fc10688d282072d5c1b78949128a2d54557807315aa2b6456d8c1f158e190427a817f098228d43728679090a0cb4466899d0c7101e606b840c80bb1f044a48b55000e0094178823916ae2c5c1b78ad915b62b1c03c85cf026e25144a3855900ba2b6456d80ed00f22c545878c1f097e23c419486e7118627f455383c280bb113460884ef015e15cc47e86a103b2017203cc0ed00e62d5c58b836f15b62c545878c1f158e152c31e84cf099a05fc1c18ab911de01e425f83290dce09d44618827106217e203ccb5706de001c2268c1106ce02bc03c87b481db1ad4003407380e6001c1784073800e00945ab8b1706de2b6c563823901da25cc03940ed8aea01ec0368973089d0366193835e818b22345bd89e514421c2459583650742101c1a040b79dee02da04ec30f0261009635a8024810b2d5452586b68057240c1b485890e49009601586c1004a2d5c246872701ed00965ab802b0472009426b84d90a66161426b858d07ee022c3384025810a128450884a716aa00ac49a810d02221234012809d1516150c5ab836f14862bf44a38945153e1e842de8239129225ec17b80c5014a040c293817f072626e43a38547054e0af2062ca9f008e2d5457e8b5701060e0c304832f134a065c34b87d70e32194446682b6810b2d540158935021a1234012809d03d60cbc4b0408396ae05d4489811304cd0096246802b16aa2d5c57e8947128a16f449f894912f6043406c8083004a2844076808501ae1bac06d81b70e3e0312042c02b01b22d5457e810d12f6251c4a2848d0106009450880ed0942129c5ab802706de290c2de82390232029408187c9010904660128b57004e00ac4a285bd05ee036408c87d30f9209842c886e5117e21dc0db4119894228442538b5706de2d5452189450b7a08e44a4897b1812021451a86e5117e06dc19680af11660e0c2c684cc818b12fc0624103928a25ec51a86e50d2e06dc4c48a6c81db156401d80ed0ba903165ab836f020613ba042cb5706de2d5457e878f0a4e18ec0bf8393052216141768b68804b2d5c246802b0b7a25ec01280d701b61c7c08c802501ae2d5c06d871f010600ac4a2897b010a098434b8a0f15ce0312042c02501ae2d5c06d871f06de00ac5aa8a430b7a044411c893f1292036449a8c090ea20ce4306808502fe0cbc29384e5114e28d208cc0a515ce25cc2eb402581062d5c1b7802b16aa2bf42de897b0d3e00940528a3b141e1bdc59e402596aa3d8c79080831dc6187c0158177127e3a9c365848d1dee036426e89351d26) (ReplayFast.packedGroup 6 0x27a404c80b4805724d4015404596ae16fc003804700f60c04009816703ce22441db862514b615cc041402b8226123430f8017000e01ec04281131e420024180801302ce08ec0248891098a377c7498053008e35f403c8ee31ec6372477b802b1a1602ec0b685610f66012c49f87b911fe3a9c56884230fee02dc16e87e906b6288477f80450c3e3a9c7498ddf1afa05b43d984c515a21fdc3f48eff0012001c023801d07c611b417989c30d7e03ec35e868707421a0c1a2867d06821a041c285111f12363c3f6839f03f212a47b9404580de363c2888681008a19f43418062809712cc49f8f6302263c8477b8e93002e001c0298d7d00f6012411d802b1a1602ec2b080791dc6187c7538af908460b744f28dc91bbe05b43d9808b00121314180801302ce2d5457d897b1c16012c5688d8f0fee02dc28887e914421a040228eff0d7a19f426f8683011e06ac0d78967073a10345ab8f75140a026c1fd858a811f3d8c35e8007008e0c040f4865f0a820c6418580e6810b177414d406396aa3d8c35e84df02263c840098167002e01ec7ba809b0bd215c403180e680df08441cf402b8b82001c045830101a20c5c05681150e8600aa024cb5514862bec046401396aa004c5218afb0119004e0378543000e2d545218afb16de011c047807b0462004c4bd8949128e251430b83b708860fa41f283e70092304c28c85a70b460af428d828f015e05fc57280a680df2d54042897b15f6290c28f832f00ca16dc0038b6f008e023c03d82f10462004c4a4800118260ef445283b5120e0f8c02485410a3215cc2d180c900de2ada042c08f0226005c5aa8a4315f625ec5578137010a16dc4a381c508862a240e381dd0dce22bc37380f51186038a064cb570a1a1fbc0648640811f035c5ab808e81af252403d8b5514862bec5b780d7000e011c00980eb000e011c1de8907076a0f940248541026503ae1db832f1379035e00383e507ce01242b885a70261023e00380db01ae1c7c5aa86eb0b7e044c03d82310026290c57d8b6f12f6011c5738533081a106c502836b065e147c2a183b707d20f941f380490b4e168c15e856b1426283c4fe401381d6001c24e8b57091a004a007c61f1d4e3a4c6e480cd01aa02c41d98af9084613146ef816d0f662b443fb87e9012a2884595800701a6003c4f28009062a0c641858d8f12a61444022808e80970c54269401396aa290c57d8b6f0026252449f808d1eea001c24e897b14763d8c003849d1e42187c03c8ee31d4e3a4c705807b1b92342c06680d501620ecc57c842301a63bdc16e89e5004e0dbc04581050b7e13146ef82f10472129c2508a1116aa2bec4bd84bf01de2ac441186150f662b4405b8a211656137c02586a101fe0264295832f01460b5c5318589061611a441f404b80f23b8c30f8ea71d2601ec2628dc90c2a1ecc56887f70fd23bfc7b18b55002e001c0a4826f02ae15c4594804a820b001c03d82f10472127425384a112f604140838a3b097e0dbc01380ef156209bc099c5710263168c15e83f4808b187c7538e93098a2b443fb87e91b921a04022867d0c36287a075cb5515f601ec003801305c6162421685710bd20c5c068893f12920bc411c84a7094228444bd804914c62d5c502836b065e2a8c04c85470b9902360188a410f41004e3738b5515f625ec00b8947128a2a245088a43000e12744fe81df097e004c2218c13127e252403d82f10472129c5bb84a1144a2d5c1b78027115e03bc558882301d61f345ab8239003e15ac0ba830b011903ae07583e307d2284c2ba8a7081d71f341b789fd03be12fc5aa80eb08320cb40e3866d0ab20e5456581ad116d03ae5b786510b6e0cbc075408d9422001c24e89fd144a12fc03d82f10472129c2508b5706de009c4578aa701de2ac454d808d04aa168c16380f504de06a404c8383065e01941964079800e2d545218afb00f629640b38b6f094a08e418080970b520ae4098800700f616a404b823d00f2103405586728263226405a8bda82572abc5218c0910c50466206896712a9040e00c801d0ac503ee35f86d507220e847c48345070a0d02071c1f3146d005e00b8b56809308c41f483e3009103761c189568117035c07d407b804a001a036c18f13ce064200bc113002e25ec51d4017945a28bc25f80070716005c2de836f0a9600941788239099e01b45f88575020620e2036cb57138a18f400b85bd06de2f7a024c51906020eac53840178a96260a00ac019003e0084538401395f600c408c4009800e2d54004800d0026005404582428013044c4a48935002e002400b8935129208e401282ef16ea368c6d0822912fe25bc4f889eb009208cc01b81ff02662d5a024c06d009200fc2fe8b5680db2dd46d18da10452089c2ef83630eae120405785c108a2113423589110a8204aa004c48d0226283c0988a470f9224fc31782ef16ea368c6d0883d0452210c0fe8973001225cc5078da31b4220f442187db0fce16ac2d481430d3a1c5c37c820501c6276448c85d113aa28c45b24009801208e4012806d00f6113c1b78b568013089c2ef8383173a1a740328c09065e0d4c555800913550126036807b125a16f45ab403f8b4e168c09540098f92011c3168009158a242430b86090942129c54d80f10b76105c558401796ae044c4a3825b146a251449a8949127e)))) (q (q (ReplayFast.packedGroup 6 0x27940328047019e0edc1bb855f1211019677b87cb14421afc04783a11eea2caa02bc4bd1a1605b42588f211d263a9c03d84c51b92377c05d87b315f2108c7ba80570145016e13a824707e21f1c4fa8af9084622341798f751ec6028c4f287e901721fdc59588e314422ea43e58ddf14f23bda01dc3df07ba1564336803b0cda24d41b185c107c625bc5aa806501e2016a01dc03b06c61704056890300ce113a01dc8f3034e021c05789d30ea6060c4f589e3040a00ec0cc81950a6d021e22780e100cf25fc074405b8ab21f3402388f3019e20741db817f0a2e136c13340578fd21fdc02ac8e300122ea2020c03f06c60f8c4a2894712922fe45bf8041097a12ec5aa83630b820084336805713a601544cf821711e208cc5238b09073a21e4422808515ca084c0b38b9a80ab08c410582868083130c5ab403f86c6020c49a83e3129203243e0806716aa2abc01f87c106c617041f1823109b62a3c5ab82650082168c2d38055097a2a8c05683dd01de155406f80d916c62ac418988ab00b60a4a02acb57128e157c54783e3000a034433689730831010626d826516ae251c2af820d148e2a3c49a8945000a018c20d804109b6018c20d8231008a1f041b185c107c6001425e8aa307ba03bc091866d00aa07fc06b817b021e03f40788507104218241318117010e0494097404181a219b457380c2807f3024232832d0a62255c33689d307c62d5455787c11812255c508804106c60f8c5aa8aaf0f82302455189570cda14c42e08005004600fc06e87c1007e170406540dd91e62d5c123850104c60392020c04100ae05e431a808a80830d8c1f187c118122a8c4ab866d15d21d442988aa10b820014011823101ba038c479829516ae091c26c8263104e05fc56484f70c120eec13e803d022e0e7402040e5821a13da065cb5702fa14044b4403f8b4e168c1f189570cda2ba41b18751173a14c42e08231007e2ac417f80e30f02051c19280cb03ea0a4a071c36307c62a8c4ab866d0a620014011856511e6091c131882702fe21e414540dd86c60f8c55189570cda14c43e0800500461e0c479817f048e098c44e40d98942297a068c8f3027a098c565406786c617040418947129225f44bf896f13d6096c48187c106c617041f180050042008c5aa8aaf00ce157c3c685590b6e255c286866d16ae13dc0bf817d113a202406e4083926a0f8c4a38949004208c454a8a8d01a225fc4b7825b0b820d8c04185ab16aa03643c685b70a1a271206cc53d008e24443048451065e0d34055851f12ce0a92068c935151a2a541f189490462038c4a480d9173a252406c8ab9152600140108023097e034425e866d159623cc06e40e3822614f4507860913fa2d5419780e50a46149429483990e022b8a06ec24704c503662a58b568193129404b85a90191035e26d893a81a30e2c06e405f886a017a067ca11093a0202065c2950621003e11c800f01e503260118440816f03dc003402585e20094419408f816e023a062cb03160a207a061c047023100d627c8034810f1bbc04340a78036040a04ec2f1013901de3848423011e1f2c1a08a2100ee029a05cc709011e0e8405bc0a70681009601280068153009400340a7801e101a051c00f0189026e00780c2811f003c1b2407d801e01f2046c00f09a1022600786b28107003c1684079801e056a037c00f14a501b60078bd280c7003c59d404b801e190a024c00f093d011600789848083003c23a402b801e120a014c00f0b31005e007859680272a94056810307fe03bc28c851b0112024406580d8801f001c1788017000e01ec0098167127e08e45aa8a4300f22bec448897b001e25245ab85bf119615645628ac10052106c26b836b0ec6295c320832f0706248c1ed85311546233453e866d032e04a403640298056005c5aa800f000e004c0b3893f0f1a28d410688cb0ab22d5c03d8239112225240ff8533005200e402084bf173a20e428c84cd0ae60b3a020c97b022628ea014c01716aa003c46585590f6e2d5c0148017127e08e45aa8a4315f60234007812b00820fa41f1830b0afd010600b893f04722d544a4800f0026059c03d800706de04ac1ea83e907ce0f8c01f8b848057005c5aa800f119615645ab84d91001003e4a48b5716aa25ec0078065065e01ec57d8231000e0c0400981670aaa151c042802b14221284303402b802e003c5e58b5500f225ec032832f0ab22bec5218935046201142a185170fa225142ea8a0f0609003e5ab8041065e2524051800f000e00aa018cb5706de12f442680b88057259c045400f9292005c49f8b5706de1d44020832f01463dd403c897b16aa2bec521802b15da24d4003807b0602004c0b38031046222440238d7d1dc63d8c0f482490152033c2a083831a160eec298849d036e3c84373812d1c16003a020c007060225ec5aa8afb148600ac57680410f5618e4507800700f6004c0b3823111222b1c5aa807915f625ec0cb8099135a09ac0df8573040a000c064404196ae24fc4a4807912f62d5457d8a4300562bb449a800700f60c0400981670462224456380470a8624745458a8703ce01240258a11032e02642ef85450706018c02083d9097e28ea031c2fd0c12080c33681b51591012e5ab800700f60c0400981670462224431281cf017a05d4167857309f901264a48007093a) (q (ReplayFast.packedGroup 6 0x1600380131422011c5c086a10ab2000400c8543155e0014000897d0439001651a80a10f3e059c5328a67010e079c04c8567043e27c40024013800e2e0435085590006000400a804700262d5c49a8945128e267c00c8543155e0edc1c183c7079205940f3821f010e1e7c3768a3504b61c2c1a4871d10d61c8200cc9450002251c2ea897d0439004e2ab8b568007001c04540018226123400f801500020bcc0898f63127e3c8403d82311b92001c77b89490dce001414b82f10202000c74989348007363c19980b1098a377c2a7823116ae16fc5528d0b08b21ecc4fa837307da0a5c0ba828b01563b8c2b5836f1d4e3dd430f800715f2108c00c8027055e0b3416389e5008e05940428079049202e44aa8b2b0cda28840cd87cb097e023a000c9490002291452386ef0226000c516807e800700045228a470dde044c77b8003097e3012001c07b0462007c5ab85bf0002136c0248ee306de291452386ef07d2007400181131ec637246c78333016224fc7538f750f9a3c8430f84c51bbe005400387bf07fe0f7c3368d0b0ab223cc22c81a7126a1ecc4a38a350a263a4c06989f504b604f44c78af9116a006a000c01d16ae16fc03d82310002342c00384bd06de0bc449f80128003007c47986e7000e24fc753893501a63a4c0898f6300f637246c7833301623dd43e68f210c3e13146ef801508b21ecc4fa8af9004219b40278037002a044c00f87cd127e24d43738021009a013c336800711e6251c55383e916ae2abc2f78395158a0004508836f0a620cb43a6897d04b6022c0628233005900063e6800705e200bc557804f0cda23cc373893507d2010c00181131e420eec1978a61000216ac54287ab0c7225f409e841f031500de6be80670a22108c02a80190fee27943f4809514422cac05c808d116a3bdc5168190805b00b45dc402f805e0134003804316ae01f402d82da804301ec1f48b5708320084557839512ad00867538e93098a37246c783330162377c22c87b313ea2be400380d316ae3d8c7ba8f210c3e35f403385110846015400c87f713ca1fa404a8a21165602e425d84ad1f0e021407c401f8dce2d5c00a801f070600140288557127e25244ab401f80f608c4003829702e22d5c2df855711760a2c49f817912d20dbc055840d0166140c28487511819006e4f28076800324d449f89490476007c00d84bf128e00045ab83e90042001c045402182720082014c3b315f2108c00c89e500ad0086031803f0e3e145c59240018b820fa40038043003a1b9c11d894f07720edc50889fd12fe096c5d980290466031c198835709c61384000808b05b200e4036401b847600540038e9300a6006c58c83e9008600841f4801d003601ec2628ddf1ec6187c373823b1b9200542a18b571eea0dbc053841916da00cc685866d1b1e18542ac8c09019a23cc03587b309b6291c4ae81a713ea2ecc51a8ee3124223fc444813d08460aac77b88b5008100861db8b57000e129c25083e9003600541b7841916da00cc077866d009a15642aa8ab1019e23cc371881d0e3e05fc02287350599007e1f48007008612741c4841509620edc01f851707be0dbc5ab4005802a001c00282028033223455e8342802b2d54089801506de2d5a00ac00701520c0449f8a0f010200dc4a48239012200545ab85bd00e201740b380a1180e28d200ac0070042007c00c80a5002a17042d385a30af62d5c1b781d701de119c15e4057811a015c1bd4037941e020477b89350152372401b8d0b019a03540038e9300a624fc30f8ea70d9602ec18086e71e4222a43f984bf095a2f244fe8949128e25fc12d8f750472028c12d8233000e02a4048801f003212942d48999164201bc0038047094a0c0404b832f06a22b8c29980b500ea0422051cee3131e028c054800706021b9c05d87cd128e283c25f89fd04b625fc4a280810122267c06485bd16ad03264a6805d02ce2a62051cddf014602c430a87b31ec627944fa8af9000e024400f8019084602bc5108b2b01723e147c38b570b7a16e4285894d00ba059c13785a7014227e415e405d84d22edc139403796ae12f400380a90602024402e85bd01920dbc038823904e605841ce8036819312f42fe40bb84622d5c52384db128e096c2de804906de12344b9837108e602940eb40158462005202ec007008e0c04246849d00b902be77b8b4d0f9502b6101810b08da0afc3008040814708c42e08754811f03bc27940878f9a23bc412408387ca0f9c04282f10bd20ab45b1822312a207b41628165027501be2d48be880cf24d402fcee304722d54088894916ae161c0038097060216a447e84a5008e1874207853300b6123403a805f01da1f844ae811b12e5019616e8abd1119016e04b84a50211015e6ef878880832794020403f89b600fa020ca6f017100fe0378b56800b001449f403b9b1e002427540238b562a12002c08307c6252406480050b820d8c01f80410f9a00ec0208d8f00f6372401f8d7d04f6035449a836301060f8c75380d31d262524064846d1dc6212400280210046131425f84b1097a3c8468588f302da14443f1805b0ab201ec6e4803f1afa09ec06a84bd1a1605b43f180411b1e14442588f210f9a24d404183e31d4e034c7498947129203242368ee3109200842628b551ec60bcc02b80090f8e27d457c8423111a) (ReplayFast.packedGroup 5 0x2d5c11c80891dc63a9c1b784cd001a000c4be8b5712e617f2006c383001a1b3c0898003126a001c00080d300f637240028d8f0666187c7498b5706de3d8c7ba8e0b1dee2d5479084bf097a252468582750c2a1f8c01486ab11f21d22006c3df12910016001897d041a2d5c1b785bd000e05e42ab8127073a103438f893f12e613ba001c94716ae00042de86cf0472001c5aa807b0abe24fc4a48a350466000c55785ef0f1a16dc002841d08360e7429981af07ee00e42bc85810a1a13fa002cb5716aa157c49f8949146a000c557878d0b6e1f241ca836f0b7a005400084bd097e2d542af86cf127e252451a8003155e1e342db87c90bde2a9c0038019001a004406d8005000e19b44354005958a2d5423e80050636298a00ccb57146a2d542af893f1292000c003808b16aa2abc51a823312922ee4036832f0045005601985fd1822143427b8174800b1d340c888370eb61d7440f80690ccd000e119811316aa24d400380011d4e034c30f8e9316ae3d8c2de8f750d9e00247058ef700f637247908d7d04f6035400184bf097a342c02f816d0fc60ecc0148af911f2108c03289e5011a1fa43fb80610a22363c2ab8127165a28ac123839d015e288459580b90016225a001c07b1b9235f413d80d50f9208cc49a800700023a9c0698e9316ae0dbc7b185bd1eea382c00185591812145c2ab803b0fc6006c2fe8457122200540038b570b7a00041b78e0b1eea044c7b18e931d4e034c3e48d7d04f600ec03d8dc901aa1f8c00d84571222011c30f82391dee2d5479084d706da01e40258ee300521e7c26485830106001200ac01d0115000e5ab800106de16f43678239000e01ec00a841d0836259c52e85790b02000a00acb5700020dbc019807b1b9235f413d80d5126a001c75380d31d263d8c2de8f750012382c2fe8c1100322cb46858d8f0c2a14443f180610766005200ec2f1018607fc4b3804d02d2080a00dc2330c3e001c77b8b55022601ec6e48f21080a107420d8ee3018600a4336858280332d5c2de8949006100561798af9000e3bdc0898f210fee02b4012809a800300045ab811c800b19b433584188007190452b809f07bd00065aa86e7000e00041788015128a251c5ab800500060dbc2de84cd09ae1c7c01e8019029a028401a816712ce01ca00ccc07146900560008945128e2eec49f800712922d5c002801507060dbc4ab8aa30a6219b43868900802716a43744005929200142ac800100f600540038301008e1f344778b57128a251c4cf86db136608e439e80850e2e00642a180ed0942004c05081670ee609cc0f385a301821882009cc0714690016002855716ad))) (q (q (ReplayFast.packedGroup 3 0x1c43f400d9a1600347718013094a10d450a400d96ae000400580070226000c49a820d0012136426b85331d4e034c03d8dc9000a363c199861f1d260dbc7b18f751c163bdc5aa8f210c2a1f8c0148a630505002e001897d12e50026001897d12e608e40258b570b7a00ac2f485dd000e00342ac80170b560224753836f08ae1c6c004811f0f7e22f41568895013a024c05e87ee80133b8c089800312fa24d4003800101a601ec6e480051b1e0ccc30f8e9316ae3d8c2de8f750012382c77b8b551e42342c30a87e3076600a457c88f9084601944f2808d0fd21fdc03085111afa283c34a8b9f00161edc4158134801b) (ReplayFast.packedGroup 2 0x24fc75380d300160004001820d016d002e68586150fc600a43558967001613642c08a5c8017106c4b38007008e2d5c2de823900f608b41ce840d0a66003c01c805914c602fc2b784bf05021fbc5c48be6801324fc0018935041a2d5c1b785bd0472001c178807b0012136438f840d007a002c2fe8457001a)) (q (ReplayFast.packedGroup 1 0xcdc06d812110ea2d5a001c6cf000208e470580071dee2d54089807b1b923c845ab8f751ec6000c10689351d26187c0028d8f06660024202841b1dc6) (ReplayFast.packedGroup 0 0x89848d0002000c2f981b1000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008400820080000008000a0000000000800100080a00008a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008400820080000008000a0000000000800100080a00008a0200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008400820080000008000a0000000000800100080a00008a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 59, 77, 79, 87, 100, 115, 157, 159, 175, 203, 213, 219, 230, 235, 250] 0x40008400820080000008000a0000000000800100080a00008a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
