import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2844e89b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61d439853) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca12422843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d632c5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x120890)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b435865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c638a7)) (.fork (leaf 0x19626c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb956b236)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ea1d432855) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc5588b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023c4768e9)) (.fork (leaf 0x1422644b889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd85a9248)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21a432829) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14622c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb155b2b4)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x105e04406))) (.fork (.fork (leaf 0x107147) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722c454889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xd159b244)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11620c05803)) (.fork (leaf 0x16629451883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c72869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e88c)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021e43b859) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62744d893) (leaf 0x144681286))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdedb624c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e6394718c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13783e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1be36c6b8d3)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e61dc39853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a2644a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x10315d) (leaf 0xcd593242)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x6b056)) (.fork (leaf 0x1c22844e899) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11d80a)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1de33c5788f)) (.fork (leaf 0x1da2b45288d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd219422825) (leaf 0xdbdb035e)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 12 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d61bc35863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023f47a8ed)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d239462865)) (.fork (leaf 0x15226444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb5563234)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b23544c859)) (.fork (leaf 0xea1cc32855) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45582b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd4da2246)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3646a855)) (.fork (leaf 0x108a0f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3b47586b)) (.fork (leaf 0x16224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11f88e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be36c6b85f)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de3ac578ab)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xe0dba372)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f23dc6b877)) (.fork (leaf 0x13a26c4681d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf61dc39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16626c49883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xcb58f240)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4f01e)) (.fork (leaf 0x1822844f89d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1de39c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbc5712e0)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc33837) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xda19431825) (leaf 0x12581a)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 123 [124, 107, 59] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 4 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61b43584b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e4748d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da3a4728c5)) (.fork (leaf 0x18628c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb355f2bc)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c64859)) (.fork (leaf 0xf21d439865) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd212423809) (leaf 0xea1942a845)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1181ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xde19c2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x12222408809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a473869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1de2fc588af) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683504))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xdfdb836e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21a432849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d639c718a3)) (.fork (leaf 0x2022043c861) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc728e3)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22a453889) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xcf597242)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc3384f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2402803004003004)) (.fork (leaf 0x14227448821) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e2444788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc05792f0)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3746d89d)) (.fork (leaf 0x106a0b) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4e89b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xdcdb2362)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61ec35863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x13623445883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x103153) (leaf 0x11b806)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be36c6589b)) (.fork (leaf 0xf21d432835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xda1ac32863)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd65a5348)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c437831) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b452825) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a224446889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0xc758730c)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x102a03) (leaf 0x11562326a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xe2dbe24e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c23827) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2744d895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61d439853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16625449883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xca58d240)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b435865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7)) (.fork (leaf 0x14227c4e899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ce38c63867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xba56d236)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644b889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd95ab248)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da39471865)) (.fork (leaf 0x14624c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb255d2b8)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646b859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba15426845)) (.fork (leaf 0x1d22e454889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10218428821) (leaf 0xd1d9c336)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x10613f) (leaf 0x14620c11803)) (.fork (leaf 0x1662ac51883) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a473869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021e434839) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc5382f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdf5b736c)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a432829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2022043e879) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1d239c728e3)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61ec39863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a453889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2744a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xce595242)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2744680d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbf57723a)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e2744d893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xdc5b1360)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea39452865)) (.fork (leaf 0x1922a444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xb6565234)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ea1d439865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd216424809) (leaf 0x20238440861)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x141852))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd5da4246)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021c437869) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xc6d8623e)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2bc5382f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4d81b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x12789e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee1cc31853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x121812)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b635469893)) (.fork (leaf 0xe21b43284d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5b036)) (.fork (leaf 0x14227c4e821) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b846))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbd5732e4)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1dc39837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1da3345688d)) (.fork (leaf 0x1da2c4568a5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e638c59873)) (.fork (leaf 0x1722844c889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xdb5af24a)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d636c658c3)) (.fork (leaf 0xf61bc35863) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2844f89b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15224444809) (leaf 0x139842))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb4561234)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d439865) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb212422809) (leaf 0xa213c2684b)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce19431843) (leaf 0x123896)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3646a855)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c54869)) (.fork (leaf 0x12223c46889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc4d82302)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1de2c45788f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xe05b9370)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21e434865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1e639c718c3)) (.fork (leaf 0x20220430841) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x105603262))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722a452889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x122894)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e821) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc157b2f4)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e43b875) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e2744d81b) (leaf 0x143856))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdd5b3364)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023fc60881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c718a7)) (.fork (leaf 0x19623c45883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xb8569236)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1d432835) (leaf 0x133836))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee1cc33863)) (.fork (leaf 0x1762bc558a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe3bc738af)) (.fork (leaf 0x110197) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x124898)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13a2540e815)) (.fork (leaf 0x1171a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a228448889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x10c159) (leaf 0xc8589310)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021f43d86d) (leaf 0x13683c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1de2fc5782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xe35bf24e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021fc3d877) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61ec3a873) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x12e25449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc9d8c240)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c71867)) (.fork (leaf 0x1962ac45883) (leaf 0x125643484))) (.fork (.fork (leaf 0xba15429815) (leaf 0xb9d6c236)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ea1d432835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e440879)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023c4768b1)) (.fork (leaf 0x1722644b889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd8daa248)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x18622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb1d5c2b6)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x106605262))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x20230440841)) (.fork (leaf 0x1d22c454889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xd1d9c244)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x12620c09803)) (.fork (leaf 0x16629c51883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e434859) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc5388f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1762744d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdf5b724c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d236464889)) (.fork (leaf 0xe21a432849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e6394718a3)) (.fork (leaf 0x2022043f879) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61cc31853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2bc53827) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x10915d) (leaf 0xcdd94242)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e635469893)) (.fork (leaf 0x1da1b43284d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x79072)) (.fork (leaf 0x1422744c821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11d88a)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1dc33837) (leaf 0x134838))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xdc5b124a)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e27c4d897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d239452865)) (.fork (leaf 0x19226444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb5d64234)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be3746d8cb)) (.fork (leaf 0xea1cc32835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762b4558a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd55a3246)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea35462895)) (.fork (leaf 0x1021c43786d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1a224447889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc658523e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x114621440))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12781e)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a232462889)) (.fork (leaf 0xf21a433865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x118629450))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61ec3b873) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xcbd9031e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43584d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x5602c)) (.fork (leaf 0x1c22844f89d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15a2744688b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xbcd722e2)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e638c69873)) (.fork (leaf 0x1b22644a889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x12589a)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61b43582b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4d897) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3a472865)) (.fork (leaf 0x13224444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11a804)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23646b899)) (.fork (leaf 0xf21d439835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc568ab) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x123816)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d239c64869)) (.fork (leaf 0x11018f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc4581300)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2c45782f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe05b924c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a432829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1d639c71863)) (.fork (leaf 0x20220438841) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de3ac738e3)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622a452889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2744c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x122814)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635c69853)) (.fork (leaf 0xe21bc3382f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e821) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15e27c4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc0d7a2f2)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x108177) (leaf 0x110619430))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdd5b324a)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c718c7)) (.fork (leaf 0x13623c45883) (leaf 0x13a844))) (.fork (.fork (leaf 0x108153) (leaf 0xb7d68236)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1d432855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea1cc32863)) (.fork (leaf 0x1d62b45588b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3ac678af)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe619431823) (leaf 0x124818)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c434851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xba1540e815)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16228448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x108159) (leaf 0xc7d8830e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x104a07) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148689510))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xe2dbe37a)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x104139) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1be36c678cb)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c63897)) (.fork (leaf 0xf61dc39863) (leaf 0x130830))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16625c49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xcad8e240)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac3284d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x87)) (.fork (leaf 0x14227c4e891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ce38c53867)) (.fork (leaf 0x13a2444688b) (leaf 0x126645274))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbbd702de)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x142854))) (.fork (.fork (leaf 0xd219431825) (leaf 0xd9dac248)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61ec3686b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x18624c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb2d5e2ba)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x107607262))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda19426845)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ae2644b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd259d338)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10a13f) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc357f2fc)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021e42c839) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2c45788f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdfdb824c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21c434865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13a2544681d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d639c718c3)) (.fork (leaf 0x2022043c871) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3ac728e3)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39853) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x1722a453889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xced96242)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc3584f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e891) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15e2444788b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbfd782ee)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e2744d88b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xdcdb224a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be27c4781f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11e23445883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xb6d66234)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba36c698cb)) (.fork (leaf 0xea1cc2a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd219c32863)) (.fork (leaf 0x1762b45588b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xd5da4346)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c437851) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16224446889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc758723e)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be35c6789f)) (.fork (leaf 0xf61cc3583b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x15e29c4782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xe25bd24e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d232462889)) (.fork (leaf 0xd219c32829) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021fc3783f) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1622bc568a9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61dc39863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13a2644a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x121892)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b635469853)) (.fork (leaf 0x1da1c43684d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x6a054)) (.fork (leaf 0x1822844e899) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15a2744888d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbdd742e6)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1cc33837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2c45688d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xdbdb024a)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 12 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d636c6588b)) (.fork (leaf 0xde1ac3182b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3a472865)) (.fork (leaf 0x19224444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb4d62234)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1d439835) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd212422809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd45a1246)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3646a895)) (.fork (leaf 0x10716f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x19222424809)) (.fork (leaf 0x15a29451825) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de3b4758cb)) (.fork (leaf 0x14224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11f80e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1622bc4782f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xe0dba24c)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 13 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d21a432849) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1e639c718a3)) (.fork (leaf 0x12622c41803) (leaf 0x138840))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb0d5a2b2)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x105e04262))) (.fork (.fork (leaf 0x101147) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140850))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xd0d9a244)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14e29451883) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c728a9)) (.fork (leaf 0x15e27c4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e43b869) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762744d893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12681c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x2023e460881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15626c45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb215429845) (leaf 0xb8d6a236)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xea1942a835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf61cc35863)) (.fork (leaf 0x1d62bc558a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1de39c678af)) (.fork (leaf 0x13225c4a889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd7da8248)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61dc3a873) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xea1541a815)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a22c448889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x120810)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021f43d83d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1be35c678c7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422744d88d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe35bf37c)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x127c529441384ca0dd427444059496154c4ce86d488030af415c821887ff0f741f28095081a087215fc2c1057d0ff644581a511210fa65268a130eb90f8612287370cd6199a1ebca4d0276075a1e8c23b045d0f3e122866b0d6a199a1e6ca510ffa222a1e5c893160222421e4c91d123e086a1dbca0f14a50e9647288ed14bd0e8e2688a2114990e8650187f912ce253215fc2bf04310e7e52684cf010e073a1cec68d123e199a1cdc70b15ce1c121c9c0ff020208721c8ca0f14a10e3e52681d7152e074a1c5c087149a284c528438986660cc410c437d86160c4410e437b9dfe3c3a155c2ab1a710de61558d3686c70aac69a4359855634ca1abc2ab1a6109a61348c5486ab09a4629435384d231421a8c269189d0d3e1348c4c84df09bc623434b84de31121a4c26f18850d161378c40868309bc61f427584ea30aa19dc27518510ce613a8c26866f09d4612433584ea308a17ec00b18350bee1518bc485f30a8c5e142f785462f0217ac2a3177d0bce0948ba285030a045c942ef85022e4214dc29b17090a9614d8b8284e72dd4152827316cd0b861528b62853b291414e42d7960e230a167ca0f056b1ffc4a542b38d0e1c22158c70f0ce61b6a157cd4d1a9e0ab64008a50855734b40008d2e855301c403542a19242248c10d403985c600e4175427b94961b6c56486d884f32e6c5ce807d80fa293a13acc1f048a3082137cc3b0d2630f2136cc5718b209ae3588a4a84d331241268c4a81bb302c6048a8f17bd035e06b8bf48017002c6028bf5028e002c13b82a3180a03745da8bc517ae002c1518129180a03746038beb17da2f7c5e98bc305522eca0a3cbc9151a2f2a06ecbf517562a0c5d6400b855603741518bc704ee2ee41508ba905022e640a3826b04da09bc13a826900163c347858b288017002c59b426984d22d1213ac279169d09be13a8b5c84db09bc5b6426b84d62df20a3c27b17150376151827702520a0414d8bdb17ba2f245e58bc5176a2edc5d58ba517262e1406e827304da2d945b38b6116aa051c5a940dd96ea2dbc06e42ab854609dc0948bef17e22f7c1538bd7178a2edc154cba3173629f45ce42a797be2f245448bca854b0a945a8823916a50a961368b5485472eec1238bbc84ef04a41508ba682530a8c152827704e609b45bb8b7916e22d945b38b6116aa04a45a942a585362e1a151c28117290a86150829b04f62e22150c281172d0a6e5bf800317010a065c68243171d09ee135827716f509ae137826b16d509be13a826f16b509d613c8275169909e613c827b1e163c24593427b80162cd213cc269168509de135827316d109ae137826b16b109be13a826f169509d613a82771e123c1c592427780162cca13ac269168109ce135826d16ad09ae137826b169109be13782731e0e3c14591427380162cc2137c269167d09b61358b4704da09bc7818f01163d09be0058b2c84db09a459d426b84d609b47828f03164109b60058b2e84d72cf4134ca451671002e5208b2a80130024563800a84cf0024562800a84cb0024561800a84c70024560800a84ab002455a800a800f0024551800a800b00145378006849b00145368006848f00145358006800700145348006800300045338002848b00045328002848700045318002847300045308002845b291c5218a5a843b29145208a588437290c5238a56843329045228a54841728e40054209946e002a103ca3300150816518800a839728a400541c9944e002a0e2ca25001506fe511800a837b23fc00541bb9026001a0dcc811000d06d640780068357202400341a5900e001a0cfc805000d0676401800683371f4c00541898fa2002a0c3c6a5000d0616351800683031a6c003417f8d32001a0bec695000d05ee331800282f3198400141778cbe000a0b1c5d1000d05862e5800682bf171c003415d8b8a001a0adc5c3000d05662c2800282af160c00141558af6001a0a9c577000d05462ba8006829f15cc003414d8ae2001a0a5c56f000d05262b68006828f14e400141298a6e000a093c0070a660012092c0070a620012091c0070a5e0012090c0070a56001208ec0030a52000208cc0030a4e0002085c0030a4a0002084c0030a420002083c0090a36002a078c0090a32002a077c509001103ae27f800881d3139c00440e789ca002206cc4e3001103462708008819f137c00440cd87460022065c3a1001103261ce8008818f0ad400240c585660012061c2b1000902fe1568004817b0aac00240b585520012052c2a70009028e1528004814309cc000409f84de002204ec26d0011026e0b1800481330584002409782be001204ac15d0009024e0ad800481230564002408f82ae0012046c1550009022e0a98004810304a4000407f824a0002034c1230001019e052800480cb028c002406381420012030c09f0009017e04e800480bb026c002405b8132001202cc0970009015e04a800480ab024c002405380ce0002028c0610001013e02e80048083016c002403980b2001201bc055000900ae0298004805301440024027809e0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1b6a179c9e905e5138612284e08a3f293409d85268a3b25644ad851f0a3905061228167028204aa004c009147510d612184348963002425842b18562292a1cec23b04650106122839c8053010401480fc8be308ac54c822e893f127c52944c9899203ea1fec3fd14a10f8648f83e0814f091c05345ef8946294a2f6c765149917ae3b08a4c8bc71d8c52645df8ebe29322eec6dd1495175e1ae8a4e8a03001440a426784ce14022eac88d14a1174e44a8a508ba3000413e45818006160212ac2551201173e122812a86b70d6c527435f86be293a1b0c361149d0d961b28a4e874f09541d345cd849a1a9a2e5c24300d511f611c802c856f001415b4165849a0592131c26308f91726122866683a3074452641d383a62932138c00704e107560ea8a4c8b8f1b6c52545c58daa292a2e1c267146917064488a508b33222c528458d801228ea288c9cf14a512764eb8a528797274c5294339893a294a17bc3cb14a10a6e121858c828f002428840af867202bc60980dd1812302c60a864d17ea2fe45f1829b179202ec5e540af8b320bdc5fa81470b3202bc14d8be5179a0bd42ac827905de0a942ba82e116be29cc5b0414797be2f8c0a3829a815f2f240578bca8b7f094411a45bd9be614246fa45bb9606230a2dccc870e2e32222dbc44708a626d425645af876a08622d1c00909ea1442159c70f056516864da898b160915d62ba8b7285ef0bdc5fe459f9d9a3b4a2cececd1da1166617b8bfe84f309e45cf45598ab22eba2cbc9ab1315164e75689b71d5d162609985888b170b441be82cb02660f6c2c4c09b0365161e6cf83131b411616669877319a9160e002821c8aff344c12d8d108afb33846718cd319aa331c54f8cbe8af71d74526457985d629c41734577851e0d7218fc14305fb1ee452642f993ca277c52f42f3949e0a3c1ee42a7851e0f72151c28f07b909de52681db03a909d652685b507d109be35a86bb043509a6348870082530dc452740d78762111c1ee40d59b3e0c7c6d0400b8aee15e4134826f050230e413a82f905e6002c09482770546306c6048c1d17920a9c06a8bcb181617f45ce40d597462edc06b8bc918122eac06a40d7978a2ecc5e18bd917d6035c60042f385e62f4c17e80dd17cd0be617e80dd05f22fac601800b183915e61368c628aef319463a433b84da3182140c33b0aee0bdc601828105f22fb22bbcc1905ee2ff45fa8c1718162a4460442f785022fa45f382a7053709cc5e7428184e60bcc5ea427385ee15dc2bc8281053615d4139457984f22e822bbc559176115d65b7804d16e115ce68f80071a4115c66ad80051ab915be6b488308a1738bc2858e2c8adb3a8c2298ea48ad73bbc1338ef085f73bdc0048ef885f30bcc5ec82fb0ab209dc5da42f385f215ac13c82f28ad715645d9456983be06c42b3c079149d073e0e78a4c8ac7086c411456187520ffa101ccd3040633522accbab01122eb22abcc0918161964329822c8aa333f411f8cfe8a9b091c10e45498a9e1b722a3c6870e0d15164c58b088a873a0420b8e828a831a4c044875b039d0cbe2ea85d704350c961978325043914fe526813d0a4d075e0eb8a4c8a7b015402c81ae8a77019c03081ae89431284529442b86fa0874021842a8a73294c5078915139d14de36b8a4a8a6b191c116453385d600e41f283dd018a025410e444981460872221c44308922972298c7ff112914be1c9821d0066034a206c40d081e0872058c0b101660862296c3c507860862295c305061229d2294c37d05c910f65288895087a222a293c1dd03a914960e781d3011a148e0ef821c8a4326744cf828f05c5147e32a865714bd14764af895b12b22574116864f0ca2297a28dce8112c23a0a28cc37d060d145e0d78a79036514565268491039d07ce66981f319a9144e32d865d14bd143e40d821a8a1b1c2456787068a1723c45284509915e22a4116450792c6259c52f4505911e2942281c919122e086a27fcc8d193d13f666981e319a913ee5288a0f10ba1ff4275c89515b2223a220c3b1088111be52687c50b5e1d0c23744e98b1e10d2273c41d14b9139612b80fc89c71acc270c66d0ccd137e346894a89bb3adc1318eb889b729444de87f914be229c44a443d82ba10f226cc24f0451135e7408e8312d625b411644d584ba03f2227c799089d134652888ef0795132654080f68987370c6ec44c19c76095471e44b99db212e225fc25701ed12f61d8849c8977118c181426584ca3b8a25cc2651dc112de4ad895914bd0f86354868d07c112161d584848967292c3cc84b2896b24545088689129512ce35c81808963282c3e18a3a8303292c36b81810da912be4a68b1d12a112b635c898a88df11bc52644ab8baa1632254c463060912962c7821a89371cc4333448594a6133c220446d943611b2241ca51141e0f2c1fe8161045912062f388c288ff292c38786690db911ee388870888f31c4438a8a5e88ef3a042088e8284cb3b741328ede88eb1a444a544738e8e1d1410d44718792273a237ca1108db1a443ae44658e861d0410d4459922a252c5078a5088ab1784310444f8f5608aa14ec2ad0539111652586d515d61b4a220c4a314a510f60dd822c83d3334c0f48cd4886b21943a185e10b1910ae1838aab060510a613284e88113022452685b914a1109e12b8232884b) (ReplayFast.packedGroup 6 0x140c34783ce8ee7242c4ec464b95a6188a324c6490c96297a01ec02f007a11f23b8c16d04ae08a23b7c2970ba10e1e1c38a4e8ed7031c1bb821c835706ac4a54315862a08723b4c4cf094d1c1612787048ecf1c3c11647658b6a16623b1ce8d1d1e11dc7368e748ec3334c3bc8cd4854b16e4648427388a2099a06ec27301ba0a923afcda90ebb35fc6c9475b8e0214da3acc6ed07c91d5e0a9822c8eab1a1c4a981850e1113ae2758a508ea3398473a474f8ef608b23a6c2e106950536134869102991c7e643871f19111d2e6548cb08cd309bc334474999a61dec66a4727810a029a392cde70e4737246e846ed88161bb2390c5d302ba1662334c6690b911c7634889b504d205360a687088e37172410d4197832e098a38cc25701e51c2e6f58e00852334ec1488d3c8e0b05b4114429985321742381c2510451054e2e281530b8d1c064c9899b14bd1bfe4da82688dfb39e474646fb8252087237cc6310c5a099431982e109720d2a378c9b90b191bb62048a5c8dcf1dbc11646e39962331a0c3c595053505fe0c3817f0bd91b7e2638a5c8db7293434885b5143615ea36cc7990d951b5e322859b0c4912de46688d9096d1b560e88a9503a51b4e3ca86cb8d561e32362c5a90c8a190a360c6c10d7a086a35bc24f04690eb61d783ad04311ad61728aa705d1138635984e08d631e54356c6b90f1916be4ae895f04590ece1d985ae8d4f293c03985d68d4b0a1c2e846a3827e173a1e0c3c1077e0862350c07b0bad1a7e1dd84a68d3b2444489821a8d370e1c52746999d0a1562338ce5d1ced187672e8e7086b3393c71183588c3337e470646179b9a37a230acdcd1bc5184e6d28dba855f0abc6c746119af6363a2b7cd7b1b290bbe177856e8ae715cc2b7460d99b233b2305ccd919e518262748cc28c0f32b46614605995a33221a7c34f193d180e6358c8084db09b463d460198d631ea2ffc5a51d0e187473745a58a161874739450b8a16169430c8e508a17142c72f45a58b4a0d6430b8e248b4b167c30a8e0e8b3f15fc3098dfa8aff15c43088de48ae315c43068dce8ae30d5c3058dbc86af0d142bf8da6868b0abc2b88d90855f0abc177834506ae350a157c2af1af90bbe2b682ef0c1234122b6c56b0c0e33ba2b5c4f90c0a336a27cc4e90c063312274c4e90c0232ba274c34f0bfe32821a7c341069e323a1a0c26d068231f2154c24300260e24154426d866a09b4636402d801e003411c8047080200b224dc6bd121209143468671093512ae42f859504861ce42d884aa89c7090c2d284e886ab0914489874509c5047e27c811e84e709cc1aa42a584e62fe4152856d18210cd613983350ad62fea26ec4dd0b3d18de26e86368c6318c431b46979cfe3a4a34ace7d1d251a2673f8e908d0b39f474846839cae39aa33fce571cd119f670c83788cf737c470346799bde381a337cdf11c09199e6f78e048ccb370c6ed46639b8a376a330cd9b1b61197e6ce8db08caf36746d9465586a6361a155ccf90555193e67d82aa8c833344672463f999e339231eccd119cd18ee6538cb88017002c64c435597f20cd2139c35504e62f421aacbcd17c90bee77382fa86973b9417d433b9dce3baa170cee51dd502be0578c82801702bc0058c8485030b8463740af8c760cec1aa834b015e0a0461b463b85c231ca31cc2e118e10bee77482fa84cb3b6c132459f9d96167a31bcec90b3d1676763859c8c673b142ce44dd9d421372318ce9f09b915d674e85748c5b3a6c2ba45599d321562315ce970ab1187672d850b8c3239321bcce2b06f10d8e71483628983389c260850b1c6913062608e428c33185c30c8e210a1638c230cc4c11c7d185e70586159bee184e6f086119b9618366dc860b9b4615fe6c68571855e35e21a9cd4906a50d466a38350869335141a4456f9a820d12157c3570ade15c469f82af1aa115c62b88d5e8adf15bc6b642ab9a1a0aaa19bcd09066d0bd668382f48ae7340c17743578c120d5c2b98d010afe34522b9c5731a451826675860799ae181666086039956180664e85ff99160d3e63c834184da31a219acc0f054909b62b6826d069e0d046188c0d066909b61368c5a8adb2fdc2b5cbcd17c109e65b0827886f72d7c13c42fb86f60bec2b58ef485f70bec77e437b86f615b42b58ef28adb0bec77d44dd89ba3ad42b68eaa89bb137475f45758aea3acc2b68ea88aeb137475e45598ab23ac42b68ea68ab3137475d437986f2142c71c43798982391a1b1c3630a1638da1b1c4c11c890d661ac850b1c650d662608e4086a70d4c1ac82af1ab10d662b88d6686a715bc6ba435186a20d4c1578d5686a715c46b243518ade35ca1a4c34906a20abc6aa43518ae2358a1a4c56f1ae10d161a28349055e354a1a4c5711ac10d162b78d6e85570aac1a2857f1a390d162b98d2a866f0de419b857f1a350cde2b98d2885eb0d8c17a857f1a310bd62b98d2685df0d64177857f1a2d0bbe2b98d2485c30b841a980af186a0d22170c26d18bd0a961528351068a0cdc61942a584da317213cc2f50ab209e417782a505c215d22fbc9130ce21cdc2e444db949e38741c38e1e889326bc26d427d80020bac01c844904f914962928a4c80d7090c043806a825709140b4813f0255151e38785468a93292c38985488beb090c054808700d5149e52589990cf2))) (q (ReplayFast.packedGroup 6 0x33c41a882f51b060d246cb8d7f0f46364c6e08da91baa36fc3378dd10cfa37b433f8e011c2a0d8c3fd8e650d2e398440084c11c2237f46ee8de6911f1eec3c6488d949a1abc37f48858b7232522b3c821067e0b5c6c5881f0b0e35dc64d8ca90c761f7c31f8551055619543308db7098637cc4618c6505022f2c2fd84891daa382424b8ec317be0cd427b84f30f02180c1528e95194a328c65a8cb1199615f46638cf519ba0cdc678835105ea360c1a48d971afe1e8c6c98dc11b5237546df866f1ba219f46f68e011c2a0d8c3fd868314a20dae6c585510fbe32a414085fb066a180c1528ca31962331c66e8cf105ea0d246bf8d93104236dc4778bf50fa2181c30685731bba0c6219fc5670d3613b427988d7110a08dc4418a4f06d60dcc19f8a5d089a222e41887cb05d522162b381b100ce220e34d8a4f051e0d6a440c0210032148c053808490fb1cf439d821a8c3337cc1bb8df48bf7302c604810c8bd301742fd453b8a760e6429e85e900ba017c0d98213041a03e44778a508bd314ec1cc853d035a06bc0318213041a03e44778a508a7717a429d85671042230c34d8a4f051e0d6a2f4c53d0bd214f4031805f035a084c10685db0c3117a60d981af00ba17a42ed820d0c3303f453a80f8865b367c1968da0865336841948d9e863b367c5588da08633362c3088dab1b7e37446f38dfd1c2213044008e6710fa0d6430c86150c26367c6d08319063a297243fc61906b121f673186969043216c528450f9042143a3bdc04b01e917ee03181ae8bc717ec2fc85028b5b29342d6877b0bc62b942f5487b8d7e26d448c898a90f3086c416472d8e5a16cc0c342b593660ad243bc5e10b2a1cb443640c38186087243ac1ad00be06ca439ca4d197a1614438ccc719b906de03d81b683e73a3431640098f9a00220f4c1f303d22972393c3930e4d148e0ee852288db11b452643e9949a16cc3a183e890df215442c821a90db21642d9829a90bb0cc414182b90edd0b060ba800d058200c442e486b80620b8a434c28d0ac115f6671857d197a331a433c231150e08a2431c90510c316bc4a9485f817211f242ec219016211f2429c7610e9208b2428c8d70aa6188a427c22719d1139e7408e830a86139a3beccd30efa3352172c2e7154a0b92294c4470a5115de34d8577149d213605480ab043120d620f821d12d620d2425c69b118521263fd8e649037206c410847286c32a941b0484781121662422c8eb0b31210e50989d89083012c25d442b873210aa41fc95515ce253a41ec043099114a615d8528907304c40d64835800608b2419c28f0a65158e414856283a329340ea8a8103a120ae09883dc86370c6c52e4825905e20b423942cf937e0b3a298c8eb0a61208e4778a50903b241450789d890330d841b280730506086240bc0f700ae03ca3c0c639015e325c64a87810c0514d63228534902b0a3c22382e2902706b404981b090230a2417541038206041452e480f818e0872406ca4b0cee26642e2480b8f7e1b4a25eca530979202622382a6900f0a2c1ed447194a62844238478794a617bc1e2838909410bbe12d87b903a90abe1408c7f1922328c6588cc719ba33c417a834905de0abc6c086131b2636a46df8dd71ba619bc6f6867d1c0219fc70a868506c618c43fd82651cca1e1c73c84b91d1a18b4319478586f61e1237cc5930df1169626d878904f20a441bd85a48a17136c3c4837b04f20a442858e708cfb136c33e43598f12136c1ac46998b261a62315c5930c5520161bd878909b609e4148850b1ced130626d84c08c730dec31c4573852215ca1a4c291069115ae1bd82790ad633ca1a8c29106a11956148865485030dec14040af86f602ba2b8c27905220dec2b88de2868b0dec148827906890bbe13c829106f60bba157c27906f60a44157460986f609e430444f986f609e427c457f84f20a441bd857e86af09e41bd829106ae36ea136c27906f609b22b6c37b04f215b2401c27906f615ac676434f86f609e41a7434186f609e41a0433586f609e419a40dd86f609e406e44e986f609e42748cc88c77002c31d46318b2618c226ec59309b918de2c986368aeb164c2ba462d8b2618b2341c7890d0519fe3c4867e86c7136c1b1437989b6386c1bc48018f12394a3fdc7891ca91fde0a185ce873b09441ce47f58f2e1f9a3f9c21d081a0a341ef47f182ce05ac10c47ef843a103414583de8fdb05140ea47eb82e605d410c47e389fa33823bfca4b0a92153c38987e28efb1dfc3be822c8fd31f2c1d38a5c8fcf1efc361878c8fcb292c2ee87e395c614da3f0c0310d691f7e669820119a91f76188803305d11f6e527807b06b51f66529873f142614423ebcc0b0c9a30223eac16d049e08c23e9c251015a08ba3e8c27906f60d042dc84fe8f9f242c24e47cb861a0c3c52e442b83be077421587a786fa0a5418447a38b0e36b23cec78909b639646c58d811b2636bc6e08dd51bd6380470a83631caa399434b8e611ca613047088dfd1bce37446df879b8b0e36a234bc5931cf61d8c34b86370c5a1e4e132863309721e1a3c5c5df15e615ea005c37b18ca1e1400547899c92246c725437b985a04d46174279949609e42aa837a8f0f3bb417d4785850202ba3c1c45f087d1e062dc8c66807f00fc017847c8eef284448a89d8835706ac4a947758436) (q (ReplayFast.packedGroup 6 0x51420349299b321e8a38cc04b0e31249e52988570a2124962ec87970f19248e099840f07c51d2e670857d0b0a1d2a490c0cf07c5247627e8cdc9227252c58a894c8e373a24745851b1cb2187218ace811d0625b438d40d59b3e368406a831492230e5c52e490d8bba2b342e349078e221c541d24901870219dc13d48ff8e6a202a47eca4d04a2074c04681ce91f7035c223809491e707740d948f1836606bc3d5807d0c41025604a83e491d311cc40e42698abe09a2354c5af0ff2255234ec10902161aa4336868b0d391bfe04286fe89530df425448e783c2076c52e48e3810a0832470c69303a9237e3578a4a91bb29340ee813d03a1236e1848a7506091cde39b8739043523561988a4e91a711a402582fe87a3096c3dc83d091a31a2c2e448cf8d1e1722465c9b50846262a464c99914951fee67f87ab19f902be3fd80af118e31fa057c0af1929231e6438c89153a31da38dce81106a3a0a34ec69d0e3502760d6809d035d2316525879510192136529838906710aa642682a88883110452948c1843a148c03c88bf80c61d9c0cc80a6917b0f4c2e748bb942e1632356c7bb0bb21ab245ac5d90f1902c611d80b104551c364da83810d5e1c32458ca4b0e1e19d42e348a380fa18a2450c691136a252a44fc07b035922762a7862284d31f14134489b99a607f466a4899905a20bc232488b84562a2c118464180e615da31ec6410c7a334c66a8ccb197e2a7c65e415f8c46057c3104683847608d20a0c131028119fe40f888a885723ac215437986f21a0a1a4c3790cfd0bd617a83488ff702bc64b46838ff61a0a1a9c7fb1ccd0d461a8829106a6362242ec3511b0920061a88d828983130440043639c2e0d8a36ec5550db91eae3d58a4a878300541e0472780421c9a3fac5d90fe91a8652786a0801326e400447cf8f9e294a154c00d05510cfe08e833e877f0efc42e4835884220d2139c38304e5225e398866b0d661722301c6390c0510d62d98434912b021407c472b88a61caa449c81f110a222a3c5c25b04a21e2c52648918d261a440eb82511499223e417882d04352236507849c81f703ec54580f48ef7095c3bd488588a2113452e4881816e172a427c45708c21dba411ca530a5a0ce23f4c5e70f721cfc36c479d9c2a0d8a3c2c91b122a0ce23c0c16b0eeb012423e476f847a08dc52e43c187821dba395c40907c91a9635282188d3f154c2aa82e28cfb292c2a5880c8cc72454529461992ba1fe44a74551835608b229dc7f90e3a08b21ecc3df07ca04d422985c487ab08ec0d843d387720eec10c436b894e1a7c1dc8218867f042c084872b0ee90c6605b80b904310b5e33e867e80af015c52542af8a460742152c619149d08fe1c48a4e841b03e453a80fc8333015402c81b081e337f4075c8011c221302050cc870332322202bc4f7067e1e0405080eb0a7606840d384971d8612242798217047e08ec11b8213041a33a43578821103e3a54461839905ae20c46328bcb026a008400c8c9b1c1203c402b8525054a0f641e983d5133210a43f485c4854b043431185550a9e0a94214841d08160abc4778a50855f091c40b804b009a26d452885470d22286c427822c854b39642c38d8b1aee15446548785110a329465a82810bf62f7c19a8603054a328c6588ccd0afa33d419b83511b06365c6d687df0c76190415586550cc220846db8dc10cc637cc1cc8ed51c121f2c35a80cb14ba11341728dc71baa19bc33e867f14a223bc6ee8bf5102e1f44025860518ee33742dc8cf109f20bd430683490ae61e72078cbdf07322f2c4408cbd01e212fc4778a5081e332a463282810bf60cd430182a5194632c440f85871b1635dc2a88785110a329465a8ccd0afa33d419b83511b06365c6d687df0c76190415586550cc220846db8dc10cc63a546f98135048e3b5463b85b90a92180427f84d70c0e18342b9831901e210a437683d31cda3964157882317e90c666f9881f0b0e362c6bb855119521e144428ca5196a0a042fd83350c060a946518cb1199a15f467a833706a2360c6cb8dad0fbe18ec32082ab0caa19844108db71b82198c6638cdd19e20bd41a48d7f1b2636a46df8dd70cde19f430886131ba637b47008e1506c61fec3418e951b920c641b58dde909f1fe44a647e98f96155417344bf809612fa3c0c0a110420cfc461839900ca016c109820d01f223bc52846d58daa2932050c76700c6028403c8a4e8ecf018403381b080c7017403181b08dff008400c8a4d04a214922b3c6251592189a1c0c7130ecd030635c879910fa1e32050c821067e20b441788c3073206c44408059149a37240508ce9109e1ae443e822101f21e6444740a190420cfc46181b100b222042768cbd03ee07fc40f88310182159c1c08a710a760e6409884f30f96297422682e7014202c452888ef01f603e4026804b04b62232060c821067e0b5c6c5881f0b0e35dc64d8ca90c761f7c4618881197a18fc2a882ab0caa19846db84c3149a06c40fb81ff00b237cc1cc853b18ca0a040988bcb0bf6122476a8e09092e3b0c3c0881f105a0e6441884ed09e61f2c3f487e10d6a1134060888b14a20284477821901f603e4121804d0096096c13786fe8f032f7c19a84f709da13cc3c08603054a3a543f48ca51946113465a8cb11116332c2be8cc707b233d466e8e59066e) (ReplayFast.packedGroup 6 0x1c6e04382188ba320d44a842938e363a0a021c043022603da041c2930ba101ae039806a80db020c0364803900615ca53fc41b0833106410e4a2994523a024fec2d71c0227f24e5c10d139529e64438a788347068c0ea4059839e01640ea49ed942a27b253eccdd0c15281e50381b494f725ec4be84c894f322244aa43218642148a53acddd1bcd15ae002852285eb15ac17a4a7391de230a538c389067129be2d7895494db0f4c19c4a6b8bc2179410d4a6986fa087414983068bef1a342fb4a6787121e120c2c1851299299627f860494c70dfc33f460d8c1213f4306459f8c5a18ac2cf4a618c5a12e252dca410c2d245e50d87fd122e2282110c221039d27566d589d494b317e444749a78d86269a503ca5519b91d7e6f3875f140d16766058113181112e626e862b04ca167419d84b905f5295e6048755822a1d5252ac585197d290e52185728a9b3a0474184d70842107c2a64a4984ba03ca0f8c41f07c907b66698cd503e207b41be4a4786a639e2522c5550c41290e512860c948335dc6c585870c2505460a88620906b25b441a4a3f9b2628c251ec40b07bd28ee43984fd19b928e6126821c946f33d419b4a3599222742408c30b102128ce47381b0946336a44ea4a2b99ba28aa190c32111cd28be30084fe945b37446f3439d815a0e7215bc30b056d28ae6c98cf105ea35fa514c9f91d05289e27f8cb2944b13fc3034a238b3a12e2510cd811b25287e03e81b0942f181c4cb4a0b81d635fc6fe8d931bce28266d48a0793aa37423cdc79b13a915460a6855093770594002885290e732cc439479390923b0c3c94873997a21cc66389ba940b33c417a49ff89fe32cc663406d80da172a4fec79d0d0a21243c9ce791d1a18b43c949fb88a6262a3aac11714b91bf63af89d48adb15b42b945518eaa15422c9c68510921bf42c949f9883e108410e49f5806200b24f9c0ad047616fa44bc68d112d27c626385ee8c27184430949ef82921c1a1e7c68d079d054e09a8152939b1fe44e649ed8f8216324f5c08504391d6e52584790eb5142e28584b90d3216724f3c1310b9d278e09a85c48dc31b841c046ad8e7e1ab24eec54b02bd275e52586af133222c24e6c96b12991b96372827a8ce7292c38786730bb9092e12582370461271e5018a5e93531a1c4b68950934f1ee43c6496994961c4c2a7853692930914447450192d6140248ec5e70e0505460a8862483a3239c0e8475f9b1635dc2c3875e8ff71ffc4e247d18aea1e4a2cfc4dd0b3a167a3cdcd8b1b02364c3cd41fd91f216320b2ccd303fa335209ec13d02c91e264a489c70c491d3626384a6807700bc01d414b8296187a38dc96512d2297a37cc9cd04351a5e4b5822c8c6730242fd897d0439167e13284b90e9913067368e750e350dee31984b886b3294c26385ee8523269c64d891d098109e64d3891d19361fec1ac829104f20dec2cf8e0c8bff26a434b45a5993624743e8459393521be22accc9b123a269c3fd85a48a17269c48e8c9b0ff6142a26dc9a7193624743fd859306f61e2426d829104f217fc2ac4805934e326c48e87fb1009184e4d386128ad7247464d856a8ccb269c33244c3934e130a2b8c9a7123a326c3fd85708c13247464d860889f3247464d84f88aff269c64d891d0ff615fa136c91d04d915b648e8c9b0ad9200e48e8c9b10050d3e48e8c9b069d0d0648e834081bb247406e44ff993613fa274cc9b123a13a231dcc9b0c75002e64d800b194e32ea132c9a904c912e64d484b893ab269c6df49d3993632924e8cc9b1945273e4d38dc0818b0bac01c80c50a452736281868f129500ee01d847c8dbf133436f476d8d0e257c4a846e78eda1b9a4e5c08501e9271e1c382e2938b286c45041398272173a1abc5e70f190d1664d89a7123a0d1430989ab06ad1e4e4d486370f25270e27e8cbc9383001c52e49bb99be32a430349b783f22972305c60b05e926ce09881ac935f019402780c2935b0df435a4519904e14624d5c31d1b1526a65288ed5143a3b5a4d3cdb5104236da2becccd0af925263128acb0c5107f610081fd04391f8e5268cbf19961f8a374cdfd12911b8637086e9035526964248e7893471554171486b870a21aa2d0c6c30b41267e1288319045d26361c2898c81af0a3c06b49978c1a15ca294c1a514a21fe441f85d311ca141a019c21d006614a24c8c28f07c915562aa8a4a931f0a3c175498d80660bb20dcc61510fd067e0cf81b9107d06960d281bb107d13ae52887f9107e06ec27546f191ea1bc22eaca510a0a2c442ea498988c60aec17f412b826204aa4c3c52303ad0cd619a891d97922f2c05d41b59966331c48e419d833a06d441f49859002365a4c1c7310e66086a0fbc37d03ee1f2a3ebc133035d0cd619a80dd0fae2fd235bc16d0d6d1b2652585550fc9172636485c892a3254458089528db729343e286da92fb00dc02782e692f700ac01382e692e30a2c1f2496f843a0a341ff43259b3e0c946d0496385ea3374678494981d639824a3c3ab054524fe348895680c3175c030836489831fec260837b052209e42cf8e1285eb1fec17a45738ff615ca19bc7fb066d193e3fd864e85571fec15543458ff60d121abc7fb06ad24f61d583e4926f284445049318766111c21f43a3849e08a215aca5107460ad2496c23b1115210e42b88429257)))) (q (q (ReplayFast.packedGroup 6 0x20de418883680831af402043b584b62bda095c3b5025520ee1cc883a8df71bec6f94ac99592292a446c88d14a52cd64328186896323d44d884b0966716bc1168afd8ff220fa2c7c58f15f92cbe5978a529663111c01c4b2f88ca11c24c3c799130d1ea64d089e10f5120364068a4e965b2414446476594a2286c3b24a77849a16f233ac67504f50c261838a7706112cae09a844487230e442e947a98f52170a594c7ab0f3208ba3e8ce891d821f42593c7ab0fa91bee6fa82a50df51aa60938123136a1aa2350ca4f051e1a82592c7670a5d203614185d68ca31944116468194961e8440646698d0219a2591c079035d278e3d589e291a7239c0d9430188d2012c18088d29643292c3cc86ab0efd261e52586ab116122fe4c38a4c8beb133445f407180e217d2475ca5111d6283c3ff88570e4120de156883705fd263e223898e8a570e642958a77060d1a8e0b381310d4528be63b8a4b18ca16e451740fd81fa03dc52880890732284c42b8598913f08ec44f44df923226d426f4ae595ca141258fc8a5115a297a585c90316151d863d0867282ff05fc3b08996963b09e46e440418e8a010258bc21d05160ffa34cc61d0d312c562748a0495af288c530867115ae18aa423c84701f92c4e6ff80ea96230a0c14c41d983ba076247dc28f11f514c60af8380879b14c45284027806e009c07a432391de0f320fbc1dd03be07dc191832b04392c3e46e8b09843a0df414a88da80bf017c58445cb8716172a586c0610a652bc64f48857103929867368e631cea13047478a60955b2bc45294301955a0c02585c9b513151dd610c840106c31fc43ba435f949e0d841af4b09949e019c1b08a728e9732c43f18ccd0e952c1e3498691039d2a0e4df8a8280ab015407d806500ba0d7a02ac05500b60d7a539c06700be0d7a439c5db14e50d9e1478366827b0874291813c89d30cd431c8c7f146a32cc274887305e92c16399829a9607294c1d5833895ff02242e04a5589f22952401ccbf10050a4e1498e809493021c5244afd8b4e0a6a557c301155e0c1a57dc00d071201cc2e54abb94a223bc55d4af98b72292a57bc0890c6a03ca51dca5310ae14e2493ca53141e249a4e1c1a911151f4e52984f7067113fe11d87d285eb0cd431c8c7f146a180427f8a3b195213e417a89c30c152bce3f589f295e3133c212440f8266103c1ef4aef8f7e1b62576c133011e0f6a04cc0890419024605a88da8117023c1ef80910116063a04ac09507b9023e04c808f031d2bae1e488ce81470c0c05182fe880f0a542034ae9941e294241dc2ad10760bfa18dc145149901260248218862f14d42b34203880639b20f0ca4d098e07840e941f586160c440fa41fb942a19220fcccd319aa080c0b281f9062e0c6a0fac1fb03e92b96156852a95c713341cb814695c30a5410e4adf8f96110c17540758a4601d410e4ac193962b020e0c1c103652b6e1388a5c916b1e6445a49fd808a0c0a240c399090106460c88a5c925335fc4948d9913a6195c6f586650cf627f256cc12f026e1ab256bc4771d1107960f287ca882b23bc2f985ba83ff04d439d88ce83f707fc0fd821c84c710541314a898a5a10fa0ecc13b03b10e9e1de8a88820b04141d348bf898e110a03ac075117d2b562d8859895a70ab43ff830495a30ab42544acd949a133c0a281ce9257133c49547ed949a133c3f64acb82660872438ccb110e22812564c6030b7228d2562c4f7015a2b12563c2ad0b31238e07f88e2958b05b412b86829587337419b4a7f9816302408985fb14fe295a549c80115252b06089821c82b70cd40ad4abd8ece08722f6cdad0cc915ee4cb8585064d05fe19386090b0a265a0adc603146905365268691029a15ec2f6815b02fd2aee2da85c0947f362c2c38a3e956f1ee43618ab0943323b450c87c70b1905fe4a981ab02fe08b255ac00302c90cee19d82fa9567170457f850495631e5c1ab4a5794ae302a52ac60b14aa0bd21b1cdfd06c51d863b08556955721746cb4aa9809a0e6a552cc0b0a2630221a5c69103550b86170834a95071a445414aa38d0e2532550c3190b7d2a7e55e8338953b03743004a958b56190a549cd97152336b44e94a8f9bba1852546c95f08792a2e03d81b0951313142f74277849209da543ce631cea3a3c31684dd06760bec511862b08ee3a22542c03b04312a0e50d87ff122528ee6548cb10c0a28ea540cded1c0112e674484b8864f32a427c89971386200a190c8ef0be6230a0fbc8e7064e0c820fac1f703ea1f2a538c021010a14921cfca4d04ba0e7a4dbccd319aa080c4db48bd9132210a356c01311790aa6009801505511a763cc86ac8c9f04743a0869c82830ebc0a042c18022003c16043518c9e0d42155c2ab06a119563278654939f0aac32a433b84ca0cea170c26505c119964e78664940f273c6eb49d3939e3752057c0af13a50cde67b833693a3324c4e848e990ae23a2306c60d14a527c64f88a52923b02ec48e42b5899e0ad24fac8eb0732012c18148ff8be623fa1e0c01107811c9e00f872690d3008400e8868921302ac4fa46f18f9a1bc2465c45311951b7609a86dc89c31cec484868f09c121ce5038872836b06d4439460d8712127a2b9c60d0ae520f641e8e8092730f4c538483d9d0624e44b6843c88db293439e85b30f7211b2080c1011079) (q (ReplayFast.packedGroup 6 0x10a22d0c9150b4125c64b88522929f253c58d894c825f0aec09745818e2616024d6cccb19c1269e2ce89ba930f2b1c46d49659186216444747cd8f6e1f3452f494b945e285a4a4c8ef0f8a16d429a855b0c8524fe48189b512a51eb63d6878c8adb32a427e856c925316bc4ab488d936a24fa256c99909591e8e46688c28cf726d423184ac8c57223452942159b1621746cb86570f46130c4e98deb0cf60b5c3428e010f3a212473c8e8d0c5a13741708a230c563a2473a8e6101d637f410a8de691e711cc2c748898b1e08b2443c8cb0605203642b885b06711f0e6f98df506da270458f46ff8dfe29323c1c7990f051e9e2da88ef07f91e0e35c83568ecb23bc3b2472d90b22b52305ca53099e128a304c87d134d09fe13f80828a73261c52544499be60db46fa441588e6249a1ebc37d08d227f43d343c18332018c3bd43218f76030218fc4cd014f11ac0a3405f949e1d9c03c805f014d0bf61858b5685f3293c03d880c84fb27842e140d59b160354330422394a61d14493421f94a61d1c51d42159afe061a0fec60909fa182a0fbca150f8626c40fe4187947e3742013c027030e294c1dc83bb063107b60ee83d683af2c7c6fa41c186160c444604187830e02da0dac9b50ed9061e528802710ae02e41e985390e8e1d144474181826623ca034c6b91169009e418802700d229420aac13504f504be223878280d3294c51d87450e8e223a013c81f064202b405b80b9149e089c111821f017608541478273004e08541138321016e02e40568bf504461b0c0aa882e804f009c3cb86c313da2934528818110420e2404688c30b2a1ccc0c3858f02a218845588887111215540348089149a124428a8541063e26d448a894a80d3128c5a684cf136a06d448189e70d2601a41ef8361025d06d64da81871112221c044828f16c6252c17381f71121060641689ed149a0ce425387690e6a215c50e8ab1118626d43c28af10f5e1f0441788e513b22d8c1ee83e505f204d44b2804114f22bda097c9cd045902361c48948804f1b0c046882f149e0bf419c882d08e6293c0da884b07320dfc14784a7143a29440138245136607040f6888e804f08641e08299010604bc48a8a51094e28742398a4f04e60a3c0c0874d099a009c0e38a1f10d9009e13e828f00fa0a6c04481d703ee076c013427d836207dc0ed81c3004d06062368a50825f137c447408d825e293c147838913662d544f38131149601f40d98799011a0604310412f867220bc4168473149e0a3c2eb806100fa292c3cc827d0f1a1884097855513590bf61c4834313650b8e0ca8a5c804f148c442802705cd075e0eb8693168107b603e886d149906d6410833910ae29420c0c37d0aaa0ba2097c12f05f90556528869b149e0a3c05d8a4b04fa0914171869b149e0a3c5ef8dc916b2114c22381550aaa153c30786b5181606044c1882c83033194122886f0f3238243c689e701ba18e4057800b159232dc31e8d770b4a32cc2be865506223a54122831f1cda1534447872d149a32fc097813f03da06d46ee86fb18ee0cdc2dc8b4b161618244008ec31cb224a20aac24510de1e6446c88cd030214dc2e288c5026a0f7c2e784150d2605544c1882c82ab1e3418f81891166223c2c785950c520554116844913992d66527828f0d3e1a0441542e393662d544f3813100fa06cc046837d05d620b44478b5908e60b8a5acc86d149a07045ac85ee96c7114c223898a9253182c494427d949e0a3c10c8389067201845ac869f1066231413e4b59922a16da13ec27d0b1215a609983e6882b287450785ee864308541118227149e2d6419c882114a20c8420a882d105e0b8c2ec8a4a85c709cc147869b14a6128c4c1887d149a13342b481c1109a009417186b5089a0c341be813311a507064f3813103812d862238463087d2d7e42b887296bb0bac1c38b5a8f132bbc3c44b5b85ce15542bc862296b32d643a38745111d2d66525879901761f9a467c503119d0f3e50e8a130bdd04e63988919079d04be09781388fef0a8c147896107cd0a3609887f683e30a340f84b5785120ba25aac13110e92d4e010802305760df414a845f11b52a8e09a8444829f08b41c0814f0e0d0e6e2ad871307350d864b68aa2816728742f74031816600c41b0432394a216d450d832296a320b44178b4f84de140c4c54b4d94a6133452984f30bdd2d2e3578b49922a26d44c542678d5e26d44c542418482099a559cab314a12d1e2de80030df51b9e11686e70ef22a2a5a2ca4d143605325a1c07b10252d064da894a8c9b302c3268c08967f0a34094835a967b294c1d58aac8f4f1e9c10e4b3b936a0aca57ac7f109b12236507888d15ea144259cc0eb151f2a3c6ff439d89fe2a6c1ce4a9f94a62a7c2504b37963e0d7a593c6af1615110650e8440962b0974025818e95ef061c10d4aef8aaa18a256fc03d043128be19a8a2e8b4b1694525440f92462a9c2074a1d943a29420aec16302ba177a3a4c4fd0e9229324d1c2bb13452b060578c650501295615d8ade8cd3295417a464d8c9a2b02274c10b0cd10d3e1a784e886c300441b04aeb82122baa56cc34f162929b65368a52956f1e6459347618ec2292a2ecc5d915dd0e9e1d38a52950f003c56c49ed8e522ada4dec9bd13d929865438a608d5b003c35644a394a6128a038c33300e1) (ReplayFast.packedGroup 6 0x97c18f49278762249a42dc5e116691af63df86bc8b4b215c42d412f875204ba162c2c514690ebe1a785a4851b0ebc1464031801a00c2575c10b15d50d3e19a834e82a7000c58b87ef08a6054a5ddc9b50d86262a47bc4c30cdd1b4e6ee8b1c84c3132c1308146873f29340a2839e8b8f292c3ca867713321ae42e3849b0dd6223c52c87330da515762ae864711ed17fe26680a68b4f39647618dd31bda38043ce88490bfe398407585a71bf92ee62a78628976f179c3654a0786822e4a0dccdc9037107960f2837c935721744d58a06976b302c32c8c089247248c58b4bb39b02364c18e4bb18b0e184a5d7c243111d2eb666a877919a50c9600c801b0649169e6ee8de68b23169c2c88b048b271e747618592908b286c2d98844830b16bc446417d82fa06125c9ccbf17262932513c24f004e08d24e3ca27167d082610489c6975728c450343f587ea24f25d4c28f00c12e9e5558b94974b37cc1ba8df49747114c2e24ba19afe274a171cdf31bea28e41ba836d05c5030e527828f173a263c598806101852e4e5138b92973f289c5324a6f8e4229ba4e9cae513a52a4e2c38a92857f0afc21f4b9d949e0a3c1b24b9b804e33a25ccc3d307c929c6526801914e12e5e20688c68057205c0154a43949a32fc27e8a42972b161c548487189fa21c25c9ccc7172313f44b147ad8f5a03aa5c7c4cb098a2972493c91b124d25be491896e971b009c25f4ac19afe2b025c5c3b10f5d16364d88a150b192e264da8b50970f00dc07e4475942211d245dc9b111752e1605b806c953708cc54d822e93d729344f588be970717b44d58664875b0cd45648c66854f08641d68131054d2e062dc8a9d14491f5e0ee87d6965b31dc59649d39522274c4d5c9ab1b252dfe0188218948b111c4c782e50d3629125b2c44716c915e6185857896cb0c2c14582e6946b05d401f497180ae2d92467c4f7076210fa1fdc82f119e223a1fbc1350cee035a157c29507f60fdc157494d83be10344b848c787520f9234bc94d06c21a5a19ac335146a27444638600945728ac5184b7d943a133c4aa4b7b898e13343e5464b9422192a5bcca6512c628145bbc4fd16c12dd64da84631315055e0ab850e96e70e245b749ef94961c4c4f787e48c0f181c3f14b7194a613dc3054b6f899e24925b6c60114492116528885910892d8665e8a2496af02242d98a4d04a2073a15bc28b056d2a9e1f18aa707bd203e4c88095101d2cfe5268cbf09fa331c56140dd81ba28d44e888c715392cb65b58c7f13a22b246338a9c82b7292c63285b902b52b1e31d8ac685571814303863d0fc60aaa4e9cdaf13a5281e6d78a068ccb36bc332485d9b5a281a32bc85d0cad2b9642e8d989003200432b4ac19002366219bccdf066d281666f8a048e8b2b0465a4639958232da005cac1001502be0578cb48c0f02bc65b4605815e002a2d2c5a50c09180e2d28606869f16946594335866a180a168c3350c71037606e860283fb0d3c0fe42cb85960b4235ec7310d791ace359874495672d5c529485b90b6294a3d7c2bb16c11e4659f8a4e8cd30d3c334478d95662b920b4c6ab0f5e1e443c6412d82d204b253bcb2d14a51e9e00f8a768cbf197c52941ed83da29323b2c7a714a113a63b28a50895b242c25640b3941e02ca018c2bd0061047608e84e88ed30eac3b44aeb8e822baa53cca7914a51cb652888ef0e592a1e0b38a86958f18f456342ab946e0aaa563cac705552dae06e8638935b293465f84fd13592bee07f807701a52436394810b0d6619ac5754579851615e22bdc73b0e7a223a015c02b043915ce2b98a4089f313e42bd4847921a292a0a5c01315f505260a4814a85a30df4168809486ab1a341aa40f7853203da415c247145103de07b8399108d029e1308397014d200e1dd882a8af715ec4014b69851e21aa2cbc9930b2d160e2fd859d0b06155a56bce591cc21d8c31684dd15ae0cea2acc8050ab23a2a34cc69914451dae1ad876b0b812d9e056825111c504de5298389067104060568100825b04b409b83c50b9d112e29b813508960f7258dc0350b892a3e58d8a52836f04cc29181b68f5b372430b8a8e8f1f1ca43c787ac8993154c0af431d947e0c74518404f80f606b2015c02b009e13225b2ca5307562ab24eac0bb0bce08a2492c4f7077a129a308c4f715e5119e51889d5135618420a3c39708ce051a17cc2f9149d1a8652783850d411af635e892496b300bc10c47a391ca1e8a1aeca4f00e60d72284c50914a122d615d816d16c11d163a287bf11692d5e509864b88ca1442313c64b0c4d01ae05b806a96ab287450784a296830df446d47798ef2078c52645a384a2117c1cb84d30b452c7e525899904f52c6e1de860a9617362c2c3866095ef0a2c10e4ad5867a37ca17cc38505f11b163e286c4959331dc2dc8206958f1d2c51b4abf8a6214da558c7f10745216e42d8a7989422afc21245c98e76172253bc01900422302517ca2f0c0d28e653b86fa943f292c2a587e483af075c6f9484594a21ffc42246a7949e0ccc353465f875617ba32bc6570cbe26ac6cb4a178096118c17f4601866a180247bc5b511ee190a4fdc9b50d8627ea4fec5fb0b3a28e42ab420798fe28d20dec207037a071452f49c192360ef441f47b78f6e11ea365c7b90d9502f64d78393017a0d6a214ca5d12c2))) (q (ReplayFast.packedGroup 6 0x21142dc8e951cb231dc73688270dfa374452d89150d5e20b45a4899b0b2e20bc4138e6d10ae3a542f384730f0605a43e081d71c121e8c1498ddd0429296e6748e0918ca18045218a410c2e19e43ce89a51bba167a405cb63106220ca2cfce590c7e185416b8b130d2a398453087631cea21fc2cf8df31bea0a9474488af062900d640f8ba919d2292c2dc8ca917be0eb465882d1015e1d2c59f863b06a2195c74a8e5918ee35dc2c38d7f15ca21146e48ba1006a11dc6328601148615bc5188dd11c12209c6c58ddd0b8d00d652585b9175235dc6bf8ca917be0eb465882d1015e1d2c59f863b06a2195c57288451b922e846748a511d2a396463b8e6d122a26d441386fd1ba238244c68e811d0626a42108b4718ca19bc30082d71486296c01a429197be2fd431e82790522202a591c66f01e20b5c59140358cf21e7472c8e6d131a3a044d289a900692ea65bf8a50952f2934128801f00421bfc54b89ea96ff245410f8223111d2dde65484d715f22ea2422c5870bd9048e6548bdf0c022894091471f8ff6211428146138b0e1c7c309433795862ddc19b4b6d949631942dc8b6c929b179c36c427784ee293247ac447149a0ea44a6838e8dd3379c3748e591cda153447a4a1f943e086a591ce6116fd269e5da89a695ef111c2fd859d15ee2e5a4f2ce81062a0f1c0bfc1df1645048e0bf812313c92f060c088c094df24145374bbd86620ccc3f54759888e1d625d9c2a115652ec640287d19d1a1f42405cab510152ea65128749132d2ad67318a228c27290c309463d8b3a2ed451c43719bba3724527870b0c7a37cc6fa8de706e237445d98997156a2bfa5bfca2310170d4c4054b358aae180a32ec64f0cb92c9e23c8b1e8b8f18fc6f382d70cf21e74424863106760dec3168e8d13a239842e38b12963b21fc30e4b1787021b7232ec4e30435141e32e850695ff265c4f288530eca2fd2530c69514c128d61a98a0d9cb22c4c7308a2315ae21fc2de8a39175a167458e49e59952265c4d384f8931b377431f8de70cf22c5a1d6c2d1075924367468e6111eb39d43e8c8490fa100c6018862b14a1238e188898c801328340044369843a11341b440358d2a28d43188e811d060b84210803506f518ae5298857122a18aa344c6310d110f663ce89a50cde03c416b8e610d2a39d474783d890ab379c42a48bb950221561b184b9934a3a34316866f01e20b5c73083531cea12e2407c3d30d45064e226830f0325156673080eb8ab203aa3e4c999164d1ef63e488f51175098e74a862c83cb07ac0f241938326098a3dac45d15a50b8e6bb8ba105c50c8e528885506451e3e3da87c914bd0dbe42b882116790db61b6836e8eef095c25f820d07322bfa358c6e90af10d2631f834886df0a3c284837500061ac21b4c36906de2972394c999133a114c5864031949e00c412b80ad0d420cc419987f1047608ca358c885101d171e5d886148b6f39645e645799cb21ca2171c6fd05c50e4e6e880ff81fe3a0474184210c7e0b5c6f386790f3a269434a80ff09b63a0c19d896d053600d65a38bc08063292c01a88ff006a1cd45288a4f0b8e207c1c28031124e0aec22385790096293c1478385012a20cc1c98077004e2f42018c031006a2434528873510ae1ae448a87770b2e179c4f289df0d621e3c3de83a5105e21e446185b3037a0bda018c9151476009c5268071049e238c018883107a616dc41947d992360eac3ec49839bba2ef2436c66f15020d245d4480b8c622cd2344c68906751ca64e887630c5a0a6c5e2833a83e739646f386790f3a2f1c4d28e610d2a03c426d8df505c222bc14d831503e517ce14d833a85c7374407f419185c6000c0c843d989b62f2207fc63f1bce0b5c33c8792806b00d42f9882f105a260c4054035949e0e14147803500ee03fc1ad805b009621b201aca4f103e0e145298035149a01c4350833110621ca41e987e107b20df2436c02709c91ca6418881f0b8e0cc45268071051e0e1435c87951066114c1ec837d05d21f8458d8389026a04fc3f885ce87b32a1c5bf40358b8e293c40f828f070a1ae4529879514a21ca419f86a106660cc4418886d0fba01f45bf835b07762a1c1be821d05d2031c01a83d890d71004435486d94b221b44474bd186b6016c2724bcf8e161e4e342879d0f252f367308bc68b27199c38582d70b252f265e482e0946b1a5451a4bcb9ba22ef25e4c62d05352f1e72c89d10ec618b414d82e1178b13745e1c695109211dc7364bc181e218b47308762977f39844e841919be637d437d837506da06425dec63f1bce0b5c31e8ba98d0a1e7431889a5166b0cec7468688962f0b5c3ce8685134a28d63188e8d05c21a26316837a852315fc6ff82908c3b1874745435386a61a22511c3531cf52126424868893a3212473d46799bda380a31fcdeb0cf118f66f58e028c0b181431f463b8c0a18f2005c00b0c7918de31d863c8c633b04318457d9d8218da1bdcec106f5136e761863085f73b0c31b429b9d860dea132c07d053503ae26d8745050231fc30089d1196215f451b8985152237ac700879d109239e466389631afe364c5188dd11bce37f40758e611cea3a3c2ba8a23001618f432a88010986199c16b869509ba0bec1328eec855f0abc52641b7803606da325c64b14a5017e0cc806300bd0c7e5d48a4e84bf) (q (ReplayFast.packedGroup 6 0x39647048ddd14a228e433382d70a9a35dc736856f146226ac385879d104e26945208e8d1ba61ba200ac035149e292c1288b2914a200041618287002a1fa411486c7103e173200aca4f050e00d452585b919522f7c1d68cb118ee0944632860114ca2ca45288a0f09fa32fc1498a7d002a207c3638ca917be0b4405783ad0e9600d45278a4b0b7232c463b825118ca180453283370c760d4427e8cbf052629f432b828705862ca45288857141e2fd47048e6d1cb235dc1f18447101235fc349868715ce025409a8ae517060d2c5a385490ada15bc18e89ab095e245404a8955087a07c41cc8a7b13d5005611485bf13aa1aac11b823d002a235c2a9881b0992112c0ab894c802b00d416189b519522f7c16880af075a1d2c5278a4b0b7232c463b860114ca0cdc31d83510cae0a1c008801514a2283c6ee8bf51c1239b472c8d77088e24c448a8d7f07ca0254215882708c237245728b83147e274c4d4856d1ba218fc5a38a411502379c16b86150f3a03c443f89a51cc21a543b184c10aea1374170837b0d3223541e480c28b9b1a44507844710120f944da8135139a2bac2a485fd070208b4384896d0ea617322fec24709c620cc10d869b0bca27720abc1570dc10f261bf84e682af154c46b8a5110ae283c48f83c90992188c310838100fa00143eb804307320ff40ab43c98bca0f22257cddd0e161e744d2866705ae005c0088a510ffe0a644a08a4107123a0c6e98de701e22432225c44b108d0f8e01a82c3088e26d41288a4f14962ca43638809026a15241438a5110ae283c1b082ad0ffe24545278287006a111c1f282c3136a273404a8953135208b412383c706fa25ec21b830486c30f945288a0f06c21a5c257843d048e0e6453d83c793f20f8c0f88aca821b3a0427383c70139010e0868043043916de7368e59135618fc2c982d703e516b64c687228a0320ac4f24485864e29021e7ca4d04a2111c54b88f5079e2e5a086c10d112910ae6058c090bf61674329842b07ca2a9c1458aca885717ec4d4883515fa155a1e4c5e107910f3e04382850fd50d2e2ce8557000a27aa0cfc7f9033e140212ac1af03621eac5514035903e2f7c1688ca9015e0eb41a58ce9158e1d2c51b8d77100200d4529825514a23a5472c8cb118ee237c5278a4b0b7238246ee842b0756197c1e7880d18ca18045bc8d7f15ca211441386fd135618fc16b85ad19520eb465885b918ee18045bc82d1015e1d2c51b8d771afe2b9437e89ab029232f451287130e1e2bfc2de84848b5b0fbc2d3c991154e114c0aa44859482169a215ca51006a09541a58a4b0b722f7c1688ca9015e0eb46748ac70e9628dc6bb88011d2a32c463b842b18ca362c300898516f221145ef82d1015e0eb43a58a371aee35fc5728e091cb2377421586fd135618fc16b81f30e161e742db872501e107ce7368df3054a1c8c0f9442b90521c7a208c23d0f950dc648d8aa686970954153c7b914961e0c2bd4255903e00d45268ddd17be0b4465480af075a1d2c31d8cb1167e0d446bb88011b92130c0a485871cda32fc66384fd14a23a5472c8e09104e362c4c28a9101fe374437e829314f905262428a52806b207c52888570292095401a847719522f7c1d68cb1054e32f46638a131d2a396416880af0e9618ec63b8d770b0e195452585b90d5e1fa46748a371002293c6e483bf098637746328293140a2e8431f8e09104e0b5c6c586fd06e237443ce8de710920d2c09a8131063210440d087ab19a615244cb8a410c2a28345fa87c5067910463f486af045e096c19e434b928e114c5a4433d8d220fa4575888e84ab294401a814f947622620a4c91514a200d450989b50d22254c1a58917054e0cf442b882f1432119442181bf14961abc5a58597168a114c4cd825b0f661c041d288cd118602ec2f08b2904360fec08e81350d9a1b44383814900fa17f40d785ad029e095459b8a4f09321fda0a4c61f0292194219ec03503ae2942153c91508560cf4527803514961fa44138a510ed20ccc14786af11aa0eac50989b50d222d2c5b1872b1062264440182a7081610441f983eb133e011c4ab8ad305fe08dc11e830d122110ae01a8a51122a20bc48b84651086284c4da869112a606fc3fd8d8b143239b442b84fd1d2a32a45ef83ad19620b44057874b18ee292c63285b90d5e1fa440f8b4b0c0229942cb8ce91aee266c5618aa5158e2de458589850dfa35fc42289ab1b923744704842b0bb61edc3d18a5e885739645fa84f91482185c33c879d134a37742cf433d94a200d442b8a13122a144444c42ef913228ea0ebc857122e24544178ab2806b32a45ef83ad196232fc6638a4d09fa00d40eb8a7c852731dc5b641d797be28ba01ac81f149a00d45258ca917be0eb465882d1015e1d2c59f863b06a2195c5288e5918ee35dc6bf8ae5108a293c6e48ba103ae11dc3b488271c1231946ee86fd0c0218fc6e882d71bce19e43ce88491bba382441383ab051e1abc2dc8a4d1d2a39646548915136a20bc5a48b631062251c1fa893d026a0fac149882d1062283c48a84cf10ae179c23980410f461e0c0b489d9111e1f04177870116ae10ac0e282f6852733a45218a410c2a2c4c7308a2315ae21fc6f982a5067a20ca0ebca5119522f7c1d68cb105a202bc3a58b3f0c760d445258d771b922e8432b8d7f15ca) (ReplayFast.packedGroup 6 0x39b45fa85871aee396463b8a4b18ca0a4c2dc86af132e2d8c520842b1322025430b857f13522c4c6ee81f88123048c5fa8a0f136a24543488953002a215c417891708ca27640df81d7092a13b42798a19103e05342c38bdf05a232a405783ad0e9618ec6bb865519d228dc40088271b1626142f68e091cda3a5472c8c77149e3724525828f152216e435782670b2e31945b1899b154a0c9c4c882a303e2025456c879b14820b3c20b841d026a185c3e183fb012219e41b184b909c6135a0a6c82f10ae26d448a8a0f149a075c48b869108ca125c24a895313b206fc52689b5149e292c14786af04ce165c5b1814d133620c415187b3161a04d41d283fb0bc2212a04ec07d01390a2e22382bb05160c2c1754223981630242ab865b0a0d087e4a58a4082472944091801509ee087c4bf8223111d048e09184390029048e5288bdf05a232a405783ad0e9633a451b8dc9103e35dc6588a4f149616e463b8c650c022de45d0828f088e0f9404a863b0caa200426180151c120aec27b8bf51cb2377431f82d7024611dc22f8af7104e13e437e8a411ba2185430b8b130cf239843ce8a230fa20fcc33888db10fe0a941be4123949e207c0918ddd09fa2f7c65483ad19d237246bb8cb1149616e463b8c650c022de46bf828f088e0f9404a80151c1213dc5fa85871cb239b450789b5063a32fc521856f146237446f38827122a362c4d4842b05c207e65a3855882472f7c1688ca9015e0eb43a58ce9146e372440f8d771962293c52585b918ee31943008b79174235fc147844707ca025431d86551002130c00a8e0909de13d415d84f717ea161c72c8a4d197a048c2b78a311ba2377431f8de705ae19e43ce836108ee117c4348af7104e362c520861507e62c4c46d8e61062207e451186fb17610d8600a84f7063b245418e43459cda39645d38392830f362c6bf81871cb219bc16b8ca910da0d1430984d68697372472c89831d0625b42108b470cde0b5c1a2ce591502185c1a1c79d01e2269473086950ec61a2213bcd7f0e16364c3ce8a31145a2c8a129ca4d08de2cba085c5b304c903167368e591be637d415288af062a37245e540b382161d0423840358bb6111c147885711de212c4bb88330d3e031403c8254802b00d452780150752117c40f82bb025e0a3c223817302ea231c09b882704a6168c05983cf16620c441c1837f11b61d641f683f104ed094e01a8a4f002a04bc0b98175075204dc52680b394a2111c14788c70752103c41380b302ea05cc15d845f077e0e243f58925170a0fb45a040b39476226200ac035002a294c52783b106720cc419987eb01660d6440f82bb051e111c40188cf1542213c186837f131d02ce01a801514a6293c1d8833906620ccc3f58a510166292c5268691051e111c40489910d5e26d44018135139a04dc18c82c5005a113c2aa84450dba25d41c08953048e0f1a0f9cde703e62a041ec4015802a293401a8a5104a6246c1d8831c84a7294400a8a4d149e00d45258809026a0aec3578aeb051e215c3f48a11122a228448b882f0c96086c121825311aa0a6218ec857122e192c41742e197be03c4589863d0ae10b3e6e88dc884a71a443f589b512a6111c14788090d5e02540f881310632086411482c504b608741238550802b207c00a41a58b7229945bc8a7d19d228943f48cbe802b00d45278015034a29444778857051e0aec55c83b10bb6292c21d8a3b109620944bb869f102a20441758039061a148c12a807900e60df41d98133030200941ed8237047a08a420d825314a9069640f8015006a293c15d8447034a1eac3d388330d36294442b8872834b24545278035101204d415d8a4b088e1abc2a4828f07ca02544da80150bb629445078156833f0c4418a864516b9055e4d48157033b06940ce819e82af08b429a824706fa2d7200ac81f002903ae3d58bc0802b00d400a80b701720ecc5288a4f14960aec1478447101226d404a83e50d5e04c418c800101d617343d587a7038209cc419837f122a1a4423a82cf12a20ab414c841711b60d0c2308a3281d724546548bdf075a32c401a8a4f149616e400a8b9b18ee31943008b7905a202bc3a58a371aee35fc5728587148615bc51889ab197e02dc05c83b3101204c418c8ac70cae2e0c09a82bb088e1abc14783e5012a26d45288a0f1bba2fd427e8e091cda396421589a9068a2d1c6e98de701e239840ab81f112d6024411688eb1b1603ac6e4415794a2283c736883f095e254a048c0030a921eac4604015903e00d400a8a4b04a2024465f87e9087608a2048c035149e292c12882e114a208a400a83b11236088c49387470ac60a3c15d8ab9050e024401a825105c2294411480150762246c11189270e8e08e410d882c81230ecc03980870fae08340ab897d07b606bc2f4852306fa10c404842e1806a10ec00ac81f00290a1e355826b0451005600a8035149e292c1288b2914a2215c15d828f088e20243578095136a04d42a4828702ae32fc34885cd0ffa0d82143c13105761fac10c8aa1008e11f40d081a70aaa09544bb415797be0b4465480af075a1d2c31d8035149e292c2dc8cb118ee0944632860114ca0cdc1a88d77100213f41498a7d1afe2b945c18b29026a1524223828f0576161c5fa806b010e0ccc106897d018615b460586330ca6001458b8b648187))))) (q (q (q (ReplayFast.packedGroup 6 0x34648a88c3149e0e1c14786a7063e2e74299880b0fe2034444289b10532001c066c1bd0721032e4e2818b106d024600a84a710ae20c412b804b13aa08c411e8237007e02440e6825f0e9a2dec3bd830308ba1dbc06680cb1739024600a8a4b04ae08c411b823d10ae27543d184a7006a245444c8843106228440258691138a237c4da8b4b1432254c15688370b2e2d8c4cd81bf061203bc52f87cb0f66248409a833c807f0e641cb83951186293c1c3828f173a03444494035876222d200ac827103e054c01a8091149a294c1d58aad002a292c01f85db00ae0694528403f94a2054c52680350122294c1d58aad002a048c2f3805714a60eac5258799149a2ab42678027044a0a345278a530756103c199860d080200b401f85550fe607e44b74123806a294c00a812309ee3a520d2ca5309ee20b4417883110420eac4398a4f070e20cc229887b04ce086c0c3c943128a1cb20a9c827002a00d4529881f012213dc6bb8bdf05a232a40a680af075a1d2c32a85871b1619846588c77149631942dc860114ca0cdc4c285ed02a6061c5bc8ce90bb21cec39e888e830f1f146c58d77130a294c1d5840f0dfa21745288e090d5e3a5472c8dc91ba237746f3863f0cf20b5c59d879d168e1ac20a9ca4b02a61ee43c1873b0e7a223a0a9c015006a294c27b8e9514a2048e6ee8dc91cb200d4704881f0b0e35dc5ef82d11952053405783ad0e9619546c58661149616e463b8c650c0232c45328337130a17b46748b790dfa217431f82d717ea37446f386790f3a15e473080f1162618f424286148123209c528881f0b0e35dc5ef82d11952053405783ad0e9619546c58661149616e463b8c650c0232c45328337130a17b400a803514a613dc0488e951c123724548812309fa054c52984f71c1237246c586af0b72176c4da8e9519521f1448b8269018233a45bc86fd1bba0d120a9ccbf052629f437e8ddd0689048e35785b91d2a39b472c8ca9149a32f436d87c50af60e6c59d8ce90b7a2de433786fd05ae3744540879d134a15e434a8e6109b603c419d8617053629043168b771d1902465288dc9103e161c6bb8bdf05a232a40a680af075a1d2c32a8d8b0cc2292c2dc8c7718ca18046588a65066e26142f68015006a294c27b8e951c12054c40f85871b1635dc6548bdf05a202bc1d6874b149616e463b8c650c0232c45328337130a37245488a4f029a195433085ed002a00d452984f70d5e2fd474a8e091cda39640488cbd1bba03fc6e886fd16f20bd46748c0b181216745da82170f72194c0c08b3b024608b2048cdc9103e161c6bb8bdf05a232a40a680af075a1d2c32a8d8b0cc2292c2dc8c7718ca18046588a65066e26142f68015006a294c27b8e951c120a4c04886fd1bba0d120a9ca4d197e13f41498ddd14fa1bf41a24123800a2302048cbf517be29f44d382f4806b00d44134041949a32fc27e829314f900d65288041149600d467488250bb100d640f85871b92362c6bb8bdf05a232a405783ad0e9628dc4c28a910082176c42b801511de293c425814d0caa19842618e09196231dc72c85b9105e20b401a847718ca18045bc86fd1ba20244418828f0752111c27a84ef12ee263c59889a312de07d403c825481233a5404888ef149e215c4258831051e125424b87291695024648a864b148637742e340358082382400a85db106223bc527881f10ae212c35785b90b0e37246c58d7717be0b4465480af075a1d2c51b89851522053432a866109860a3c6588c771cda26d448a8b6301221abc4da891516c6215c416882f10620a3c27b843904a600d41f240919d2a31943008b790dfa37440488247054a018424b81d7030d024614780391c1239644198a29092a260a020ca51104e292c0208a4f01221e6400a87e9149a048c5cd8217044a1e9c0c08b7f051a125424b83bf00d608642008047007e11f449187f30aaa07e2091cdc9103e32a45ef83ad19622fd463b8c65153a02443f48a4d09fa069437e8dd11c12161c6c58d7705a202bc3a585b914ca0cdc4c28a911486290430b86790f3a2dfc04887e9149a010400a8a4f042e06043d384fd197e382440f85871b9235dc6548bdf05a202bc1d6874b0b722fd463b8c65153a32c45328337130a2a440a686550cc2130c3cc81230d8611dc74a8e59092a054c6ee863f0c2a0b8416b8a3483f3114c55141f188a6099c5254091922a372440f8123104e32a45ef83ad1962010452585b919d22fd463b8c65153a2de437e8dd10d5e161c16880af0e9628dc6bb8d8b130a2a440a68655100217b4704801508ee3a5472c89b504ce2d8c4188091149e0a3c24a849709e624f43958b0d07d6102c1f9837f0ede236c02f858a8123053c5268cbf148613f452086170cf21e745918ddd06920a42020c123103e0054048891510622eec507885716fe20bc4168495092e11cc4ec820508e6283c48a88570bce26d43618b63149e0a3c1518991161a04d452589a9109601043cc878302d2082c10d85490a5222220a6c0af0c75024640f858717be0b4465480af075a1d2c6748a371aee048c4138d8b130a00540a684fd1962024465f8cc712c61bf442e863b0caa20042f68e09122a283c7368e951cb237246e881f1092a260c740821f069507c640f8ca917be0eb46588cbf198e258c37e8dc91ba2293c1478d8b136a) (q (ReplayFast.packedGroup 6 0x362c04780c3103e35dc4c285ed1bba293427e8cbf17ea319406e8cb1198e258c6bf86fd135620c45288395072e0e6474a80151cda03a440f8ce917ea319406e8cb1198e258c37e8e091cb2007401086fb14521c2c3ce84b91bce37446e440e99cb238242c382d1195202bc4d6814d19d228dc1a88b0b1b1635dc4c285ed149a13f465f8bf518ca03746588cc712c635fc37e89ab0c7e0b5c74a8e6d1b9237446f386790f3a03d457c859d0682290c520861501d23824736858705a232a405789ad029a33a451b83511616362c6bb89850bda293427e8cbf17ea319406e8cb1198e258c6bf86fd13563a546e48e591ba2379c33c879d134a2be42ce8341148629042cf8311051e292c42b8a0f04ba012c5a5845305d60b9c401897d092e1254425802f00d602ec07b821881eb396437d88c1097208f411b84e6818720c45ef82d1195202bc02889ad029a33a451b83511616362c52684fd197e2fd463280dd1962331c4b18aab108a292c04780150096024418180a3149e0054526825d00960a3c01580c315d9039e07384008187114c5a5402b862233a452684fd197e32a45fa80dd1962331c4b18587002a09740258bdf06fa00ac32681c1010a272c37f80790176180c3d5823d046e1dec428899716f626bc6c080c311062272048cbdf05a232a40578051135a05346748a3706a2293465f8c65011e382474a801504ba39b472c846b08ba207c048801b003e04cc0ee851f145237740778a4e8123293c04840ef89fa32a45fa80dd1962331c4b18d770dfa06cc6e48d8b155635fc4d58b0b108a37444c1848b098e0854224876e8123362c5ef82d1195202bc02889ad19d228dc52684fd197e2fd463280dd1962331c4b18aab011e207c6bb8d7f0dfa26ac0a68351161621147048e95002a09740258e6d1cb237246e880ef19d2014452684fd197e32a45fa8c6501ba32c46638963011e292c40f86fd1b9237441478d8b17be0b4405789ad146e2aac6bb8d7f1356005422e846b029a0d4458588451c123a5412e804b1cda3964048864d14a237743018de7132e19e45a5818d14821e7422989eb134a00e42cf838306fe122c0e840ef93063a04741841f15f219341a08a4314820d2c52840919cb200740108a291bba1bec048408f802a05b4632801508c6111c15d808f14a220bc4168473119e28ea047c051002a118c2238a4d04ba012c527828f15da39647048bdf05a232a40578051135a05345fa80dd19622cfc1a88b0b1b1632fc6638a4d09fa33a44b18aab108a00540478ddd103e35dc6bf86fd135618fc16b8a5110ae111c23182bb119e0e6412e804b051e03bc14784470576008414584a9109602d44ea843907c903be3198603132e29046e98de70cf21e7407486151b9103a67368e59134a1a545898e611cea1d8c3e8857d1d023a0c19d896d06f62d1c58e8574811f111c23182bb149a097402584bb014603a4099808f15da07b455382cd010e10e442f806281d30974025837d00560f0405b80b90426018a073c3191491032e29e85e901e90146028809f913228ec528408182620204553406382da0ecc3d74051949600540288495092e13dc031822709e6085c528891510ae207c05386b90b2e095c04f8481070e293c02f89b51015027e02580f3102e0df4074406394a2014400a8495092e13dc48a804b10ae032c077810b041e018c085826b00a2083c00a8495092e13dc48a8857019603bc1ca839909da13cc0418a4e80c7066403184e48107029c1be881f113220c442b8257122a012c04185e107f604d455381b30546039c22688cb14ba2b4c04f80fc81070a3c1be82570096034442587f10d6a020c14c8b870439042e00a8051092a125c27b89151496215c06580ef072a0e6421384f71132215c48a8497092a08dc41684ed09e6293c06c85e104de0fec09a81f105450366527828f1186212c2bb8b9d1126069c06c8aa681df207c4188399042602ec4618a4f00be0e1c0f8883281970054065805104ae012c40b883109ee1254527828f122a27140f882ad012a1462074c08910ae24545088831113220bc41688bd06060c1c4da8b75055a266c2cc8505117223b447281c514be001c5278a110a0a1be425a826506da0d7a065c051092a125c1098857017602e405b8915106222640658219050a0a6449b40cb848a04c4447810b0359014652580510bce1cfc3cc86ca814f04cc2c48aa681232a0442a405194a2005444c883104ae284402588570122126424783b90776029c18c822f045208f413587f10486223c1fd868f026a01441cc839501d1014602580f300a206bc0fa8309055a26d422c4091802a0244065816b02ce0e2452740cb802a024424880a711aa226440f8d7717be0b4465480af17ea319406e874b19d228dc56380351d2a095c7048cb1142239b472c822904620c6411e8245150e1a8c09889e7111e2a9c349843509c616cc5278dc900fa17ac15181af0ef211346ee8201168e29fc18a8af9019503a611e8a4f029601cc04481af06be16640fa80e915a611743b740d19186190452740cb86822de410a4091802a292c40f8035122a024413585970196129c48a88991086215c41882571422012c1cc8397072a03442f080bb111e0fec117868f026a08f411b8aa7019e1f2c52e845d082e2b4c4a740cb8122005448a804b0195) (ReplayFast.packedGroup 6 0x28a43c94081995203746588341075e2de44b180a1136d01b640f80150056095c0288395072e0e64527806d13aa0a3c52982570452222c05b80b9047a08dc53683d310420cc42f7884b0102033c449406d949e0a3c6e480150056294c6328051072a0e5c0b3816b071204dc53680b700da01cc1ae806b070632f40868ca917ea03746588cc70b0e362c5ef82d1015e33a456386610e9628dc00a802b14a600d474a8ddd1c12032c2ce8603140a03a2045ca5307622e2c0958a4f02e22132028c8310b0e362c00a802b14a6028c40f8d7717be0b44654814d015e2fd463280dd0e9619543308a4b0f32012c5c685e700a2085c27684f3105e20b40458311022600dc08883030d6a11741c3862500fa06c447386091499022e025825714a6009c40b89b5149620b4417879918ca00d474a881f1aee28a435c8e59149e372414784c3014e37746548bf501ba32c42c38e091cda362c37d866705ae1a1426d833b053618b474689a50f3a1c2c5488985167e21f45db4051802a00ac529804b01461ae46ee80351d2a207c6bb8b8d0b0e38245fa8d8b17be0b44654814d015e319406e874b0caa19840288af90622167401b810f02220c0c1a083af08d60cdc4c285ed0d6a39b472c8a4f1b920b941c18a911196139c2c98ad50f09014663280150056294c416882f0096095c0518027102e28a42c38d8b103e35dc5ef82d1195205340578bf501ba1d2c32a866119621ae43cc80f31bba00d474a8089171a179c7048e6d1cb2293c6e484c300a2246c1dc808b049a008c09980ef06060bfc186829d053e047c07a89851522164c2de86590a9e046c04e862881170a3c6bb85871cda362c1be821d01860c0c1848005011e2a444da88cb055a0e1c4c28b5b05ca024459f86530cb21b7450d817d04590146527828f002a294c12b804b101a0ce419983310fe208d411e805102662a1c0458095154e1dd4235845d1196106c04d85550a061d540d7862902b20992053c133014e16241ed891b16c503d66548bf501ba32c459f887d176d03be099828f08d6117446583db0836162411e823714c61dba028ca4f051e0df410e805106120f7c1f280a50262069c1ad82db0ee9032e2c38d8b1aee2f7c1688ca9029a02bc5fa80dd0e96195433084c3145200ac7368a37130a03a454880ef018500d627b8034814700ac529801504ae012c051881701960f0405b80b90262084c1e9884d149d028e41885871b162f7c1688ca9015e33a45fa8c6501ba2b1c330874b146e028c57c8cb10b3a0d045bc8aab108a0c4400a8841103e3a546c58ce917be0b4465480af17ea319406e874b146e32c41a08b790dfa38240158ddd068a3722051c5871b162f7c1688ca9015e33a45fa8c6501ba2b1c330874b146e00ac52980a3103e35dc4c285ed09ee3a5470480f501de1bf46ee83451b9103d60158a530146161c6c58bdf05a232a40578ce917ea319406e8ac70cc21d2c51b881f1aee26142f684f71d2a28a47048e6d1cb21bec6ee866705ae1a1426d833b053618b474689a50f3a1c2c5488dc8814728a42c38d8b17be0b4465480af19d22fd463280dd158e19843a58a37002a38240158a53006a3a546ee881f01d203bc051883081df32a406e8cb117be093457c889b02662de44b18341198e155c65f8691136a286c4e68371035503a66bb8d8b1556211437e8d7f0b6d039e05b880f0631033606e8cb117be331c4b18a05175a2cd2051c21d002a00ac5298257009629a402880a30102062c1144081816e02e418c87f107a602044f340c39cb228a437d8592816b13dc3b84091843a0144403408f8146232c408405186fa087405a8308805700ac047801500a2293c1478915149a294450788570bce1e8c40f825d0096292c3cc86b90b2e039c1cc8397072a20c4240882510961e0c51d89d9019a030c00f809081870c3c526837d0382021406140cd94a2245435a82eb0aaa114c4658b630a6e2b4c4d881890199039e526802714a209740258b8d01e6205c044809110621ae43cc8a5110ae283c2f3891506060c1c4da867b11960ab44aa8b5d0b32141432d88ed03961c02061c1e10edd024648a8a4d06fa147c0c0823d046e2dec417882d082900ae5278015011e207c6328e0917be0b4465480af00a226b40a68ce9146e0d445268e9504ba32fc0258e6d1cb200ac1cc839714a237744188a0f10ae030c00d801f0266077428f81ed145203bc044845d061e0242061cbdf00a20054047881f005637745288831072a0e5c1cc8d8b05a232a405789ad19d228dc6bb8985149a13f465f8bf518ca03746588cc712c635fc37e89ab0b0e05341a88b0b0bda382474a8e6d1cb237240748dd1003a00846f386fb145222ea048cad30b3100ae00a80c302ce0144526804b01ce362c5ef82d1195202bc02889ad19d228dc00a80c31496023c40f8d77130a293427e8cbf17ea319406e8cb1198e258c6bf86fd1356161c0a68351161617b47048e9504ba012c7368e5901220c0c0518311061e00ac291801f0266147c0c08a291bba03bc107825f0b59039e15c80e68187293c632808f0186207c6ee83971c122f7c1688ca9015e01444d6814d19d228dc1a88a4d1d2a005412e8cbf1cda396407a801b003e04cc0ee851f145203bc22e819281eb161c5ef82d1195202bc02889ad029a33a451b83511616))) (q (ReplayFast.packedGroup 6 0x55c4c8406d92ca0e1c2bb86b50e5201f444788b70aaa2bbc2d883fd096614d2030cddd1cb21bec04740578bb60c8c190882e8077001c2ed8a4f051e372401f8bdf05a232a40578c65066a1d2c6588a4b0b0e39b46c580151cb233a401a84ed09e62b1c51b8e951c1219842618a511bba23bc40f8d77130a2a4404584fd049e024407f8dd10dfa258c6638cbf1436018424484931042015c19983310d46212c2748abb01361fc410c806d0eea14cc156823300760b4c2268309046e0e54076888511ce076420c841280c300546328bdf1952001c6748e6d14960cd4658803f1b9200d42c38d8b05a202bc5638661098629446ee874b146e207c6bb89851522022c27e8e591d2a382404880ff1ba21bf44b1804b198e32fc50d85b50c7e0b5c27984ed149e0a3c035809b013a1e9c0308079046e0dfc1af837306ee1f2c52e87b50ba902766328bdf1952001c27e896300d60cd46588cc7197e00fc00a8a51103e377470480351d2a13cc2768a4b1cda396404e8a51143623bc00a80350bb60a3c741831514520c44362855f014e140c49d872c814f07c440182e5014e00bc1e940a786220a3c0f889c505ca0a645ac409d8d0a136c19d829b0c5a3a344d2879d0e1637cc6fa8449115222bc1ba86910f8a0e04386855b14720c4404e83b907a61fc4036803a813b292c3578691136a012c50d824f093e169c0e38697055a2b4c184845d0306036c3b78ada81370af44078400812300540038a4b007e00d452888ef0bb6293c1478495092e245442b884b10621ca4133408b9cb2382431f82d7103e3a5465e8cc70116125c053408b81fe374437e8963175a1f7c44d8749168e0c545e7403f8b0e37246c58ca917be319419a8cb105a202bc3a580071496005401f809d01962cfc2ed86b90f322934045881f1aee2614548814d06a22c2c2618e95197e331c527828f14a223bc6ee8e6d1cb2382404d8b9b049e024411e8237042203344108333109620c42ff80c310620a3c24684c716f61a8c33f889305d204dc22984490aaa00bc2e28593026a05fc51440c38bde1bfc28f83d3007a030a066c2370096093c1478e590672128403583bb098e13345368401007a14042c984490df61dbc442845d15d9032e2ed87bb06460304417409d8b0e362c5ef82d1195202bc632833519d22b1c3308015006a3a543a58a37007e32c45278dc90986026c6638cbd013a0ccc073409d867201ac1dc80ce813737745288d8b1c12207c6bb89851522026c37e8963175a226c3a48b47013900fe0038015007e12c452586b9122a2944507885710e620943c189d9006a1ec42cb81bd09a218d201fca5110ae032c40f8015122a292c0038873149e0e1c14786a7007e29440038015149e0a3c42b8873070e1a9c2ed88310f46283c0658035122a292c55d8765117a22640e280cd0662126457a86a3047e00942908b4a807f039c0258a51149e0a3c42b8873070e1a9c2ed88310aee1abc01f831f0096293c147824f00da038407283b903da2c341be8886807f17c426c8ab1047a08dc0d3816b07720f741b588cb007e2dec18140e78662033e0368af4819b16d43de838711b220b42ed857706ca01f413288af04de223c2cb811d14be1924116879f1771032e526800714a2226436d40a7949a16d442b8a110bb62454439882f0f4620b444c88bd11b215dc132826f0436165c1fd81770bd609d40e4878e8137396431f82d71cda026a050cca915f22de204ece6d1b1639645ca80ff0b26374418a87df0b0e28aa04dcdd103e5001e0038a50810332a45fa80dd1962331c5ef80cd12c6281400281650b3a180a036c0b901cd014605c816b045100ae4fc8950800f20c40158a5300da179c04d8217014600ac529809b09da01b410b801500a237242c38d8b103e35dc5ef82d1195205340578bf518ca03743a586550cc2130c01a8e951496095c6ee8395072e38247368e59013a261454880ff1ba2001c37e8e810a8628a42738a7f136e043c0ca83af14fa09c40408602800f396470480150056294c0368051073237242c38d8b103e35dc5ef82d1195205340578bf5149e319406e874b0caa19842618ddd006a292c04d84ed013a2614548863f05ae085c35c87991d2a0e541cb8e6d0d0a136c19d829b0c5a3a344d2879d0e1637cc6fa88a5115222b44578375136a0e044de80a7000e041c3808b5104f6028423640a7851e1f2c44282e505d61b741a681ac8147015c02f40a1826a234a04ecbdf05a232a40578bf501ba1d2c6548bf501ba32c459f8799105e20b443e8bb681370054015806d00a20e645278a4b0d720a3c048823d00a20e5c1ca823709ce01b410880150056294c1cc85e71b92161c6c5881f1aee2f7c1688ca9029a02bc5fa8a4f18ca03743a586550cc2130c6588a4b0d721e6401a8e9504ae0a3c6ee8e09009639b472c809b054e2cfa04dc9851522164c6f98df506ea1dbc3e5888508ba2bb417282eb168e15541c3847f12c90246529802704ae179c527823502ce05ac1c48a6d14ce0d740358073070e29340d681ff12c902060ed8cbc80db00ac529806d103e13b46e48c650b0e362c5ef82d1195205346748d77139e198426180150056294c01a8e9500a237741ca83971c122fd47368e59015e03743a58a37130a2a4431f80ff05ae374437e80810bf618f42ce808f8e16) (q (ReplayFast.packedGroup 6 0x841928d8b17be0b4465480af000e319419a8ac70cc2130c3a58a37004a00540b68e951c122be423b8e5917ea16741a0806914a2377440f8ba70dfa18fc6e882d71bce19e43ce8849005211a4022831100a21fc4528885702820c64527814b066602241c58049106222e44c340298c620cec1bd862d1d1a27447308b130c2a29040a78a42804b005400380211496009401486b30bb21d1c4474029804e179c0a08469008a0c440288257007a294402480530052063c3f4831a804b001c00a814108d20084022831100a2293c525802514a20c44147881f16be20bc1c38831105a2cc435a8039005e114c10c8243136a2d3a012c021000e0054012814108d20114188805114a2215c12b804508d20c6401e8243105e20b45d98a4d028a021c014818e80a30a5c15c83048093215c068883113e9009652783bf02820c44234825706322944114823310ae125c27684f3046e00f403985cb004900fe40f8b5f070e20c43538b590d6900f62008a84804b293c147807311020d741af808906fe1bb449e8885058e0dd43c640218042294c003803d0bb6009401f804912e20522024ca4b149a015a01fc02114a6293c0128ddd0fbe0a9401e85db1c12001c1d58bdf05a232a40578c65066a1d2c65885871b92362c00a8e5919d200d45638a371d2a1984261866705ae207c6bb898515221c2c3ce85791cc203c46f38dd10dfa258c663803b12e232f2012c0070042294c1d5840f002a11a43f7813100da012a010c03d0042001c5278a4b002a009403c869d149a093c0ef838f14a2016c4418b5e804b292c34e8a4d004a0eac5288825147500962068469081e08745288295056e20bc4958129004a28ea010c007002a00f401f8a51149e01e40108b5f11060ddc02d8051149a093c0a288be807f294400a8007149e00f440f8d77051e018474a840d1c1237242c38d8b17be0b4465480af18ca0cd46748ac70cc2130c3a58a37028232c423484771cb22d7c4178857070e20c441680491612008c44d8133081e0f6c48d844d08a22acc5268cbf049e04f4663853f12c637742698191007d014642b8a1315750126527828f08d201b41df86a7009100fe5d38276807b293c0038015007a00fc529807d00f2095c5288857004e014454b84811426220c1bb80650eed01f65298a5110ae11a441888251612103c48d8ae90a2101460138a510602014420787d9055d01862238b96807f37242c38d8b17be0b4465480af000e319419a8ce9158e1984261874b146e00546ee8a51007a294c5fa846908ee39647048857007e3a54418881f105e20b46bb8985152201840038a51081e246c55983f911b9018637d8b090e1617ec3ce80690ebe2c8a01fc007149e0a3c01e8a53088e158454b809e807b00540038061007a293c01f85e7009601f201fca4b0f321ae42f383ab081e0efc1308b0310420ccc3f8814104ae009c3ba80510aaa0e641ca884b007d01f62348141042e028c036c3ab149e103c147892306fa087414a830508020b1c353403d80c200f474a8007075600545fa8dc908d2362c72c8bdf05a232a40578ce91bba319470483350e962b1c51b8b0b0986161c20786fb0cce0b5c40f8d77130a2a44385879d0af239840788de71ba21bf40408069197a17ec267814500c71034203821c80c300f4003801500c2293c52586b904ae1e6452883ab081e0efc14784690282009c02885e710ae0e641cb8481072a20c442586a70fe21dd42aa803f0916125c2bb831f0e5201f45878435171100fe14783ab007e08d411b88930dda28f449e8135174501861d58a4f08d2050412b8a4b077e103c528831900c2122c24b84ed09e601441cc83951062018c416882f10ae0eac11b80d90dda1784150826f04362a9c09a81a10fda22644684063884e017c0b78083161d01860a08a4f077e0c641d5840f04ae098401f85f1045208dc0b587f1071201cc5c2835f06d2248a028c04b0602205c570403d806a005201dc14104ae014409b402589f611ca003ca51004a00f45268bdf05a232a40578c65066a1d2c0a68cb1167e0d445858dc90986293c147803b14a6001c7048cbf198e13f42c38d8b103e2d7c51d8d77070e20c4412898519d22a444b186fd1bba018474a8447087226044bb898f1346202404a89e3038100965288015007a29345ef82d1195202bc63283350e9605346588b3f06a22c2c6e484c3149e0a3c01d8a53000e382465f8cc709fa292c2c38d8b103e2d7c4178a3b1aee0e1c4188825130a33a454889630dfa37740308e95088e2adc4c08977102a268c38285c5004a05e4031824310f101a66548c65066a32c41a080a080c3396431f82d71cda03146e8870b1bce0d0a01ec03d14a100fe11e8272807b00ec1778a528077377401d8dc9149e00fc5ef82d1195202bc63283350e9632c45258587000e39b46c580151cb2053401a8027042e089474a881f1c1235dc32a86610986015c5268b3f0f4e06044c2837d152218fc16b803d14a207dc35c881f11de1e642ed8497122a283c42b8b5f0b2e212c41288310aee1e0c4ec86b500fa1ec40de8aef0c5e134201ec061007a124c19983310d46026c56f403d9496005402b8a4d004e293c035809b00d200f41e9406986fa292c35c881f14a223bc3cc85db149e0a3c24f8a1d0f7e01a403689b5051e24640bc8b630a92) (ReplayFast.packedGroup 6 0x3a66ee85db11de1f2472c86af136a0a3c70484ed09e6109406d891b04ce2d8c2cb8831133603d4342810d06760a6c08889a50f3a1c2c6f98df5115a22943e6858d01d219241878b5c82831abc4da87a1051e091c042831f14e6062c44889190cd606ac5b18549132226a41164107949a093c0ab8019077e1fb41cf80ed018a20c404b83d6819f01ac528862b0916125424b8857122a292c527828f149a00e412789b507c21abc3e4888f16c6178439c80cf1322163c044854101b6055c2e840fb9b923774548810b05ae282408380511bce0c543ce82a50281036e526808514e61b52035ca4d00722944315816501f613640b38a4f02d60e2406d806a82cb2934528862b0072293c07d80b70172036c1e986a281f729345288a4f0072059426c816b149620b41f0888f14d6090c07d41659496294452780bb017202dc01c80fb905e20b439b8af10c560f4c1478857141e24543d089b507c21abc5b1888f17320a8c067858f026a02242a4815701ef26a40ce822c80fb1abc03e896908a60baa07ac19f1451018607b80fd0eba0ca419681e912c500e640f803917ea03ec52587c914a216e45ef83ad18ee209c6ee8e091cb233a46e48c650b0e35dc5ef82d10c0e28dc6c5898505562004548810b05ae32fc526860117261d7450480511bce1e7408f80f100c218f42b9403981f6292c52887a10d5e26d45ef83ad18ee33a40b28587007237747048dc917be0b441558607146e35dc40087c91cb21abc2dc8c650c022e4c0b8403994a2161c07d8bdf075a35dc5278a4b0f920a3c5268e590d5e16e44da8c771316165c5b188271062362c01c899b0bb623bc3d086af136a1a6c42589650dae0dbc346850d12a21b3c1c089670c4e07ec0d5403985d600e403e8a391b9238246748bdf05a2181c51b89850556200454880f505ae3774385879d023e03c46f38a090eba2e4c632860082e325cc4138d8b130a2a4408582d712d216f40b84059949a133c1fa893d081a1bb4124805881f7293c525828f14a218ac52687a10d5e26d448a83e1141e215c4c5859716c6223c418899b095616542f08739019e1e244ec808904a2277c0c68399120e23b41d2851303362aa407d418d90960bac01c8811031a1244292418d8e520c7c24788fd06f9062e34d89648313041c6e4414181e2050472c811e8307176c18b41819c12362c2c38bdf05a20aac3308d770c0e28dc4c28a9111ee0b5c50a8a03154a0d045c9875d14122a043ce811f01e237746f3417d8cee2c7a0b8c75d02e105de4b18a0a82e328243858de70f3a03c408fcbbf1786043408f833a82df262c4178502823f0a6c088811f08ee39b43a841658a8e2b3c159415981c61c0a0abca4d049e2b32084ca4b13321abc48040c38fea1af406141079756282408380510211054e6e48a08819327dc064414f94960e0433a822c829b3a2408e41079bba041a0a4cb9f066d042616b879d021105065238695021a0cec14d851b022104264d28849022604442f940cd89ee033203ec54f00f902ce5298109016504f613c8e63100904ae747857c82533a3c17d41239d1e137208fce8f04c50476747857482373a342be41139d1a0bea088ce8d04c5043e7318e74821b3a5426d410b8bda18fa083c6650c7d03fe261863e81fb17b433340f78cca199a07ac5ed0cdd03ce2338dd281df2afc52540e9974a1f0a073c51711e1036e49c8a528047008c0db4033851600ca01dc45f00750366507844081a32dfc529400991f20022067c73910b503365268251099e249405188d50fd6222c01281430345032e4dc8a18819323644ca85c2810f021c3ce40c588d205143f88b1481871ccc43c40c1905a20bc3dc85e70181029e487868b0b91028e199806a8143160c136402988b60cac014409f94a6276c500849c813b1fac097409194961e84048409b828a2c5203ec55b00f9024635d867c8107294c0418510811f0ab446d408b94a6242c288408794721c2a041cb19079501f632383130b0101e61a78cc680e72e4c3ae406d8d7e17da030cdc900a5016e1d0822c80af165422a40538c2e2ce2028ca750cf1012663b8600808b1ff4489403f8ef21d3a01dc9b50ed900de1e183c50fd6009618c870280431eac3cc888a800f001c4134019949a051412784cf00b1005611b8410800f00947048015000e11a401083110052006452983ab008a01445ef82d1195202bc5278c65066a1d2c658828f064a37246c5814102da05ac3f88ddd1d2a04dc30686a709da13cc11284cf06fe26dc6748cbd158e28dc663866112c6130c52983ab006e294c14784771cb2080c1f682e305ba24f201bc305058e0fbc4c84029881211340cb4025802a001c00c8021149605040128799004e179c5298469008a0c44028803d073e20b44178608804b0054003801908d20084022831100a2050452983ab0622293c14784690076095c18c84ed09e608cc01e8237001a1a9c306837f098a2e3c3768885032d006600a8007149e00840128469008a0c44028828f02822a643f8802914a2176c5278073048611a4022831100a20a3c00d801910ae23bc01f881f16be20bc425803700a6034201bc831105a220c01c83d7176603242268451149a0e3c0a288e709a6073a014c02906322944674881f10ae179c02480530e3213941cc8831006e212c17440299b92)))) (q (q (ReplayFast.packedGroup 6 0x179c3998a4b14a21e8c36c858f0412032202dc01909ee2a3c48182bb0146294402d8b5509460ce44f88b4d06621fac01289c31116173c00a869305ca0ad44898423011d03165288a0f10ae0f844f480c50ee5035600c82bb048e166c1be8a44819f2c843bf826b0049032652889030d520422062c739111d02861c48b10812f1e9406440938fd608aa03cca530c9e2844447889910ca022a021cbdf12c6010c44d80a080e71ecc25b406b821e1a54095833b06f6047474480590c39018e57c804c80c3237c38e405d873616ba02dc3c3078a10ec01240598a363962005c745001501562248ba50edd01365cf804397222d8450240398ff2053a015c5af14362cec29d888c805301440a940198032001c3e48a4a803300644f6801900521cc4399888e8053006452580291232225a014ca510052216444740298032294452586b90f2e009c1ab8059149a00ac025803911b21a6c40f85e70f4618ac5278831111e090c2ca8b050b1e02241da84e502ae0a3c52586b90f2e009c0b487c10dd61bd401489b50aaa2bbc339875b0cb2016a014c7810a420ba413d82f1026a00a40b3813f0d5900e62f38965111e0e6402a402b8032294401c8a4b149e0a3c02c804311b21a6c35c879706ae1f042f3816918ee161c5ef82d118ca0cd4303802b103e35dc32a88271b1619843d1825b004e223c4598595160a163c044820d009a183c32c86730eb608b450187f9114e174a026c83117be0b4463283350c0e180452585b9138e01645fa8dc90072293c14780190d7229342c38e09103e35dc65f8e590bce29443cb8c0b15de1e240fe852113f62d2c1588ddd02e1010e4da86b90f2e0d5c12d80270c5629342f38965111e0e641218595160a163c312815101120ed407c804d008e045408b854707a608b40028043012a23f422684510dbd016600c87970bce1f9a02bc897111d01562ca83b5160900f65d783d280731f24525402f8bce165442c8b04805732fc52684fd0c0900a61e9840107121a9200cca51003221dc525833f111d006640f80cf1496293c528862b00d6382427684f30b0e29346bb8039049e32fc6748bdf05a216e43e48e5901d22fd46ee802b1cda11a4267814500320eac1df87ed073e03144138c6502b6025c6c58607055603540318a370b3a00a44c28079068206440308b9305ae1d745d5870b0f3a047c0788de714123722015c03914a218ac0748ddd17ea292c3e48e590d5e16e44da80cf0f42293c147806b1c1213b42798587149a35dc1278ce917be0b446e4802f09260ccc1988489104e1fc40ad8d8b05561984538802b17be0b440ad8607146e31944da845316c60ac40b88b930682147c2c1402b9322015405d85e10bca140c418888f10660914346837f007a0164015405594a2293c017862b00d600e4526833309260154351840080ab2944315806b005e124c5278a4b0f920a3c04a8039149a093c4138d8b091229c4419869b00b900be6e4803914a218ac0748ddd17ea292c3e48e590d5e16e44da80cf0f4201ac70484ed09e6161c5268d77049e32fc5278ce917be0b4459e805500ae02ec2f085e516a2140c41384531336264c6c588311172223c335868d12a231940ad85490c0e0aac51b8661130a2a4408582d7005e121c03282e50aaa1d842ee85bd0dd61c2c0c0858d0f3a06ac111811f0efa01e40bb402f848a2cf4025828f084a264404a8a1d13f20df426f897d05ca0a6426a802f0e35015e02a80e914961abc4da87a114a218ac527828f00d613b42798a4d0072093c02b891b07760ee4243882716c60c644188d8b00ca0bac5ae869b00ba01cc09d839913ea075425f845d03d61d52039c03914a218ac527828f14961f2402a805700d6121c35789b512362d8c41888271b1629340678b3d049e2594346895100ba04ec21081d501260f6a032ca4d06fa04ec0f281d480bb35dc6748bdf05a2056c3038a37130a161c155866118ca03a45fa8a4b0f92396435785b9019e1e845278e0906fa0b942aa876102be160c07d834100e5015e5278a4d007229443158a4b0f9201540678425098e287459e8dc901d237745fa8e590d5e16e43d0828f00d6382427684f30b0e35dc6748831104e017404a8b0d00ca0df434d852b05ca0ab42aa84df00ae223a032c6af136a02541518b0d06fa1a6c0c582e512321a342aa86dd035614c202ecbdf05a2056c1558607146e200463289b508a611345b182b114ae281c0b8405581d200e40258a4d010a015405d84d500ca01741af405581d22944315806b00722934527828f01b6121c50e804b00aa0e640678b3d14961f240a040e994a218ac01c8a4f104e041c7368a510c5601ac6e485871496209c6c58d7719d22f7c168815b0c0e28dc4c28a91055619842ed88ef0f92396435789b5019e1e84527828f1c12293401c824f01d2124c41084891bba212c418810b00fa0b5c538883308a62d8c15885bd0e161e744d28695021a0cec14d81111d0624ec41e40e9949e00e4528862b00d6033c47785db1496209c0838dc90b0e362c6bb8ce917be0b440ad8607146e261454882ab0cc21f2472c86af0f420a3c7048a4d1bba042c16b80e9143a121c0a080f5123225940c58b9d106225cc44788b700fa0ac42d8850905ed03d62ed87c90d5e26d41478b63106220cc4c8869b059626a40ce853516b5) (q (ReplayFast.packedGroup 6 0x9445258077158a05b406a84630096001c48a8021133208f411b82bb00ca08dc11e883b13ea20fc186830f16f600540fa89610852104c1b985d506fa02240ec4065811a024c15687f90ffe2b4c50b8b7b01c20aec025824701b201943f481d901be0e8a070c22d029e1bcc3b64093951a20fa046ca4b0d5e25a202ec02f0126001c4828a5111de283c42b84f7149e028c52582bb011a00dc02e802f012613dc0468007149e0aec525825114a2215c4828a0f09d623bc2ed8125024223ac39085ab0c8a0ab43fe85c1090622bc0c1869b11ae03840ba817307122062070c70302b2222c01080e501c208f411b8aef0c522abc5bd82fd0a960c4432e852480bb03f4135816d02ea05cc3f5838905060a642cc883f0c6a017207ec0071496294401089b513321db404386af12d102365258007120a29444778a0f10ae176c3df8b2106aa1b644e48747011a1c8404787fd0abe23a2049c3b1149e024c0088106812713dc11d8105151602b407e84f7002605cc04940fd81fa00340ba809281fb08641c4814b0386129a049c0fd0125041e00b80fa81fb13dc01380fd0d0500be5278b6f0666235401741058046016a081c0030e26087413d813510e903f61288a4d0fd2292a049c23b0125036e06d8a5281f7293c1c482f881f316e452540f7949a1a443e285a90bbd03d64ed8a5281d3215c52940db90ae29da06cc24715a21c8206bc8ef0ab616d432140d582da289c3ea40cd86fa1f8201fc1e3007e2932015c06100550016002852e801f110c00740c9949600843bf40c3800e16bc528822d010e1fe4267888d1499003e0b9800f002613dc544404f804608ec099804e8163284c528409d9072086204cc0dd18ee16e4064409599522dac0578b2d0e9631dc5258c650b722a740a4400780b6001a046ca5100b6001c2d7883f0ffa1b0452587990119024602d8a4d000e29442d7822d0ad625445be88e0806f13dc01b408f824e04945288535152902365258a51010e20fc38787fd143d021e5998a5080ff28842c38baa80fb161c07e407789e21184571406d98ee01f2033c903030900f6089814d0079015e0ba8908807b0a6c19d40319442161c5044023803e27b45278a4b003e008c48a8031106227ec2d08385149a26d447f83e1095a2d9c447824314a20364315403194962934011881f070a0a3c00f88ff16ce1b0c39a84470066268c52888c5124e0252017c4f70139007e5288031136a008c48a8a4b0d5e2d8c1f0881f005e283c00f8a4d0e5e1a444218a4f070a0a3c418888f16d2090c2d983d30f160bcc5868497071201fc433401f8046283c42b8031136a245452586af16c60f8440f802f1062223c1218a4f070a0a3c06c8b690fba007c5b38077173223bc2d8876a8063008c03689e9111e219439c881d14a100be3158a50804700c401180c3105d008e0188a4f0046294c1df83ab14a200f403884cf0c162cf411289090432050c4f68221011200bc046403d806227b45264023811e008c3e48a4a8047292c527828f011e294c04380710062207c09c802312360eec01e89fb10d5008e0478031103e293c0438b670d8626d41c2828f01aa015c3ca8a5114a6019c0388251015a2d34048821710620364229816f056221642c88969045a0014011821c81230e14529807106b220c406c8453089a05bc0818099005d023e0438b67149e294c03880310d8613dc023852d149629445aa879507ee04e40478903111e26644eb86a914b221642c88756811f0aec1c2828f088e23ec419837d133a2c6c1764087806227b4526408594a601c429684f70c22005c4264047808e0b0203eca4b18ca2e0202bc5f90bc6015a033c38d08a213b41204031812200c43e48a4a806303345278a5301ae00c403b84ed09e60a3c526838500ce1c9c0f781e70cfe1f2c0588884806302440188a53149e0e140668a4d14a2292c14786af136a207c06a808f106228a46748c7718ca0a042dc82070c721f8c51b8d77104e362c4c285871cb201c46ee80d908a62d8c0b78dc9152201f40c38e6c80fb382463b8c650502292c2dc82070c721f8c51b8d77130a0aac400810b05ae1a14086833b053604443d0807d010e2692033ca4d010a0944033831f0912074a06cc83316d20f4a047ca530122293c1c2828f006203345268a4b0d5e207c06a8ce918ee319414085b9040e18e43f18a37055635dc40085871cb238245fa8b67011e28a456088271b161d740c48e6d099e0eac20683ff154e1e842298135163620c435a88dd06f9035e0668a4d09fd03563ee8830819b292c528833f10ee223a058c3950209023e65f8a4d011e2e42048ca5309ee02441e183c5087602c2048ca4f14a613dc04840c9953a013204bca5309ee08ec04b87d2818b1ecc23d4097977a08aa048c92d02ea05cc426408f965a31dc5258c650b722a744ff405b80b6294443b8a4b067e223a02dca510032293431584f7149e016c06b83b1035204c40478a4d00b6294431580190762111c4c880d7026604c40d484f701b2292c1fb88df0f4210142a489b5122a024401385e70b7e03540ba8b7301ed024600c84f714a203645268a4b0f420944066822f01ee02ec06a408f897a213419881751541016e528862b003213dc52583f711be1e8420289b5012e02440be86810e221c542aa80c5151e016c24d888f10de) (ReplayFast.packedGroup 6 0xc2c1888b7b01da1492047c00300e6012c35b87ab049e05b415d8a5111de0094071808f0dee1bbc48987e5143a155442f803881c701cc01285af01222df407140e597be32a402040e3858a00e2055c4f70005017652888ef004a02ac2b2805d149a1f14047855d137e1ffc50d8691120624a2055c00314a200940828ca9173603fc41080e3016e208400180ab09ee00ea071cbdf1206169450e810716de042452880030b4a287415d88a101ca038c15682ff086610c4406410982b6018a083cb9b000629440828ca9149a32f408382ad0ff2027442989630dc60eb402580e51311041e52686910f8a29442da802512061754446815d0376257c4a485ae80bb01740808003020a32a40318027073a2f7c0ad405d800600945288a83077a13dc02e4101804e33a204ec647013903fe0568bdf01ca2e6c00182bb020a32a407c8c6502b6018c026860118ee285c15684e881fb1844008807e81f735dc5494025804a293a02bc105195233a456280ae804b000c1d88007020a01ec07d844710120e1414783e502620aec47180250006015a012c38906ce031c01240fb8476001a027cc65066a292c300804f0b0a258c2dc89fe809f32a402740e18c2a291c43f803d8d2a00f2057c0af1495033612c84f30996051a04bcdc91bba03fa031ca4d197e21c2024cc650091013e63283350c02018a001c019149e041403d881f070a0a3c3ed800301f61a9c027823b01c21d9c04b84010199013e00c808d149d000e527804f020a006440f8a4f051e0e1441886630fb601ec11d80ad00061d9c00f837d1022029422988cb0a8a236a070c23b01c1034653e80f9144901065258c6505022b242dc8c770c022e7c020407d81a2294202cca3b14a100f6087803d00fa016430e811c81f7004400b80fa811b08ec0118b4280fb023403e812a80ef023403b811a81af08ec373409d8f8a035a04bc0230139021e04380068003000404b405780ae001a073c001026d013e027801881c3008c4d9408180b6020206fc3bd00022dc206ec0010fa5036600089f0819f008c1ea40bf8046227a058cac7161502be6328098811b023419d40238046016a050c05b19522f7c16880ae8127146c003408d86f6000414d40858162294a01ec001007901fe000808480fb000409440778002044a004c00914a501d6000884c80e700045474067800229e2032c0010c15017e5af8a5280bb0004305405580022a7a029c0010945011600083a680770004411403980021e1a01bc74114a500be3a18a52805b2414529402993c2294a012c8131579007e4098b24800304140008019149e01ec418881f0d420e1414788d506661f6c11d8b430ece033404e40038d5e292a000c00109ee0ec445a40018006001c056800109ee000c003823b045605cc0ba801f004900060008a4d0fd2292a001ca4b00062942012ca4f071201ec409838506be017c2eb80bf0a5d000e0018001149a1a4432784f7015a0f441f4888e800726d40008a4d004a193c52889050d2202c40148001149a13dc3278a4f14a2009456e88570162223c44c82430b1e000a014c95300521f1c039402987d2223a012c029136a0092014c001149a193c447402580022934528869107d21f1c2f088570e86163c12184f7120a0aec52780b10006254c23a88630142153c01086230a3a268413e40038d220efc4cc87eb00421abc4f7803900cd00065278a5100ba028c08284f700520e64000823b15e604045a183c311aa0b0c13f8074800300a40178a0f10ae13dc52580a3000e241400083c3078a00dc29687eb0632179c355835516421e6401686c90e1e014c043883f0ffa0092000c02f09ee00a4051803b005e001c48282bb020a00a44768a0f1496000446a828304fe0a6441f89b512261a34535805300aa000c2a78523008a001c34d88d9096e175c28e879f11450116073813511be2c7a01dc7eb0076292c05187eb0042001c4cc808c8077292c0038065120a26d43b6891d141e215c04380771496001c03289b5141e01140038a4b13321a4c346803b00aa04644474045808a015203bc83f12a61ff434989e7004b009406c821880cb09141aa80248077292c010803b000d0156003895f12ba08b445980070f5229ac003895b12b223b41d2851d0f3e188c2b3854b0949014e003895b11da1c4448384b70f5100a602989b509ee215c0178a0f057600a42cc808904a2292c0518905122629bc23a8693160e000c45f8515091e09fc3f58999004200ea029c4f70146001c02b810715e500ee2a780cf1656173a014c105195201745fa8b6b015e094427b8c6501ba1d2c31d8065012a0d4401787ff1616362c3fe87f90b0e31dc6ee80770146382427e80f91cda02844f9891517be001c48e851b0126115c01d85570cd22aac01487f910ae292c1aa8b21045a20942c7888e805333a4445832700aa288403f807d00521e741bc868518ca03e42ab86691b16215c5258e090b7637246bb8a410062014c30a8a4710fe043c46f882f1d1205340648123045a0cec32e8cbf0a15024e05180a1055a00bc3ff88db06220c2c29184f71496266448281050ffa1fe442b8093123a037c01b852d06aa036206fc447087d036611c88f3043502860ba81730fd614b4050409394960e0404987ab004206cc1358154812702340da822c80cb00bc507885709ee))) (q (q (ReplayFast.packedGroup 6 0x161c63b80f9001639b45288e0900122fd400280070022000441381b50d52362c05880430aae37245d3826d012e003c5288015005a006c009888e801f293465f8a4309fa00c4028879d06f2207c6bb8a410f5a291c0128c65006d0036525800713322944015892f126a003435786e4801b0064528800b000e00444a88978801700d4003800b004e292a005c00714a20054000801714961abc01d800714a2207c5268a4f002a000400b800d000e29444138d8b0b0e016c65480a10c6e207c6bb8ce9139e19846e489ad146e012c04b8005149a13f44b1875d14120144704879d06f2002400c89b5149620b4357899918ca094465f80f9005a2fd40498bdf017629ac54d817b02f21eac0058b1f0a9222c41a087170b7a290c52087ad06a600e463b8037156a01dc0a68ddd027900365258999001a00440108907109624d4007403b926a2c7a01cc01908be05b404d403780122fd402d8ca917be1b4a000c001076d00d6000807c805f000403e402d80020162015c00101b500a60008084804f000403c4025800201aa010c001013d0076000808280370004059401780021f3a00ac00101d1004e000802e80230004016400d800200a2004c81f00b6293c1478019088e003452680110012117c1d48013026a05fc1f3840d07e625ec18888270609004e0008007149e00345268a4b13322944007869b00bd004615d8018801f006415d805b051e111c59880108013000400c8007005a29441db8009001e004c07a8029125e24d449f883f0d1a1ff419787a313022c9c52540138002001c52883b70f9d00464d1881101d61112007c00101d22942006c001000e294407483b7011620bc017803710f1002e0008bb5000e302c60486530b5e00b452883b7003221844ab8b530ff227f2002c001000e016c6548bdf1496056c3718079197d00060008035000500060018001002a293a000c005103e35dc4138d8b0eba04146548c7700161d140008bdf075a1d2c32a85870cc200345fa809515822eac04b8c650022006c126800309ee237c07c8025120626d45288e090026032473685bd001e209c0088a51004a004c48189b514361a444a98a4f12c2000c1d88447051e15a2007ca4d197e094400b8c0b001e302200bc56d148203cc028879d06f237746bb8e09148203cc6f380f1148e00f40dc401589ee05cc0ba843b01cd004646f8001004a240c5288011036a0054185837d048e005c50e8a1b0dfd005e04388c914960094082877f0f56040a00ac81f000200944818a51002206d42c18b47000613dc46f82bb002e108c21b801d0ff22c043fe8015045a293c1728555004e0004001843709ee237c0128903136a294434880cb12a6292c4cc8021018a111425b866d14d6057a013ca4d123a292c4cc802101de1a6c4c7401d800613dc21884370846009448182bb14962664010881f14a2009452782e516aa155441f89330889005e002881f1aee362c3ae8105195231dc005874500022f7c1d6874b0caa161c330800d17ea09b407c8b9f066e2b045d580971cda000c01289030576294470488db055a27145268cbf18ca15b452080f300a21e741bc8dc90f5a37740704015800613dc46f80c9004900460088a4e8027000c27b812e8023000c52584f7008a033422f83bd0576037406f8053077e0ccc52684030fd6030446d80151115003e2ab86530ff20242006c00307620004001801108c2108c0068a4f01ba0ccc3f58025001e240c52881b509ee20345aa84eb0a6a176c47788c311b21bc43d18053020a237c40f82bb1496032401080c30b560bdc0b188ab02c203dc23c878915de0364293834705ca00540d640118006003452780dd06661fac27b82bb088e10fa007c00309ee29441de8065101a2d545258a4d15761f14348815d0d5e003a006c00309ee004400b83c301ce293a000c00d1496000c5288025015a011c2968a4f009a0004526846d09c2223a006c06f0152004c006800314a20094527838900e20aa40338a4d0112287427b807500aa0f4448d86910bbe1864030803f019d003e012890300550016525800517be0414527800309ee00745fa8ca918ca01040808027017202dc04c808100d200e401d816d049632f46058c09099a131c1c482bb08c6045c0074041800a2f7c0ad8c65149e000c27b801d17ea29440128105195201040018049018202d2024c105195200745fa80af018233a2020ca4d197e010427e82510146035455b87050dc603440b68287046e1dfc1a084631332302c60485390ca6045c2c185570b5e147c09687f9143a17d44e082be800b293c00e8bf5000600940828ca904762b1402b80ad009a01ec0468385165a293465e86e300da29f466a87490fbe2c8400280d6803b176c02e8049003a293a026c0a301f900760018ac5017e04d4046838500f608ec52888ef008e01fc5268cbd009a1f7c027801d0a5d013e528809d137501365258025133231941408ac9020a32a43718a5112c633a405389650f32186c222404b9b1603ea024c05d0092293465e800317be012c52580c11499012e674804f016a31da024cbdf00060414654804b01f213dc0ad80490182292a024cce90e0a0124026404b815604145ef8ca902b6018c67480e5149e012c0128b2100061adc11b823d08c6093c3df82bb14a201cc3618903136a06d40478ad3106e) (ReplayFast.packedGroup 2 0x1411d8a4d00521e4405280c707ca0f3446d842f085a08aa004c001149e0e1403d8003015a08ec57d80d30a5e0a2415d8001149e0e1403d8003088e02f41764007800e000452783850066000a003c001149e0e14011823b051e1d9c3ed4005802a2942000c03519d2016c65480a117be00341d6874b146e)) (q (ReplayFast.packedGroup 1 0x1c0028a4d0052007400d80130a1d002600080230012001c16c82df05920b54527838500f602b411d87db003e000452783850fb600bc03d8003015a) (ReplayFast.packedGroup 0 0x18005000200bc1ce400580020014011823b149e01ec40940058012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880081008000000800020000000001000200440a0000824100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880081008000000800020000000001000200440a0000824100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880081008000000800020000000001000200440a0000824100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 50, 53, 59, 77, 79, 86, 90, 101, 116, 157, 175, 203, 212, 219, 231, 235, 250] 0x4000880081008000000800020000000001000200440a0000824100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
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
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 58 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j18.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
