import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21c434867) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e26c4781f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023846c8d1)) (.fork (leaf 0x20220438841) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822c4568a9) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61ec39833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x15222414809)) (.fork (leaf 0x1d62b45588b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xc6d8623e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2b452825) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2444788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb6565234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd5da4246)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3346284d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1c22844e891) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e639c718c3)) (.fork (leaf 0x15623c45883) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xce595242)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233448851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x6a054)) (.fork (leaf 0x1622a453889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee39c63867)) (.fork (leaf 0x16228448889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xbf57723a)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1c23746689d)) (.fork (leaf 0x102a03) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422744681d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xdc5b1360)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21e434865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4e821) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ea3946a8c5)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e2644b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xca58d240)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x109145) (leaf 0x85)) (.fork (leaf 0x16e2bc538a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c63867)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xba56d236)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e434859) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1b235c2c857)) (.fork (leaf 0x1de2fc5788f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xd95ab248)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b435865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1161e3)) (.fork (leaf 0x15a2744888d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb255d2b8)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be35c69857)) (.fork (leaf 0xfe1dc39867) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3946686d)) (.fork (leaf 0x1b22644b889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd1d9c336)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a625c49883) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xc357f23c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021f42e83d) (leaf 0x110619268))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c4578a9) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2844f89b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdf5b724c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 48 1 4 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 9 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d21a433849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x14624c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2ec578ab)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc8589310)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0x12b826))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e27c4788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb8569236)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1b235c6a859)) (.fork (leaf 0x106a0b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1762744d81b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x124898)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2444688b) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21dc39857) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x111197) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x122894)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2102202402803004)) (.fork (leaf 0x1722a452889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c728c9)) (.fork (leaf 0x12e25449883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc157b2f4)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43d83d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c4578ad) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e638c69873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdd5b3364)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1922a444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1da3ac668cb)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21d432855) (leaf 0x130830))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x121812)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x5602c)) (.fork (leaf 0x16e2bc53827) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a224447889) (leaf 0x125643484))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xbd5732e4)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb215422815) (leaf 0xde1ac33863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4748d1)) (.fork (leaf 0x1422744d895) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xdb5af24a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1b43582d) (leaf 0x12a824))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2744680d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb4561234)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b22844c889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x123896)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba35469855)) (.fork (leaf 0xf61dc39833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x14620c11803)) (.fork (leaf 0x1762b4558a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239464869)) (.fork (leaf 0x16a2644a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xc4d82302)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c457831) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1be2844f81f) (leaf 0x145683286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe05b924c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21a433829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13e25c4781f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822c456891) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea3746a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16a2744c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x10218428821) (leaf 0xc758730c)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10616d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x110a1f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e27c4888f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11b806)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3ac738af)) (.fork (leaf 0x1762744d893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd65a5348)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ec35863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844e821) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19626c45883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1da3ac728e3)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3646b897)) (.fork (leaf 0x10a175) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b44682d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcf597242)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x10616f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x72064)) (.fork (leaf 0x1d22a453889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc05792f0)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43d86d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdcdb2362)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21a432829) (leaf 0x128820))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c22844f899) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1de39c678c7)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc32855) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xcb58f240)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a233c66891)) (.fork (leaf 0x1de1bc35867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xae12423843) (leaf 0x87)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee39c71867)) (.fork (leaf 0x14224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbc5712e0)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133836))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd219c32863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x114a27)) (.fork (leaf 0x10f19b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x12581a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a233c6588f)) (.fork (leaf 0xda1ac3284d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2b44888d) (leaf 0x138840))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb355f2bc)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ae34c63857)) (.fork (leaf 0xee1cc33857) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1da3345686d)) (.fork (leaf 0x1b22644a889) (leaf 0x140850))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xd2d9e33a)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235469895)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb214424809) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc568ab) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc3d802fe)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc54831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be2844f897) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdfdb824c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d21c434865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ce394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ba354668c5)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba1540e815)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x13e84c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x120890)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3382f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x102145) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c718a7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb956b236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23646b899)) (.fork (leaf 0x1021e43a859) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e29c4782f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xd85a9248)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x10f1e3)) (.fork (leaf 0x19a2744688b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb155b2b4)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xf21dc33837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd159b244)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2402803004003004)) (.fork (leaf 0x1722c454889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c72869)) (.fork (leaf 0x1a625449883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f43a85d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12689c)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61b43582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422744c821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d639c718a3)) (.fork (leaf 0x13623445883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1b235c6a8d3)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be3646b897)) (.fork (leaf 0x1ea1d432855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2c45682d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x5b036)) (.fork (leaf 0x1161a7) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16224446889) (leaf 0x125e44486))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11d80a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xba15422815) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ee3d479873)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdbdb035e)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21b43282d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da39452865)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1dc33857) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda19426845)) (.fork (leaf 0x17e2c45788f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xd4da2246)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1aa34c62855)) (.fork (leaf 0xf61cc31833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12222408809)) (.fork (leaf 0x1762b45588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1de3b47586b)) (.fork (leaf 0x16a2744a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11f88e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x116a2b)) (.fork (leaf 0x2022043e841) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be27c4d897) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe0dba24c)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d63346588b)) (.fork (leaf 0xf21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1be27c4d81f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x202384688a1)) (.fork (leaf 0x12622c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc31833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x19222424809)) (.fork (leaf 0x1762bc558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16a25449815) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xc758723e)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d452825) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e27c4888f) (leaf 0x139842))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee19c2b837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe214427849) (leaf 0xde19c27847)) (.fork (leaf 0x15e2ac4782f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd5da4346)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3746688d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227448821) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e639c718a3)) (.fork (leaf 0x15626c45883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1d239c728e3)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c63857)) (.fork (leaf 0x105175) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1422741081d)) (.fork (leaf 0x15a2944682d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xced96242)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae354698c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x6d05a)) (.fork (leaf 0x1722a453889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a228448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xbfd782ee)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021f43d875) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xdcdb224a)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a432849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822844f899) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x115623444))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1be35c678c7)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10914b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d62ec5588b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd619431843) (leaf 0xcad8e240)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c718c7)) (.fork (leaf 0x12223c46889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbbd702de)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e42c839) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc4782f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de33c5786f)) (.fork (leaf 0x10d19b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd9dac248)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43582d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da39471865)) (.fork (leaf 0x19a2744888d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1dc39857) (leaf 0x105e04262))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1622b41882d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722644a889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xd259d338)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1141d3)) (.fork (leaf 0xf61d439833) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2b4558a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a626c49883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4d81f) (leaf 0x144681286))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdf5b736c)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1de3ac578ab)) (leaf 0x3603c0600b11582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc5582b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d632c5586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x120810)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16e2bc548a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e27c4788b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb8d6a236)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43a869) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3ac678af)) (.fork (leaf 0x17627c4d893) (leaf 0x141852))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd7da8248)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3582b) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1c629c51883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x15a2744688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb0d5a2b2)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21dc33857) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e635469893)) (.fork (leaf 0x1021c437869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22a452889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c728a9)) (.fork (leaf 0x13625449883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43a86d) (leaf 0x134838))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc56891) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12681c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61b43584b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844e899) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1de3ac678cb)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1d432855) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xba16c0e81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x121892)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5a034)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce38c53867)) (.fork (leaf 0x14224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x10615d) (leaf 0xbdd742e6)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1422744d88d) (leaf 0x142854))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdbdb024a)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239452865)) (.fork (leaf 0x19a2b44680d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb4d62234)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc2b837) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20230440841)) (.fork (leaf 0x1622bc5388f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b22e44c889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xea19422825) (leaf 0xd45a1246)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61dc39833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x18620c21803)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2644a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11f80e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2022043f841) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe05b9370)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1da3ac568ab)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ea35462855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc5588b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc7d8830e)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10a16d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb7d68236)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1762744d88b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x124818)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844e821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac738e3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xda19416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x110197) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x122814)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae35469893)) (.fork (leaf 0x10a16f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x79072)) (.fork (leaf 0x1622a452889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x340580a012223846010) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021f43d85d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdd5b324a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61b435863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4c821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1a233c668cb)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe619431843) (leaf 0xcbd9031e)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12c828))) (.fork (.fork (leaf 0xce12423843) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbcd722e2)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235464859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xea1cc32863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c4778e9)) (.fork (leaf 0x11219b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12589a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de344678c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x112a23)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11a804)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee35c69857)) (.fork (leaf 0xee1cc33837) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2c4578ab) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1722844c889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd219422825) (leaf 0x123816)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba35469895)) (.fork (leaf 0x1e61d439833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13a2644a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc4581300)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822c457891) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdfdb836e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21a432849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227c4e891) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1da394668c5)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc9d8c240)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x105145) (leaf 0x5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3a473867)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb9d6c236)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021e43a839) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1b23542c855)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c678af)) (.fork (leaf 0x17626c4581b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xd8daa248)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1131e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb1d5c2b6)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be35c69897)) (.fork (leaf 0xf21dc2b837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xee19c1b827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da394668ad)) (.fork (leaf 0x1722644b889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xd1d9c244)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635c69893)) (.fork (leaf 0xf61dc3a873) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22e454889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13625c49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021f43a83d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc56831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4d88f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdedb624c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844e891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d639c71863)) (.fork (leaf 0x13623c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be3646b857)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2b45288d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcdd94242)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a233464851)) (.fork (leaf 0xde19c2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x5d03a)) (.fork (leaf 0x15229c52889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x126645274))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11d88a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf61cc3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023e440879)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13a26c4a81d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdc5b124a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1b43282d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10e18d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1dc33837) (leaf 0x132834))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xea1942a845)) (.fork (leaf 0x1de2fc588af) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e2744d893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd55a3246)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61ec39863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1aa2744a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xc658523e)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023846f8d9)) (.fork (leaf 0x2022043c841) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e22c457831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xe0dba372)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc1613383e486072444489813285ff1ab452c42fd82a6080217dc805100e04ca17cc3f707f204d217bc3ad075604c217ac88b14c10bbe46b88dd026d0b960a1827885c70fe40a183c485bf0fe40a183c685bb09741fb82d787de2ab41f442d594ba0534109820285a71c1c3828a72852f3b0c762829714062982168c91d123604ca167cc9f19650b364498a60854b0e2c15242cb9d5a056c75742c99c0a0c5c70342c7826e1f2444942c59522040a161c33514c50afe6eb8dec857b272c3fd8990856f39040ac8e428567272c4cc42ad9d9e0ab2158c33514c50a4e1498ed8855b0a4c76b429d853a2982155ca1f142629ca152c49509190a8e50f87a514990a8624a8488853f0cdc531429d85de2afc178429b9396264214cce7b07f639f214bcec3093a3b1214ac84b15d62122149ced302ba3b52069c0d302650a4619a8a6284fb21444298a7284f728545108a7284f30f1455f83c684ef210c58b884084eb297c3b7422b84562982139c3eb158a0fb2138c9a704df272c136c7fb132109ae0ae84d4810b02142c78a60809f0f041e4804f07ee04d2132ca590a6a1bac3594259828e18cc316425582aa0f92129ca67140227b2127c7010e0a08a2126c6530db109060a386330c5908f618a8311026908de3a98230846b211458a8848846724844918132846321544278136845f0e2c247422d896e1212114c8c3045108ae096888f0453231c09b4227821a043c09a422194ba12ec04d82008433218c4338132825b2984445812d111d085e03f80ea841f3bd4782417982f2353a106c1791a99082e0bc8d4a83ff05e46a441fd82f2351a07cc0f918c507ee07c8c6083f303e462f41f781f231720fac0f918b505860b08c5483e3058462941ef82c231420f3c161189d07860b08c4c82c7058c61b41df82c630d20eec1631865074e0b18c30839f058c61741c9832e2f420e3c197179d07160cb8bcc8367065c5e541b1815a2eba0c0c181173d06ae0c08b9c8307060c5c8419b83062e3a0b8cb81033605c45b941a183362dba0ceca550fc5062652a865a82ff1b8c57586e082fb1b9c31c86b082f3350c0008d4482cf30e43208c3a803f03fc00f810482cb2494493813282c730ac0a38c2c82c33124625815782ae297207dcc39155230ea07ccc5702a23162057c0f91801002e0058c11180203ec005817b032e30440578bc117a22f8c0058c1317f22fb207dcbd515422f5a057cc01176e2a545dc400b833a02bc0cb8bd302f62f140c48bb503022e9407d816302ca059c0bc816100163c0c7808b348017002c5a1416182c22d420bcc17d16b5059e0bc8b6882cb059c5bc416382c62e2207dc17f172d02be0cb817b015a06040c18be717d22f545eb8bd117822f0c5db8bb1173e2e4407d817102ca2dc45b98b6d16c202bc5af40fb970203ec5bd419d97fa2fb20cdc19b16ba04e45af419b82ca2d820cbcbc702922f220bdc0ad03122eca056c197033605ec0b8816517062e145be8b7116e62db45b080ad16bd066e0c18b92832f06045d041898312060c0bf8b94831306045d141839716000c5c64181973204fc5cd417f82c605ec5c3416382ce058c5bb416782f2059c5b3417982fa05e45ac417d82fa05fc7808eff166505fe0058b4082fb05845a7417b82c605c45ba416382ce058c5b2416782f2059c5ab417982f205ec77f8efd166105ee0058b3e82f305845a6417182c605945b1416382ce058c5aa416782ce05c477e8efb165d05c60058b3c82cf05845a5416582c62d4c0b281671df23bdc595416780162ce20b2c161168d058e0b181651df63be4596416580162cea0b1cb4902c3294c5a2400b949e2cda004c00915c6002a0afc00915c2002a0aec00915be002a0adc00915ba002a0acc00915a6002a003c0091576002a002c0051506001a0a8c0051502001a0a4c00514fe001a001c00514fa001a000c00114f6000a0a3c00114f2000a09fc00114ee000a09cc00114ea000a09bca5514a229ba09aca53149e29b2099ca5114aa29aa098ca4f14a629a2097ca4b001504b63f78006824f1fac00341218fce001a08cc7b9000504263db800281fb19b400340f58cce001a073c663000d0396330800681c7197c00340dd8c56000a06dc5bb000d035e2d9800681a715cc00140cf8aca001a066c55d000d032e2ac80068193154c00340b38a4a000a058c51f000502be28e8002815b146c00140ab800e146400240a9800e144c00240a7800e144400240a5800e143c00240a38006143400040a18006142c000408b8006142400040898006141400040878006140c000408180121404005407d801213fc0054077801213f40054075801213ec005407389ce0022038c4e3001101b6269800880d7133c0044069899a0022033c2790009019613b800480c709cc002406184e2001202fc26f00090176136800480b709ac0024059846e000202bc167000901560b28004809f058c002404b82b60012022c1390001010e09b8000808304d4000403f8166001201cc0ad000900be0548004805b029c0024029814a0012013c073000100960358004804701a4002402180c2001200fc05d000900760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080150005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x7c405d8181188911f60ce8c8088f7067463f41c99dbe0722149ced105250a5e760829688f33afc14b439f9d7a0e7a23bcebb073d0b2e74c82ca88e73a5c16543359d2a0cd2238ce9306690836747820c841738cc10541ff9c6207fa15bce2f056e38d471d42b7856e391a1bdcda306db0d8c6c741f79ac207da0f7cd5f03dd079e6ad81e686d7355c0e94363800e0dac1b68d5506c6359a1b6c36d1ae90dae1b58d8282f334940bc41b39a4606ca0d5cd1f035507f668d81a0800f11bc0fe80071a320dec6954007800e34e2237cd0308db33bc235ccd908d3330c1b7ccb106d332741b3cc8903eb073c63b41e19836066a0e7c36506ce07d40f08c3d1832073a1b3cc6718d10d96601834397b22fba04fcb6d013d083e5b5809e8393083c0e483671dd507260e48ef2841f083c1a183671dd10d0e0e48ef085970b2c75583691d450b2e1658eb4866b0cd475483691d410cd61658eb2841b083475383691d3d08361658eb08417082c71a8e3e84170adc72541ff83fe38d471e41ff856e39220fcc1f91c6a38e20fcc2b71c8907de0fb81f906c635ba0fcc36d1af907de1b58d8a83df07bc0fb83631ad907de1b68d7a83df0dac6c441e783ce07bc1b18d6a83df0db46bc41e786d6361a0e9c1d303ce0d8c6b441e786da35da0e9c36b1b0905e60bc81d306f634ca0e9c0071a8106ce10681b306f634c20d9c0071a7d06ae10581ab06f634ba0d5c0071a7906860ff81a106f634b20d0c0071a7506760ce81f9017631040f7419d98ce31b20cdc19b03ee079c0e98c3e8337319c635409f8366027c1b281ab033606841b7418994c604e42e78131051a0cd20bbc15712ca09a40c48343033904ee0a38177029e04ea1b9ce051c0e0c641b9438386960e0a0b1ca6302c50d7e25a835e816b051c1c78141027501e609f80b5012e01e2150c2a114cd0b961fc82e482b30564468890488cf04fc03f807888cb00245264463944a28ac12a8a5c85470024151445989be26420bec17d14b10c261838ac50611115e52d872515de1c8a0b4c15107f2052c0dc814302d111562448a66858b0b140834447890a299a222c48d14cd110e3908a5a88771c7c52d44398d662962175c2eb14c110d600087bc82bb05745204431800a1fda0afc15f09e503be0778a5688470cf4531440f8676298a206c76d14bd102e3b48a5e881322445304403911a298211cc001047110064478a6087fb000c2b343fb828e04ea176c2ed14c10bce1798a6085e30bc453043e1827e01e2079c0f314ad03ae0758a5681db03b452b40f181e2295a015c13900550f7e0ad846c832b065452c418f831e2962037c00300dd062e0c58a588323064452c4193832629621edc1470c5908161028a5c840f081c52e420384062972104c20914b90f5e3588a5887a71aac52c43d182be291a1e7c9f314cd0f360048a4c87971dbc52f43bf8e3a296a1dec9f114cd0eee4f68a66877304fc2ba41dd8ece297a0e2c00909f1060e1fe840314e100f601e853b14b102ee0ee80bb183e305c60a811514ad03060608a628177071452b8bed17e2060c5ea80bb17ad06360c68a58876b130c0aa80ae876303140618130875b088c02680fe875732643778c9a872b0e5409843a9938a0e864ca8b1913190dbe1b78b7e852f0a5c764439f852e3b1a0e2c1c518150d961b28baa813f027c5dd438794ba02741118200870b26344c882d11036149a1c1ca6106a61f3444942c19b6a0b046db43819c0a2324703437f8dfa075409b837d800a04d21bdcd29018e349a1bcccfb19be335a1bacdb510ae36da1b9c8d314e50cfe531833515360cfa074ca5701d62a6407443718f3e1d9a1afc26707dd08b60aa83ec838f26841ad41b184620d7c09b419782a629720bdc9fb13ee29ca0b1c33b158e0cd20b0c9cb05f6263207dc8c5118229ca07cc22d14cd03de22c816f085d031e3d18a5e815f117c18240ad8272149a02cc04500b204c2005c0fb06e203e40b08181188e058c0e381b1001602b40bd8197184e30546148bd517da02bc5ea8c15174e031c52b40af975e2f0c0578bd5182a03dc5db40af97a22efc5e78be517f202bc60641b183622f7c5f68bf4838f2fb40e38bf9181e002c614437198ce31c207dcc8519060dc463980fb18e90dc60c08c4303e207ec0efcc6718dd06060ef8371038a303c0c081c717f50dc661281c5181230046118c17154a30520e2c18117ea2fb20c1c17117b506060b881b117c105c60e2837106e606040c1836f02e10dce1b28bac86e3027c5de436f96f615445be40079a6a001c69b436d9ae200146b9436b9afe1ffc6c043699d3626a474e4297852e3b1424b8ec2852f0a5c53343679dca057c77341c99dda002477741c783622f940e4809f02f62f020d8c1c706ce0d940d84367813e2efa1b2cba714b62ea40428a5686c735941348d628403080452e43618c7e1c7204fcbb7013e2ee21afc7c910650d7647188df14e50d6e4ca8b1b131d0d663918a5a869f39ec2068e7c8687197447e87e486831fec4cf899286730bec420433394b6280438f43319cf6100473e40cf8dba03940678136865f0ca43aa827c865b2224530432b83ae29c2072c6d901ca1b72194c7590eba08c218fcceb19da1d8452d43199c0a381c16488db14c10c5e53389eb163e27ca189c48b14cd0c3e180805d060d)) (q (ReplayFast.packedGroup 6 0xade29882b682cf059c23d41fd8a3e07f20f3c51f03cd00f60b3803d06de342a0f7c51f03dd121628f8484833b059c0ce418182ce06020e7c03d02ce073a05dc1670175001e0b3851f007a001a1b3c167007a0d9a1b4c167007a0da20d0c03d02ce147c0d08dce86c700f40b383628b3b00f40b3836f1a090d960b3803d06c907d60b3803d03e907860b3803d03c1027e0b3803d013d11fe005847e899b14cc26642cb8a660b2a19ac533066911c62998470897315f425c44b18afa12c20ffc53103fd082e2988e270415166e2be8e52897f15f472a42498f9e092453041c5897e113c11284dd038903ce52b810f006a03ca2ccc15307f5107620e89a91321165e09882630601165652f82510f3e04cc2e581dc86e30dc452f453f86f232fc66440f18ebe1d6c09b40ef81e22a1407744038fba14fa200c403161a10022c9c86910d604ca2c8c0b90209163e03081348b1b0c6c1918a70810b021452d428185020a14098433b94c60d2c19d458b94ba130c0aa82028b0f00f40b381f507560b3a2c2c2c11b5236346ca433d94c60d2c19e4583852611dc156857a8af3298c1418337869a0cda23ec99f132d002e0b3847d0b06321c2bf85790015160e0ce800a8aff0704639457d9c9a0e9c7274167987230ec2be816714b515f60a28a588a67272c752403d807a295a28fc51f0a662982298c53114ad15ee77181c88af3060405d4577875631d22bac26708a20f92152ca67096a0a922b9c97b12f204da230c46108a62642280c29d0a0204d22b8c84701ca08c2188c25d06220c2a2b7cc17022a30522b6c03100550a7e14f8a62885f114c21741f387d607cc1f7456b9396153c4204341826619141a043fd85a60ff22b4c2f904e501ee047807a8acf18543098a728acb298c144833e8a5708c429545298a5220ca2b1c4b7091d05f652c86e70c7205f45738438811b023403d446594421192221ce6f1d01083e0a583f904e505c652d843b15f2110a04fcbed02e100f6107803d013d15866ca8da8853b298404183150539070664c81c119350c9e70283271c0d157e52c813509d200d4281451990aa14622aec4c304ce0c04568830c868305941a044c7898e12dc1de455b87d22b0c1f645599cbe39ba2abc09d01fd092e53087cf149e092a2aacc990dfa326a2a9c4c5096a0ef22a1c107061e089a177c9250a7d036e70282ef1c0d035e06d80d7080110f621e83de88cb271c232454184c60f9229fc7c3086914f61458287026114ee4228b13108d14e62a28844857b269c15e453799321bd464d45339aa209246a945319c520d5c715451f9aa21f3c6a943f587ea147a296cceb0eb633b2295c13703621f24294cae7106113ce13182d6868304cc31783da86070c0c1a0444d889a29c2067cdfd1c2101ee03d83e0819702a405280cb019d014602884f28a4f08c409b87d710950a7e1a5829e8a4b0f4c06683d68a471f844e1884a8a431334238829308ee077c15681fa8a3f0fcc538451d82ae0f9228dccc919bd14662898b130a2f151c4e588468a2b20b4586882e8a27151c4e5884481c7038c22b45118a5e04ca163c3f3089a0fb2115ca61045608a42c482c68a1f29843e68a0d05e9143652e84c302aa0e1a24eca11093a29821acc3bf01ae0d621dac235076902f605e80bf0261142e09980ac8a13076c0ec84e28a0f09a445f83008a0b26e44cd89968a0729640c78aa703291406530824506220bca0b9c173026113fe29780ac871b0e3c1c68130874f24a41d38a6689fb272c4c643b582aa130c1da8849108a09a423083e489f704dc11887d9109513e6485890d026513de24e849507790e564b4896b026d0e4e1c9839489eb00d417c44f3806202fc0b6802a89e3098c11c42a5854a299a277ca670976111c276c1db03b204c2206c7950eea1032275c14f07f50e8e1d283a3026113a60dc81bd0269139e4d3835a89cb125424743b98b960ee21abc35711ce2982271c28d051e04c2270c915122e04ca26ace111c260b246fc8ddb1bc9134e52f87790795134652b80f3151a03b2267ce5d1ce107e67288e2d03f111e67048e1a88e737846fd446f9bc237d2236cdbb1b9d11ae6c88da486d736446d541fd83fa0daa234ccf11a090dfe6788d0a86cf0d9c66d437b998a336a1bbccc519c10d961b28cb2839f073c648436d98f232421b1c1cf1915074e63c8c8a8343001c1bd8dbc800f001c1b68da6800f0d8c0d081d3000e35621b1c3631b2506861bb81a108de34721bbc36f08da341a1b7c36908d633ca1b4c36708d233721b3c36706de331a1b3c36506d232d21b2c1f506ce32820fac1cf03ea32320e7c1e1039e31ea1a1c6f5039a0dfa128ca5f0f3e17343b3419b86ee09420b8c171180a066c1b28c1c83c305c40f08343180d0a5e239829685970b2c23c44cd88e611e2265ce771d15132673c8e88897b39dc74444b99cae39a2258ce571ccd12ae712820a894f380c70b44a39c02385a24fce031c29125e7008e14891b375c6f7448b9b62371a244cdb31b8d121e6d98dc8890b07dc6ce41799a2205e2241cd1302f112066748cfe88ff32ec668400b801632b223ec00b195505c623e817117b911f65ec8bf283933b740e441fb9db607220f8cedd1dc1077e76d8ee0817702ec64a419d8176324a005c0bb0016325a0c0c19d18f902ee23e81df03f6) (ReplayFast.packedGroup 6 0xd8652d8a0d06c11916675864519d916a63fd85a88cd31d5c5394513990e19a2065c0cb0a2519a61b186688bcf12f42df85e68b070cd42c1466b8c8a04d2190ce050642381a334c2cf0aee173a2f3ce731cbe3a1473785e70b05199e37a86fd026d19966758cf4825b261c1dd40d7825a035c09b44fb89f604da331c84715d2212a326c859026d11de23b82ac8c4712442498a7089ab193426a45cf995e188c2e745218c9a14822c3ccaf0c46161a23dc64d08f511b66e5846c807b188c657803c891b372c24642bf9b960afa0e7c623039d0d9e3118caf06cd0da63118caf06d10d8e31183628b3b188c657859c86cb188c657836483eb188c0fa409f8c46027a167ccaf059d11fe657847e801732bc0058cbb19a50a4e3268292855b193415646619b96374a32fccaf197119766578cb68cb7372c6ea46598aa20b12159c99f121e1fec15944fb8fb213ec5748846895308c429d43fb91ea152c420432f94ce12442548444846f0cbc11b827c806705041fd402b806600aa08bc21f022e177a0d0c8f50ad5001e6578dcb0c46001c23684790341160e32682cb0b05065e0cb85a68caf130c2dd46558a9e272c36e437f86fe06aa329c9a9131d194653389ff0775193e4cf890f131d015e0338057026911e623c8da08c9b3b2c2628ecc86f333941bc464b82ae13144b1855a8c8f299c48c83ce8c8b085452e46438ffe030414844eb828213aa29fccd719c614fa320ca6709760c4a313c0890a9a189a189ca670626111a011c023026918f6531834d0c5518ee3cf83ca854316fc739417594ce12ec150417382ea05ca234c46903f918de2a688468c6b33ac1098cec8c63085465f8ced199217121aaca5701060d54077462d94c6108c565840e8c57298c05c84228c53188c600856f03e9189e17d853a8c4b12ec1c341e183c2188e5ea80c117ad18866658cdf0c09187e2f18dac8c3b02e4207461b89be298a30cc801100604ca189cad7062512ae19088d70955184652b810f0c2114ce26185328c2f099c26185328c2b0c540498308897f02741804311835633d4684404180820802179c23d06220c1c049813480730bac01c82f2816b054c05a41ab897e06aa0fec4bf03f906ce25f81b2890712fc2414179897e05e2003c4bf000d068625f81a08c270274184801f047912ae255813480570314026802a81eb19141ed80f50dc9184652b803509a10fc64e5898c861705541f8402d861600b4180457b896a13141e744d59bca37fc253856d097a1334149857b055a11dc2388e851ce616fc2ed8e1109aa183e1c08df0836308c40d885350a290f064d48933074e0f02078c0f114b5183632686f10dc1182e64c8709193514b62968a5a8c13153c3cf80e48c0f36d442e8db68c0b33dc65f837a887310e457383d6828b051452d45ff840e012c10045fd88a20fc22fdc21d077d16ee0aa85ba8bf3024408245f58eea1e4c1e544439cbe110a2f9c09d060112fe68b821d1a2902ee25f80bb05e2323a05dc0bb194d0bc664c8c9b156a321a02dc05b00ba0bc22f8c06700c60bc210bca57026202f410b425784ae08e212ac4b704a903a652b8355007603a20dfc5cb0b9a04ca0ddc1bf037629c2057c0af08be099c56a83e68bdf31d41b68a59194632940e08c8703a517b615b85eb9c1a383c1c08df108dd17a64e589988bcf3a0419a44818902338c66b451f8b9617340b244b98182102a258c54b0a750dbe1b784b88417082c25c41e7841612c20d5c1ab03cd06760ce8ca6897f02ec65444b9897e12e20fbc4bf1cc907be0f7851f03ee367a2f2c1ef1b35178e0f78d9883ff388c0ff45e18592298406d86fb0dee0dca10ec5e1043a295a2f0ca590f16296a201c7f90805141e531827f08450bbe40082ee89431314283440d881a297a1dcc581077108b625b822c880f127425040b7809a02da198ce7b1cfa0cc4203440188022982232c8f308c90db60b3836c8bbf024408245dd94020ef22edce2103fd094e533892704a517662a786d88baf219453345d59232299a2e9ca0b07a103060608a568ba3041454481068adb0dbc25840b7816e05b42b645cf83ea0d9416781c1190d166e70682b78b36387415b44799b6a2b346db41f988f207e22e4c54f1089171e48e898c893b127452d412b87f205342ad40ef81de295a092c3f5024a04ac17c45c599be33d20f0ca5717da078202fc3e500be0fb20c1c1110226060c1134407880e29c22e1cceb01e233b20a2c1450c8229621f0c09907c117067088e851c4239cc0ff85bf897e398a2dec1530ab516ee22983e48b73114c1f645b794c20914176410181fe2a6408042ed94c20bcc54682ec8b6b027418345b380920b12042c08514ad16c650089f48b5f28041df45ad808e04d22d5c09d14b910d63ef84348b53269c4cc45a7818e297404e82008b4b295c3bc877f14b200d4076418f94b205140c841198ef21dfc0c740d38b42007c1878134816702cc08c80d28b470dd46df45a1821a024c082402f81d600bc07641cd9932326c0e6857d83aa04d2299c09d060114c6088811314e1119e03381348137026c23345219cd612f426682931ce63a142388477055a15ea0f0c56f03c113fe2e6854b09fd12ae0a88136867b298c19e8acb067511ee2998520852f14cc14b436f8a6212aa0fcc57d0a6207e2106c5330419))) (q (q (ReplayFast.packedGroup 6 0x15b425e84cd039211dc23887299d0a39cc2df85db0e4f0b24708436186c2296a392c695075617ba347cc8714b231cc1d5868e8b7b12dc2de472382260412390c4df14c51c163828134848704d4121804e806f295c01b810f01d91c7e32b86808b5f1de42d7414b826a0be40a5471d9c1e0ada38dc2230bf1081e26980c7040d16be2d78a5a8e3315444204083810603ba05ac17301691b4608686d08e2f01fc0774715964e263a389c0c105211c46261830c805b099c016465783c2059c647869503550e76131839d0cad1c3e13185328e1b298c05c834d0c5918be086862e8b3b335c2ce44ef812e13ba0c8c19114b11b5e600856f06c50d4e6c686d683d70d4c52b41cd839a0eac52c41e983d607a407f43e582ae09a41f246db935e1b6a382c2f904b60fba30cca6309be1c1210cc2190c311ab602986ad02051c2e15f84968e1313a40db41a78f06069a1b0c58106c10f5e500822a85a7231416940fd94b618e41eb80fd08ad17765338a010de516e60aa85b8834f238c0d342d3918208a429a82d287a3177453341a793f20f420d2ca5d03b606940d3822083f7115c1eb852503f5181611582290c09167e10c859e8e071c0c07d420194ba088c10047078afe1a5217fc053044619ea0a5c14b0b710b4e16982fe8e0b298c144833e8403297425b815504011c0625b830a8dfb33242e286808df70db41d586948bf304342fc46f782960fe42ad46f58ef21bb2201c92108051bce1de8b290775177e08685de8de302e4111809d01a51bb62058af707951bae67a81b28dd305a409a46e7874e263235fc5e30d7d1b961a2862c8dc7295c5f686288dc327a41d04015802a004c00b855e8bf7370c246418f8a06063c2fd46db8f9a20aa12fc28704bd1b5e6d0837508691b565318345081d0fd61a283f48a0f0d3428341f1817218b20e4c1f103911b4604981068b8312f46f2847b1bfe1702362c2310d891b3e0ec80b48193215429d80c910611b3666b803c8d9709a43f085f28667021419946718b1219c2346c28d0d1a138a364c5e51b5901e60ed80788d8f087407946c58a8e211a361c2310a4e151c29d4665897616d20fdc0fd0451077e0ef81fa87870f0c33246c1813e074a35fcdad0d7b370c32f46bb80760d3407546a5896a111a2f6c4730bd912c63ed82ee815b1fec4e983a1124a249c0b286a5015a12c235ccdff1c211a963cf81a10a9e1f6c36c80dd0ce5199e02382f8876302742e843ad87620eb20e8cc9903a2326a32dc11707e919360868111021e1a92302caef08110f0e66b8a5d0c9a0f0c30244eb9932199c64d4483923a13aa0f7c48303dd05e60bc81ee890b120c242429382f212120f8c29303e1077e14981de891b196c24646b78cb637aa32fc65b1bd106760ce865e817702ec32f41b39a1e06ca32ecca50cb919ce3398a5e81cf039c531461d8c3a298a2d4c9c30b5118963128a5c8c4f021c3134315862a130c04a8267061910be1c4816f086e10ba31ec63d14c50ca61cc832882bf135c0af44ff8ffa13fa177c86905dd015e01f8056875f00d408781bd008e01ba166caef059907f61d781fc80b3298c19f828b00b11866168861887f70fec2cf46b58a6216422d9c10f0b6518363c9860c82bb25c40ae4059850e0162073c34b081d038e07380e28d6714ec2a880fe80570a14015466d82da05ac098459d8b3a07f231ec27f0c7900ae0b6802a8827104c73d4209840200a410446218c3a298a0d5ccd70c4100f601e81aa8cd31f84336431f99d633b418f86688c33186409381328d630b3c1bb43af997e1672056c7fb015a206c230419394b20ebc1d9819183262a140c845ef8bde1972357c3cb15ee102a330cdc10cc11ab606383ca8d57089c2e846a994ce059433746a7874e0e2c33746a582260e2c311804e8d4701c40348a708c63298c1a3c34708450cde19b8a628a43125c6fe85208927097409a43c3859e001431881cc823f305c08f8c1485eb0f2455383c28437127424a82f482bf10fc24983510436057a350c2d107411a7e09980b10db11a765008a668cd733ac6768213842619aa194c16b065113be11180fe80b3299c32084ef03b6016234dc09d04460402326ccd719ea181434d85c2842b33ac67685c3042a084c1be41f783ee39ca303cdb51b6e181c326469b8aaa0b3a2d1c5a30cc11a666d48690864b03040ee431d9c0a381c18e832514e104a609481248a4338442b685db0b7e148234bcd0d03651a56651865c8d272644592898c8d2336fc330433784fe0cda347c1d3059d0c0604c830088fb1fec23e4413882639f2346c3b107c11a2e1678cca89571e7c2ec439f859e0dea156ce051c0e0c9c255420d841a0e7c15646899b2e36a2255c8dd09551a1e6df86611bc91a1615589f48d0737e42cd46819a1206aa20ac2cf1996337a12fc25f0471030e061809901fd104e2098415026919fe134830088fb241c4e1847c8cfb298c05c85788c93151c36e462f81261742056c1bf0266152c05645a9923216a2275c62f0c920f6a194c1d909d508de19482368cf7027408046798ef2296a33bca570842107c19f46759416281c5394673837e0dc22cfc1330773167c1dc42c1858236322d8c35114e111b648c8a250b6110d6235846c824f1f0c21a4121824e04841664671918e1002337ca6714020eea336c2fb07f5) (ReplayFast.packedGroup 6 0x10ec0b8824b028a29642038433031502d652d85c314c61c8406082b114ba142414684e314ba12ec0cb84d3016a29620b9ca6106020c3443288c9080100ce0b980328333170c3908a5714c606561a5861c829f170c3908a5d0976030453182b10a1218b41c3814f0d1a065417083d9091d065652e84bb013a170c531872101820ac4284814f0d1a021427183870c5a0a3414787ff0446081c530840314b6280452b80d101be03841cd8105021617343018601054606940cc8233076a06540a284a88cc3000427645c392320ea2103c20701821c841c9420792320ea2025c4d3040e031c2d3804b01a5160e2c18a5a860b12d4182452d9bba298423986f4804b295c05e87168043008401282c48953296c21d83bf0efa08da235c6910cc211e423543d394b226bc29783d2891326dc4cd899881e31ffc21140ab815603c2243ce0511a6381a227c9d308a61a4a224ca6710ca0f421dbc15709550bf60eb858c859f297425b82fc84c3321c1d585c484b714fc34b410180ca1c64080423987ee0fe411381030b42199a0f2c4ed01f1078e224844f14e1074e1c482e283570edc1bd40b784b60fdc16c4043890e122423c8dac800729746808681197e296c021838b18ea29640f085ef035619e4664834303c60b3c0e98c87016e272c52d8ced19d61d7c25b800314ae1a6453140b798ea1b8a031c1e103a5010e02185ef03c1010e52b8a630172296c03181e11a021a0452e8cbf199207940d58a57071631d452c823914c6076c25b804302da014c22f8223016e13b408584d709b609840c1830a8473321c0e982cf068619e2101c01d14c5018e0f085ef035631d40318c8703a60b3c52c8a5b068619e20dbc4d709b629c2031c06314b902de531853d05210196029810080c7340434085ef197e33240f28a5b044605540ec81db096e06ac52c81c1059e272c1c58c7514ae2fb43148a630cf2080c67686450ebe1a64001845f00a614f40db87010576019427440038be614b452b80030a9e02dc3ff84a88007296c32284ed0be623d436686cb0fae0fa42e1800300c608e43ff85388d9b23d42a782768d3314b4134869904c613b234cc0b705161ffc39a467999ae32fc68086fc87870f0c34045d194c6138c19f45c5991e1a520f1ca5d19ae078c2e241e583ca335c2e2cceb0b8906ae0d58d010d01007629e86ba802f006c00e8017092a1bca2d8c1830ba1129648c83a883e307c453143f586a20fd2203c1d70dde2962183c21f0d69092e31686d50b61066e1258069080e066c252403f9b420dd434c4029805200fc18346539932326c37c86ff14e517664e585d88a8b151439b463b874e105c3294625997e1b322cbc73f14cd0df631a837d0b8510164fb8a1507790ffe4e2898c86ff127424a83ba84bf125425d848e807b08fc12f40058a9232fc1bd81e10c7606ac52d837f007a19142e180050399093e127870286c3296c3bc83608307060c1ff84050a610d0e64d8c9919d633b4322875f0685138631f83d2829f29740a7862488af05341f6423382ae053c098813f026608cc12c42d588d21914001422f8986165a0f5c44907e60b620e3c2e50252006c0414127896a08ba059c0b3121e071a059ca6310d618fc4ff8a5f0ef212e4205862d03d6295c38682d5122e1384059812685ab194443283cb018e15ec52e809d01a60b5422b41278a5e1b6a001c5c314ba000c31a813480ab246c093402380aa008a1e2ca5f0cf219421c7c141071e0f1239fc90f0e7d0d5652b810d06a91cfe4ff83ba8e7b0d2c041412985ca04a20b2c16514cd1cee02381028e730a3c05b473790aa08d21c9ca6305120ac2019c131072600ca04dc09b026114e642a85388ad30e242b44729896e0e2c095447b9bca37fc253856d097a1ca423d472f9232270c4c6471f9232270c4c640ff857203fa37dc2b70deb0b2470646f3871604a2376c267061904a609a82f902511b962a789cf04990a8e4e682a28caf088c02981b68107295c113808302690a8e47d82a28b9f29640a181b90321161e53385930cdd0ede0f083b68a93161c2e78a588a1704cc2a4850a815b02b452f419d833a326405d818118ea31cc5598c9a83e704340f942d385a62962302c60514c100f601e836586ca195a362c3650e3d03f607e8a588cd3029c3624087810e19a235dc72f14c51a9637a8a5e8d1f1b9453146858d76295a338c67114c116663528a66824f218c093446d90ca11b21d2c3a503b216621ddca67079e2c841dd41a79366069a028c28b00a119463768a5e880721a420143b990ce0ee231dc6fb0bdd17d600b8013039917c61c5822c8bd720746c644c184460f22257c4c305b906ee26084af037516be13487db0a65160e31985ae8a2705ec342446782f60ef2232c5f514bd07ce17c81f304e60fae12e814d044d0f2604e801e808b243c3284041808a01020ffc5eb03fd0ede289868e87671bcc53342ed8c76297a16dce811d6e160a16cc3ef155e0faa122c7a108c9061e53180b90c5904a612282f4824b0b6416d83c880730edc0a183b305da00e42334123824a04a409182f8830b061c0c280ea8953272c254405b8be2016c1f542eb94c20d2c03f82ea8e6b08c433147338a9a272c13b4669938619a2398c227042214c238ac71513211cbe1a5862a8e5b01fc03c445993861162395cdff094e)) (q (ReplayFast.packedGroup 6 0x101e66b84068a0f09342bf868a8283050409d444d828e0f6c0d981c114b231cc126844c83671a2c0d940f994ce0e6c26f80f881ef0a2407b44ef93861a82270c7fb0c9d1356348839487af298443283d6840b0694102443b8dee1c1207ac0f5049a337a0d9ccd719be10ec0d943a58d920e9207ac31101ea0db208bcd95022d12fe2a5859e880f1a2c20344a98d161ac2057c4c3015d0e5e2418136807b0e5c01e448f82de1cba246c4b50716111208bc37d022d11fe53385930bb911ee53184df0561113666b8cdf14ba1bac0d980f5087732fc1cf443994c2377423d44359386171a214c3a70852263220bc3a7082e26a41ad426d935209b2219c79f09a631d40f0441d990e065c1b1841c862f0c5c02589f488430dd421a43a58d7a16141d2440799be0db21efc3811be237e21ebc3d714c108f611e830c879b296421b85ce85fb326464d81d105fa07321bbcd9506ed0bbe2a883de824f270451683cc8003000424a8a6114ba16bc177400180022972062c3cb0d8d000639081270736000410384ed018a0ac214ec29d011e157a0beca590ef205f21b5cd9706d50f864e786368617114c185425784ae04c21eac1e104c231d21ddc267098612fa15dc09d0dd9065e64383d4822f1af41d2807388f236a200fc09d003d0126133838907c201cc17c84510092297c1c484c30aea055c057879f0bb1012602481170512298a08bc2bb0042298c05c8a5680e7298c1448073032e299c26f871306e101ce53181c5051202541c4826703d61c4403980b914ad01ce08b8291084601cc2c6419794be130c057854f071215d40ab879f0db226142038a5b1402295c0cb83bb0059107634585770499101e530831485e3043c39d41e183c21a5432e82f100c50fce6ed8a611cd613521b6ccbf06d90fc6134884886db0db466b839e879f117422642ab8d2a15fc04f417b82f60aac1e743e3873e15fc12c410b8446027405c810a87c3114416c420194ba13b410043df80a61b62167c1d9059d06c652c89af03610f6e1a4853e836314bc0d843d98ff6107204fc09f0d2a197417886c087ab051c647865d04c231d436043b5849a1a2c1d58c7482ff11fc0bf41cf828e073a1d2cdc50cbd0e566e286b68727371424643879b861ada021c5e500850df62f28dae86f7178c02143778bc636ba0d9ccf703650db667b8680833b06746664365833a333a005c19d001502ee05d8ccc869302ec66743018176002a176c54906ed09662a4837a849b152466541e183c20db20b3c1e102cd027e04f836c83e7043c0f941d7935e075a103cacb040d00961b286248023004401241e583ca299a125c4bb0d95007600e8a62837f06fc2854241814a19a2022c04514cd02261268a5e80ab200402a40878112021a055c0a70155087e0f28a6683c70d3430e407b9a0207840b380bb00d21c9403d41d78c7e0e543e68a0d129505364d3871480f701ec0a641b194b21de427040b1836207840b380bb1a022fb4352806901621c940a641b198ea060405d8d0103c217bc03d8ccf02f21a5c29f417f890205fa0a6c179029a1a5a0c4c7fb09f905fe12d8178829b333c29f4147813e059a057c155015d03d632285f50c160df2058c00b090232fc666407b8016333c2404069980215bc0e7405d871202da025c05d0e4202c452b8a6300f6012c02e886500d102c619f8a5680d302e452e84bb013a14242ff80d280bb27a43fd83f08097012c4f487fb09f9012e52f80c700f6219453181b113d21c840ee80c100d61c4c52b840f0d1e0d4425a839b00ba1c8406381dd14c61c4c060840f14ae0f2c10e804b028a106c216818d01be297428483a50d19017621b805d14ae0d440ab80f514b901761ed85930162051c52e821f044619942f981c5040e142407a817f00ba01a40a6815307aa092c0c481d7011a0f7c0108134828f274c22986d881eb0e6c25a821f0cca0714103806903c629c41f683f280f701ec128859280f70dc403d872113961b8203dc1b114be012c432824113d201ea047c21d0ca101ee3218a5715ee03040a384b514c6153c4e584fd01ea0e6c1c9807b01821084158407b84b210b4271807b05ba083c176821d0abe052404782310cfe211a03dc14709c610b41cd84b50caa17640ab8a5d04e6017c103850907f2064c03d857c84b30304158424194be01ac1b840e38f3e1b92025c04b04b2297a025ca5d01c6164c09c886514c61c3c276809d0976090452b804b14b50966180865081c727a452f84e70e42296c2c182590ef2295c2c4887710f6038c25c82310af21fec29443018ef2296a0d8c9e914b206c439084e68363296452f81b10c86093452d42418172295a0d8ca5f060229644f48a5b0b06090412687790b1221dc07180c102c6269c0d8430194b227a443582fb134e17a2170cda11b52168a126c779081504061118100846710e452c422184fa29cc4de884a840f14242b14205865214f20d2c05309dd06662838a62832f1c842b2417394c6135c1a4840e829f173c11340b591ce188452b406b83322984103814f139e170c3908a5d013a12ec0608a6305621b2c3ff85090c5a100c52d8a01016a04fc1f0808502e60f8c11082050b4e087c112806b049a1b942a8810701a2295a035c08514b62804060862d14c61c840998a570a9a0e6c06f80e10dba15c4247875f00d6) (ReplayFast.packedGroup 6 0x1de431f852508a609541348a0d0be21f3400a835901fa07ec09b8573086104de292835901fa04da090ca63032a2982039ca5d044612dc0aa816f08a608042768091012e082403985ac81ef07640a0409b84fe0d1a046ca670716363400d80030b31006e1ba8da10c3e17ec73582991cb63ae46ca803f003610e41c08549054a376a026ca5d05e2027404d403394c60a34148402782aa114c261805f0b7229641ce80b9085e0a3c0194015804e295c52e801514c6130c1c485b9017200a405785bb04d21fec1b886030ad500ce1c48a5902de05542768563006602340c94029844608e200ac0150b52013200ac015004e29740148a57024203dc5314121804e295c52c816f079a297426186f114c503de5308a5902de0f341a5829c80530e24261825d07ee0c2a00ac02714ae29640b783cd086e0e2452e8155009a280407b804d004e295c52c816f071229740aa84c30e42053c047801502b2099c01485fc81ef10bc48c87ff062e25740d18a6301ee0a34147815909da00cc035804b04be04fc09041a394ba130c52b86f114c5063e29281d682f7002c2408cbf033905b60c083db03c105661518a010ff6270c48c86471426194424487750efa0d740bd827d11e208d42a2854b08fe120c27d856702b104865008919062e284c2068403054619440ee84890efa144c1ae827d11e208d433185450a9617dc090813302b20e5a0b5c319090e0ab429a885507f9053e111809d14c602e4391810514b205bc1e681f10de20d4406c80d50376140a09ecd8d1b420dd435f40f1811e0052026c04d01e20f12026ca5d14ae0134533802709be298a078ca5901e22974013842f14c604ee53385090c8103ce53180b9067503c60138a6709be298a061c4df14c5026e109858a80e704c417b813d0275009e52e8617004d015e0fa83e280370e1c03983948033006c00c801314ae02e439e402780ae1fec4d3871500ae009c0618a5d0ef219445338a5709ce0e9c4d387fb08c208b404e840b0182026c53140c380ae0f1452e8057004e01c60aa89a70ff6299c25d84e708c20e9c2a0844703ca298c0ec80708137136c26b85b0809b299c531869b04460274310804d0b221c3c06881e500f20e8a044c9cb0d2501c604e83ac80db0b541a9405780e2298c3fd80571386295c0138a670ff6296452e84bb0d361bc4111809d0d9602e42a8804d0b221c8c423811110ae06e45338665097617cc1c583f902d21c3c1ee806d03ca10f40db4071804e299c52e8a5914c6295c03884bb0ff602242f9860304d215aa044c02714ce297452c8a6314ae0dc4038c38b02be12ec3788223013a05a4108859080af10d427e891b0ce501062208355025100f66d086c906c100b6028803d065213b404d4029805a0be2013c02707762972013c7fb004e24641ff402780521a940138a5d09860104009801905e5010652e87fb0c9e015c52c802914ae023c0138a630696130c020816d02d601c44e9842907b20b9409a8035042e098c2f9407194b21fec52b8029011e297402b804102d605b40138a630696130c0aa8071074e15041f684f5042d01c63fd84fc80af130c0aa81a9095e274c1d383a08083030c2af4029804e29742618155044600a430a804101820222020c3c90ff60be44d384e708c20e9c1f6402994ba009c2618a5714c60d2c34d80b90de203c401483a709f900a606181ad041d009e01386a5004e295c5318a5d09861bc43fd89a70346139a013cc7503020c040f083490902295c530814f14c629645008a5d0986088c04e80b91c32335c29f850d0b1632fc6648cdf04b2012c3878309061e00a475b84e9011e015c1d38041082e0d6c0388a59010a009c117866d0062063a038c0f30d0a19ac6c686eb1346121432887751a02295c05c8ddb14c237c4079866b06221fec32783a10a0a0f9c16e405794b2055417080b9021e089c0f9821100ae050c21f835101e2103c2278071078d0b86085804700ae04d413981ad0af1096652e8a61029e298c52b8a590d4e096417043e7938e0dca12cc223013a162c0af82590422013408542e194c219bc12989250b29096604e84c30402098c2f942118986055416384af044e1cc422e820e829f298c70c8c7503020c04600809f0692120452e809d04460a6452c81c11bb629842618da11d1a295c5f686e30ade02e428383790132012c0698eb7197e06cc0f7863519ae340412c840708d2010c3648d9705c20afc1b083f309c2396a04cc0b9044608e404e859114b2130c0aa86a7013212bc1638273029e1aac22e843f02d2084435a435f87160d7a16ec2991cb6368474680430d920d8415f8520813302e43178a010aa61a9c04c82dd008e0f9a279cd971b52168a1f3c1ad041e04d20d4c25d07ee0f9a0d1c461074e083a061c5cf135218ec230820e815733b40558cea814b02940538606813302e450086a70aa60b7404c866d09e608e40d481a30a81026605c809901861aac0d4820e8af3173c10789d304d908a653082290a5d0ef61de8389098a017a1b0c3750d79075e50687790c7e0d841ac81d68ae31c1c0f04549857e045c24f856d0b8102f62a78a570aa21a6c52e408d811a13a204dc0bd013513e62838cde83af13e40eb4431846210c2297c58110ce1002104c2090e1114a6358836c88d711ac6f2450b8e5a0072155cc8f0555)))) (q (q (q (ReplayFast.packedGroup 6 0x3c65338a150891039e05c85b281b309ec23340d58afe171205dc051039102966fc80a50d0d027e04f857f028102be52c82d30c72093c11940ad80ba077a04dc2990119021e72f8086813336841ba848a811b16fc26440878b7e39d2041cdff1c2501fe6fe84a280d337f4709400b80161202032ceb70999017e75b82ca80bb3adc23b405b9d72133202bceb90595014675c8476809b0e6c10340478136298a01fc13714bd00b62198a5e805714bc5304029891a299a013c43704d900861678a5c803700541764017874a00f200ac1e10499004600b8a670022006c00a85a90ff6296424780f0802b005400b8a67003624642368a6106fe009c52c87fb0e3e123c1e68020804f04dc008401b94ba02bc52e80110036005c533801510ca094c33786a70892131449280270772147c25f82fb002a288450a88f5081a1944056877d08c609f41f84027802a0ee417d89850b7609a41fd401b8022005c533801b0a3e0dc200dc01b004e00d43fd8011037a13f40b7843702321942013c011002e299c013851f06e1009e00886a5003629843fd8a63069600541bf84fd02de0f34280402194c629841a585008037004409b8a588023005c00a8a670022298c2368a6106961fec0f8871e802329741118a630172055401080110b66069438d845f00ca014417c838d07da02dc0f686e8802300440878a630172297402382c4802329740aa822314c602e400b8a67002a00441c48453004e004400d402794c211244328a01098a0ef42ef814a8037298c1a581868023004400b8a67002a2194353825308922974531804d013100460108a5d00be005c75b80151bba29847468da10382055414c8e6b1802051c1808e1914c6396c5f680690ae20d241ed8481002236341ba801b090a122c0d982bf027a1cac6f2803f1b2a3404203401b8c520af463a401194c2091c015801b0056298400c82f90882091c1c7834b01720104172849b0932020c043807f0022016c0888113079d008652e815514c602e452c8779004207141c48453004e16cc38d805d051200b409a86ad058612b426c842b0a62070c32b40278042297400b8a630052298c52e80b90982377463986e30ade300404f8bed089a051c1ed8301069212040f78a5d19ae34040138043057e00f400b8a6100be0a647358eb71c32396c00a808d1b1a365401f8de51bfe1c9c25385db03ce179c15b852d06a6015c3fd851880af08542348cbf00ad00a61c480b9002a112426280290b7102365318a61004202e41418630810f0a0412b404d940205541118a6301721a6c11c84af117e22ec026855104e605c44e985810671009e6008c73013e29645f686e301e9008615e8a5880370e9c1c6837f05d5005e5318021002e006c04384df004e00541dc812114b201443fd88f513861f8427785cd0a960e1442640878036008400a846d14ba12ec18981db03b2174452e801b002a008400b846d00b2009e00a83b9010e270c350401b94ba02bc531808d002e006c3fd84db002a06841348a6314b2057c1c584b704aa0b5c09181b50215006e02f8a5d011a03546c68c7503020c045318cbf017612041c580271d1a34040578da1096e005400b87fb06ea05b434b81ef0916063c70c83130006006a06ac1e314c5023600b83c480e31df44d185d280a723cc3d08126802f297417f807114ba298c26f80530ff6005401087e11386088c05c80d501b20e2c531808d0696014c03884df01aa26a44e180b9002d036604e81010d6622c444f881710260b34204401780be12543fd8015002e0b7c0e38227075e16941e588570da614ea06ac7fb0e2901c652e805314c6008400a846d017201c452e80e714c602e4310869b0762036406a81af033e140a073c0530ff60532046ca59134e298c02987fb08b20054010846d14ba02e4038805314b21fec0a6407194c604ec158405394ba088c53180b9071612dc02985b30bf200b2029ca6314ba0e2c25b8155058e014c0af807109b605a2038ca5d14c60054038802102b2219404c407194ba014c02f80e71b1a298c68083751b420e2c60081470602005470c814f197e3a3405d84810526122c046838b14ba298c029814f00e1023663a808d013e096a0b4c0b9013a12bc1d886ab0e6205a20acc7fb071602e44d38461005208b20a7c739085e0a3410f40e783c6298a029ca5d071629644d387fb08c208b453180b9005100b622f843a8043298c0108a6100a6039c52c802d14b9039e3bc865080a700845318a6101721fec02986bb0c32039c0b984db14ba081428582c514b20e640a681830b790086531815909be298402f814f14ba008400a88f500be0e2c3fd8495069602e44e585c904da215c1d781c680430e2c24a834b0172272c13681c7075e00820c7c3710a3e13f20acca6314c20d2c310414f94c629640a784df04e1053e5308a63069618820a0c1cf0d2904de3bc865082431de432840fd857e127a02fc05f0ff6022202fca6300be005426f859681ef14e429340d18a12139205ec8f504ed017e00a859707360cfc07e8a5d14c6088c05c80150512017c05e87e101ee138c04b807901a2270c13b40d191ea061c039c0d10209017e53180fd051a1ce42298a5d02aa12dc02f807281fb03f42cb801481fb0e4409081370242297407e413794b218fc3bc83d3135e063a07eca59135e) (ReplayFast.packedGroup 6 0x9bc1d389e9005e1a142208821104a02140fa821b006d013653180b914ad008610e8a6314ae0d34010800104e1008652c808f004211d430e40218002295c31e826f103a272c2208189074e13843fd83cb14ba12dc06384b905be082c010853b0aa2040a025c9d307410086086810f0485000652e8a630002295c3908289067d0006531800114b61c8452b802109a62962000c67714c607fc52b8a5f00e6030423d804d0e4218841a8809d038a1a3c0358021096e0e6c000860300fa08e44e5862307ea07ac139825d02ae089c32c86d88003298c0ff8a5714b601cc060847b0a120a3c390816901a2298405a80330c42280402580211396106c21680cb09a60f2c367821d00021a34098808501be04fc0c6818f028a035c19942118a9e272c0f2823104b5034652b8073018212dc06840738e42295c53181dd0043297c063879f0172188404e807300421742105c09d01a507fe0088a5a810311cc0ff407d810201f418341b98cb60be200fc0c70f3e007a092c0190351019e53085b700ce049206cc0d914cd027e600856f013d049e1ba8da11b1a37c430f81b900fe0b2409341f384c607cc46a865283e7098c0f941bf88be02da0dec511037d00460088a5680cb084410581f70996019411e81c8823b396c30f8df10ac213540de856d023a08b2131c8cf11a213aa12dc6d902ae15d412d401b98ea006a12fc0f31bb6298c05c803d022e0cdc6c6425b908e0f9436c40118022297a12cca5918e6060413083ab190e3404203806281a30e4453184df01a20a7a12bca59006a075428141e981721844088c2e5092a0952030c44b0572156c16281e908b6044c088864d0a62188c030425580321bca016c197005a3002102c205026d057650c815c802f005c23c86bc823b176c012c0250239074627e89250b2903f652f879f03ba19cc2e581d080b703f435c856d0bb612f4150805b03ae01440e4424f8d8204642b0820e849b297c0088c870dae15bc6008d01197e046208ec561023908261cf820884931a24123c1fb05821a1a076c0eb01da0ba4173812305e903a638586bd01d1070606d85e10c9101e653083d701b637c408e81c080e701e404b8072831f272c0c780e4815b1c2c0564217821a085a07bc67101ed08f602e81d7053108e61fc8456846b29842c488c7065908ce2a8854f0a8501b6036860f0b3501b62cd871d1c0a381c190846f11ae01b20c1c38b06be0c1417c8157029d03a62b680cf03050106074861105d20102117c56d0307176c11640699be2033c0348327064237e40e68182845b39ac14c808c82431af40904223914e37c200dc01b062107d61c582df05c6092410d40839bf2396c0dd80830ada07d200dc56f003504766f88ddb023a01a210fcc010ade0d9a10bc2f9071215a41f582d8814b376c08b85611bb629840678069014a036a090c1e30d0e048210ac12b0e0904860b681208253043c0868128830f05046438363030d084e64381ab02e5072e6008197190e1b5c0c3c1870aee10520d5c56f035506460e58190829f1b440a785a0842337c41648682841f0dd434341378d720f7c0414037806e090a043c087026d083665f8cd70a36368452d83c30ac20dd4343420988d207ea07ac44301e9002e1b2800a840f03541b241d983b20d92102c59d02990806254836c82cf176c0b341018ab2176c0fb856d0201074648d816082cf082c0b340ad8ada02b20e0cdf90bb6166c0e041218ada176c046409b810e026c14c8120826f074414c813683f70dac235418383061a1a0fac5db03d906d60da860f03790236150808d024107b6043809b00b607b40e441f38ca62364275414d9b4205320efce5b03bd048603281d7024102b606784bd0bb6019415081d70159077e043809b00b6077c0f6c0510532075a0f2c9cb0c11076e2ed816f03830a842ac81019d02132c08081c08177135434381db02da02ea0f1c2c90369070e04f84f88383070c0e081c883c307040e181de83b70b2407e40bb8ada176c05d416783ee132c02d81c900a2075c14c40bb8542023402b81d7017503560b380d5028107660cb814705550406743810080bf3a1402f40579d0a015a0ebce850201074672f84ce839f365c1be41c39d1a083202dce8d00b50196746806483833a3414b407f8bf601fa0dec39300fd06ee15f807e837317ec24b41b78bf6127a0dac393093d005600a837883671a2c1bc41ad8d22379a0c9c8b5032504660d68118835f0f8c0d541ad813e0ed204cc1ef013106a6249823c80c3018413541a59932326c0e8832a8347101453341a19b4207f4210419f89860aea0b8c41d06c605c20cac1450781027e04f81408327155c4588718831f15341a040259be20b240674005800a1554012411f980217d408f4187802a337a0c1c4070ac105ce234834303f9046629483ab068631d408c417199be0f0a0b7c4730df505b616486b882d31ffc148411d9bf20dd4343411b9cf639f41a784130822046c08e415b85a20ea20acc8650c2d05563d0879306e5047608e8a70829f031c17740898ff602220a6c4f31bc9047e08f859c826f3a1409b414b980216720a0c16707a904ee1b2853e826f023416d41279bb604f207bc8f501ed048602e81c88233006c188410b863a056c1b940d581aa0782080ce8d08e103d67428334815f296405789ab01f5)) (q (ReplayFast.packedGroup 6 0x1964072406594ae000453080411be200e47358d8d1c3215bc03280db006101ce0088c8714ae1b5c3394031800229846ed8d0106ea00446438a571b4203bc016866f04a6021472d859517da0a6436b805719ae04ec24581cb0d2e1c2c1e1856d0ac202940184065800201045308065002202a42a38855139619bc12980851302145c0bb8515019a1b7a032ca610d3a04b2020c041008f0004530869d0ce208c44e587fb0a32189c11486a880830004530869d14be1124078807313961fec038819508ca09f431380d70056226c450884a807300042ee8a608033004464380d4801b00444e787e1048200045308a5f005608a444f88c1118a18341104001800203cc52b400193961fec0338011001a297c07780391396009c643802d06ca34041ba8a571b420b9402381dd09a60f2c1928bed18ea08740318a630696386403285d501be300402b856f0c2200640e3801509160be424e869704f232fc0008047064a0cf452b4001800201041748d8d030a3264100811d0bae2974263809d0249019e21286e680cb011c1928189067a295a023ca57008e02e45314047801a297c3cf8a5d0f42031c01c89cb01de009c17284650ff6011c19e8a56808f00044c880711336184c2eb80f10892036413e88ef117e0a52018c6870bb61a0c011400d8072295c53180470716022413789a9092a0b7c52e8067008e297c1c580650112298c52e87fb09fa136c26b80390002295c1a5879f04a2023c192800d006202ea033c0b90252019c063809101720f22048c6f301220412033c4950252298c52b80b90696297c1e585a5022101965318a5706961882028cd01197e01f2023ca6309be03cc52b40398072295c53180b9067900e615e8a58805f298c26f8270804712f40fb80ef00a2396c07a401798e6018a007c00104e22962000ca630112000452e400d80221e7c1b885cb0bb20374099866102010006006800114c20e2c4e5802703a100360008a61071604040008a6114be087452b800d071612541a584ed09721abc1e5823f018e0bd43fd829b09fa0f041e48038801b29740008a61071604040008a6114b609c40018c750022017465f8a57017e003c0068e19190e396c680834b1bba2fb40a0817f0a7e1a5c66b8043002e023c600856f040606ac0b98da1007a05340e7868902da078c2ed81e703b605bc1a982850845005e0008a6104e2295c05f8031071612541a580eb005e134400b89a904dd005e03380170286089a00bc3c70316019c011400194b600b466b8a6306ea296c0ef8011038a39ac6808c8700ba32fc52b8ddd14c214fc0bf851b0d2e1fec0dc8189057a396c01d8bed18ea0a640e18e190dae30041e1856f00fa010c0e78017000201941b58da1008e3632032ce6b1bba29840ce868902da078c07685db0b2e0192076ce5b1bba29840e480ec83bf02e452b4121813a0c3a076c1e302da08ba03ec0110426295a03dc23314ad01de087821680eb01dc03a807c80e3238c038405f80220962016c0110059015e03d8a5680a3014402b805e817703b452b40018242000405d41d183d2295a08cc11914b5012e228804a83870744533418f8022063c53341298252295a04dc1db0135061e0e181868393091c0a6419d849205320afc15f14ad02c652b80b080a301440e4405d997e296c0088c870339014602e800100a1016e000805a8107000404141678002059a02bc00100ad076e00081ec83af00040ef41c5894a299a0acc15914cd03e600080f8837313845334029800200a2059c0b314cd06b61228a66834f069c53341958962299a0c6c40314cd05d60008598828b000418940598002016208fc5a914cd040e000832e820300040ba40ef8566299a06fc51f14cd035e1a08a6681a3000422a40cb80021112042c92514cd01e64358a6680e72884533406b943e299a026c86914cd00ee4938a66806f299c43583b2804312d40b2857a80030004039890f074e00ec6d0802106ea36345318d0114ae296c65f8011190e0af44e5803714b231d40138c0117da1b8c2b781190ac201e416f804d049e06b46ed8353023e0952026c07900420dd46c6803b1b42298c6808cbf14b60044643819d000201cc15e802d0a7e1a5c30f803718ea1b8c52c8c0114ae15bc5f681190ac213540bf848b121e272c013804d0ff60a6c03582991cb6277c1d38e6b1c320214000807314b6004415e8a591a0232fc01b8c751802295c2b78bed0426335a042c35301960d2c0f4816d03c604a410e856d01de076c0428ddd077e0b9c0ca40cb94c2376c0da81370bda040203cc02106ea363401d8da11a0232fc52d8011190e06740008073057a00b429f86970c3e00dc63a86e314b2300452b856f17da04642b084d502fe122c035890f0532396c4f289e91cd6386423a84f714c2376c0da824f0ada04dc25e85db0542075c0f08e810ab217b41a9859d0aaa14dc05a807880e700040c4406b8002129201dc06b123200ea035c06b14ba00043fd8a6314be295c25b80730256062415e89cb053627a44ef803714b2009c4cd89a3009a039c0af8617048a296c232811114c203ec200808500c2089c09a82c501de17e415c82b5068a08940dc83ee80c312dc05b83f700c101ce000808880d70e9c01dc001031100de52f851f06e100860008a5714c609c452c803b009a00841a681890566) (ReplayFast.packedGroup 6 0x4cc08486030ad500360088c8704e231d45f6806314b2340452b8c010ade003465f8118801b0044044800d038a0a643fd89cb1322266c00c8df11c3239ac680827118ea295c2b78bed190e0004530800b06ca300400a869706ea368402b848b1cb6376c364803d01d201fc19383210ada07340468cbf040a176a006ccbf00221fec0068519000229841c08e191a0209c463a8a570ade2fb4643800b06ca300400a869706ea368402b848b00c6272c4c8808914b2376c08c803d002e00440448e5b1c320dd40008a61001a0e046ed8d0104e231d452b856f17da321c00583651802005434b806314b2046401e8da100ae122c36481b70ada1fec4e5899100aa10d400d8a570ade30045f6827118ea2964680807d19ad006e0a681370bb6076c2f68353103a20844128627014a148c099889f0b02102200bce6b005a0534127859d1b1a17ac29b8821104a0294302400d94ba12d45318df10006136c26b8a5701723864680801104e231d42b78bed190e0004530800b06ca300400a869706ea368402b848b0ff6297c4e589911336022452c80711bb6199409085f3197e0bf412682690b3a00f4120814d1bf2020c2cd80db055a055408780908017004464380d48007006c25a801b0006127401440038022297c001800b00a61f844e5800114c201c43fd800d004a120c30680a707c20862005c01b0022002c53180011bb6340400b8c0100da1a5c52b8621069a04f46c6805f0132065c53080b500060e0470c8375190e3684735838b019632fc24e8a5d004a14dc5f686d7040215843438033002e295c00d8a63013a01d40008ddb1a02002c600806d0d2e18841a6813d00be02641a880b90daa298400183811c321fec4e588b51162064c4338733044a0c0c1988e5b00b500ce016850f0706160444f88a30002376c680800b0036005c600806d0d2e298c52b8621069a04f402f809906a202e45308003070238644e582770e66154418186d10cf60b1472d82250236016a016ce5b0532016a012ca6314ae18841a6800114c202d400587fb000614644e5807b04560294409829a802f006c0018a5f00221fec4e580010a9e079405e88b5096a0e2c07b849d0195000e0088d01190e000c34b82070022050429f40039be2017c0008ddb1a020dd46d0802d000605e424581ba8007006c5318047074e00cc65f81751cd6295c310834d1b1a00042b7802d1be2376c1ba8da10006002c138400398ea000c01285610d0e37e400d8e1914be0004530800b00e200443fd89cb1bb634046438bed02ce166c2f683270642005c1a981cd029501b60088c87032e076429f405f8022321c0bd4033806631d400d8e19001611f472d856d008e0e9c5318103123a295c310834d1b1a15bc0168df1002200046ed8a611a020dd46438da101fa2fb4600805f18ea296452b8a630c420d4405c86d50ade00446808c8700061b140a284b30349017e01285610bb61a1c0eb8df90b3601b41938321039a32fc1b4404780161fec27e4033801609c2016ca630002376c52b813d069a188200dc01100161fec4e580011a020dd46438a571b420af427e80ef005a264452c8c7500762fb41b2899b0386300402b856f0916005434b80190066097c3628cbf003500ce6808011190e00b41b28a570ade005434b8a6303be071470c8ddb0066058c6c640338532396c7358df1023a02b436283270642073200dc3430035006652f84650002298434e80711396175c0d681a304fa189c07d802b0d51005e52f80110c121e7c0008a6101b6070447d8538801700045308d0114be00446438a570ade006452c8c73075600cc00b85d7009a01e405981f114c62a6c0b480470c6606f45f68c010d8a002a023ca57000229840198a6303e22a6c0b4835700322964386869d14be1de40be826506b214aa00bc01114be00640be8bed190e29646398d01075600cc52b856f002e06c427f8c010d8a011c00540178002298400b858100661aa2005c00b14c5005e0008a6100661a74200801914b202a452f81a70ef2298c07780170f26017c0578bed0015005e52f801914b21de413a400b8002376c680801100322964639818104c20eac643836514be00cc00b81b30d2e00f46d086c91c32396c52b80b90152002c04c8a61034e1de42b783751be219f403f8d8d0ada00942b085db0d0e37e413a80c70f3e297466b8c01013a007c33d821f03fa04142a8806d06a60454237816b03f2021a054ca5f0f42134a019c03314b9029e4298851046e09f433a80fb02b9006600c803314b9029645a88b1052901ee000823501921b0c458822a8067298c52b80b90562142407c401994ae000453080190bae013403c870d03e2298c54d833f02d200cc52b8351153600044e580ef084e106c216804114ba130c29985b5024209a403282df0336074a032c121013a295c54d8a5f002201ec4238231029204d400f80c509a61b740708256808300444e58a5f02a22974304818f0986027406380d314ad006652b867d003100e66808011190e05c200cca630002298452f8a5701720194053815114ba006419082ad044e007c048401980820dd46d08d011b1a004464380650032002c149848b0072000409d8697024e376c09e8cd7015637c47358e19019e176c1b78cbf0a360c442b086871bf20a642cd80228123297c00889cb03ca))) (q (q (ReplayFast.packedGroup 5 0x2240a0853f00be340434b81ef0f3e057c7358e190c8a00041938a5714ba335c04a8009062a001c65f84db064a376c18d83230a3600fc0d28199062231d46c68043022e018c104802c8017297400587fb038600ec0c4400b800a130c52b8a5b00021fec13389cb0dce298c05c86d1029e0ae428e4007896a099c186400594be298c23e8e5b14ae15bc0068c87038a335c52e89c5001e02e46808e19000a1ffc25d824b013a002426d84d700ce0ffc14d84351236296c65f805d000201c4017800b0ce60dd44cd863d055e0a2c154828714b231d409d817f18020b145f68d8d0be60c3427686c100a21a5c089811900a623240688101039e0dac1bd80071bb61af410781b50bda04dc040856d03b5002602c800114b5001652b81c514b60004315834b1bb634040068c8702f618f46c6829306a20d140078071197e386405c847d1cb615bc66b8a5d138a0164125809d0752136c138800b0716247448d826f0ce6296463a813b1352266c60080e717da1a5c002807d06f60ddc08b81fb06d604dc0da85db03ce026c2f6861712b6067c2ae8053029e001c16f858f009d001e5f6800d190e071466b89c5093a124401581a502b6001c2a68ced063e08dc004400d8022296a004c7fb11de2132001c01114b50006001800d0c3629740008a610006002400c85ab14c6006c006830914ae02e434781f109ba1a7401b818d139e03bc1c484c30d9601d43fd842b0832047c0208a5900ca0b7c0a181910d4500260018019001a295c004841f14be295c3bc84d30972031c52e809d00ee0412004ca591c321c346c68a5f000229840388003001a107c00889cb1cd6002400d8df108ca295c00c856f002a000c006841f08561fec4e58389003600045308a57009a01e40f88a631536010452e84c30a6608e41348064802b298c26c84dd0172297404e807700ea0b14082810b0aa2031c07280308013003452f8a570032000c4e887a1064a0024035812f14ba027420f8077058a154425082768013340452b80190ade30040548c750022321c0008a610006002c1b28bed002a1a5c0068a591c32018c00480ef0532396c00d83751b4202c4245869d1bb6298c38684d91b1a04f4093856d14ba335c03484c30242176c2da82fd041a06842f680230c8e39aa00dc00114c21a7422488a7005622fc45d85d70e661aa200cca5f000600340008a61018600443cf84d314ae0064047808b002e0e24128869d0ff610ac20f86550bb20084108825702ae05242b4401980022984001800d14be030c128858701be0dc200bc01114be0944071847e801b004452f89cb0ff60e84006879f06e217642e585cd01ba) (ReplayFast.packedGroup 4 0x36680800f00160c840068e19001e088c0f9802103fa073a006c4010b02003409c8131047613c2008c2bd14b1002652e809d0351000e5318a5714ba3864002800701ce003c01382f91cb6007c600814717da027c1a4856f14b632fc00880b10016004c0ee801b0012000c12940098d4e00246438d0100461314325807309a61a5c2ad812b042a335c0c381af14b231d40a9813506ea274c1e1817306421a7c02181cf027e1604016801d14ad00b66ed840104460082013ca5d003e009c52d402b94ba012c05b4029814602840118160804f000c02240178006005a012c0030075008e00180848043000c074401f8006056200dc00307a1006600185dc8027000c337400d80060592005c69d0007298c0014009802214fc0a0400394ba00640058a5f000a000c4e5800902be0e2c0068a57096e099c02c84db004e004c01a80e7003e195425581d502ae0c141f482b9054e048c03740138016297c0028013001a1ca425b8003139600240af838b000e04d417c801b076e156a00dc06114ad006605c8a568013295c52c8a5d005e002200accd70071004e0058088801b000452d400b89be295c52d85650001001e003827114b1001e52d800b0026295c000800514c6001c049810d0172041c52b89cb0572060a003c00b14c600140088c87040e)) (q (ReplayFast.packedGroup 3 0xe52e8a5b0006001c5318a57000602e419e400794c2007c00c80488007298c52b8a5d01ce003c003801f0006376c0048a5d001a003c002801f0256131400d8a5a8013296c00584c70011003652e800f003e1a9c52d400394ba003c00f80030d4e296a001ca5d000a000c261812a8007298c52b8a5d000e039c007801f14b6006c262800914ae298c52e8003000a001c0738135016e296c06380b9001a025c07f400d94ae298c52e8003000a001c007802701ce04d40df87a1190e00ac1ba82f91cb6007c5f6801b00e213142ad81530a7a004452b809f1802051c1ed8d010d2e02c466b856f002a010c00682bd18e9) (ReplayFast.packedGroup 1 0x14b6000452f8a5d000a0124001818900520094339400594be296c52b8005000e2984001879f067a03040ee4007802e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000400a0000044840010000000000000a0408400000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000400a0000044840010000000000000a0408400000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000400a0000044840010000000000000a0408400000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 82, 87, 94, 101, 103, 156, 170, 175, 178, 182, 205, 207, 218, 235, 250] 0x40008000400a0000044840010000000000000a0408400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 47 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 46) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j10.mp hpred)
