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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c3a1e5c3cb1a7112ce1e58d3689630f2c69a44af879634ca256c3cb1a610d6e1ad8c5489570d6c62944a986b63142252c35b189d126e1ad8c4c86c70d8c623449986c63112246c363188512161b18c4089070d8c61f436d86da30aa240c36d185111fe1b68c2688f70db4612447986da308a23bc00b183511d61c58bc488e70e2c5e1446587162f0222ac38b177d112e0de8ba286eb0dd45c9443d86ea2e421c3c38717090e461c38b8286c32dd41c8836116cd10be1c88b62885b290c3f74429948619ea213ca470ad105265228148811b2914046407f948201fa01bca41006d106658388c2882b283c209c7ff12951016343870887f31c3c33986da87c30cdc2cc884d0b190f5e6a68d4f079b200452843cb9a5a000469743a580860c1c02a80f6874701c403543a19242248c18b439f8aaa1b72028c2e300a20baa1c4ca4b0db62b2436c437197362e742d1436d983e0ce4610436398761a4c61e435f98ae31641aec6b114950d6e624833f189506fe6058c09151e2f7a06bc0d717e9002e0058c0517ea0d640058365071630140df8bb5178a2f5c005838b037a30140df8c0717d62fb45ef8bd317860e7c5d9435997922a345e541bf97ea2eac5418bac80170e840df838b178e0d945dc838917520dd45cc835d06b60d7c1b1836d06b2002c7868f0b1651002e0058b3686b30d645a2436d86da2d3a1b1c36316b90d7e1af8b6c86b70d6c5be435d86e22e2a0dfc38b06ca06f41ba838717b62f745e48bcb178a2ed45db8bab174a2e4c5c283a306c20d745b28b6716c22d540df8b5287472dd45b780dc87430e2c1b281bd17de2fc45ef839d17ae2f145db839f97462e6c53e8b9c873b2f7c5e48a8917950e461c88b51065a2d4a1c8c35d16a90e2e5dd833d17790d960de8389174d06f61c5839106ca0d841ae8b7716f22dc45b28b6716c22d540de8b5287230e1c5c3438b86ea2e521c4c389070e0dc45c4438986ea2e5a1c3cb7f00062e021bacb8d066e2e3a1b8c35b06ca2dea1adc35f06b62daa1afc36306be2d6a1b1c36d06c62d321b6c36d06e23c2c7848b2686e3002c59a436d86b22d0a1b2c35b06c22da21adc35f06b62d621afc36306be2d2a1b1c36306ca3c247838b2486cb002c599436386b22d021b0c35b06ba2d5a1adc35f06b62d221afc35f06c23c1c7828b2286c3002c598435f86b22cfa1aec35b168e0d741af8f031e022c7a1afc00b16590d761ac8b3a86b70d6c1ae8f051e062c821aec00b165d0d6e59e8359948a2ce2005ca41165500260048ac700150d560048ac500150d4e0048ac300150d360048ac100150d1e0048ab50015001e0048aa3001500160028a6f000d0cfe0028a6d000d0cf60028a6b000d000e0028a69000d00060008a6700050ce60008a6500050cde0008a6300050cb60008a6100050ca65238a4314b50c7e5228a4114b10c5e5218a4714ad0c565208a4514a90bee0058a3f00110bde51c800a85e728dc00542f1944e002a177ca2300150b864e0800a85bf23f400542dd9026001a16dc811000d0b66407800685ab203400342d39016001a164c809000d0b1e4038006856b201400342b39006001a158c7db00050abe3ec8002855b1f5c00142ab8faa002a154c7d300150a9e3528006854b1a8c00342a38d42001a150c69f000d0a7e34c8006853b1a54003427b8cc6000a13cc661000509de2e7800684eb171c00342738b8a001a137c5c3000d09b62e0800684d716fc00342678b16000a132c5870005098e2c2800284ab160c001424b8afe001a121c57d000d08e62bd8006845b15e400342198aee001a105c575000d081e2b98006840b15c400341f38ade001a0f6c56d000d07a62a18002838f150400141c38a7a000a0dfc539000506f629b80028377001c29a80048373001c2998004836b001c29880048357001c2978004833f001c2958004833b000c29480008337000c29380008327000c29280008323000c291800082e3000c290800082d3000c28f800082c7002428e800a82c3002428c800a82bf002428b800a82bb002428a800a82b70024289800a82b3143400441578a1600220aac5090011054e2828008829b140c004414789fe0022096c4fd001104a62738008824f1394004412589be0022091c47b0011048623c8008823f11dc004411d88ea002208dc473001104661d28008820f0e8400440f1873e0022077c2b5000903b6159800481d70aa400240e9854e0012072c2a50009038e151800481c309ec00040df84ee000206dc2750001032e1398000818b09bc00440bf84da002205ec26b001102d60b18004814b058400240a382be0012050c15d0009027e0ad8004813b055c002409b82aa001204cc1530009025e0948000812b049c000409382460002047c0a50009022e051800480fb02840024069813e0012033c09d0009019604d800480c702640024061812e001202ec0950009016e049800480b3019c000405780c2000202ac05d0009014e02d800480a30164002404f80ae0012020c055000900ae0298004805301440024027809e0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x7560ea8a4c8db31b6452546db8db6292a36ac6d514951d2e1aa8a348e932244528472591162942004c00914751bbe4e78a528a23275c529450793a6294a24ec9d114a511fe24e8a5288cb141c5284387866e16321acc0090a2102be23f80af182606fc6048c0b182a19345fa8bf917c60e1c5e480bb179502be377846517ea0d6437780af070e2f945e684550d360dc421e83910da610bc5af8a7316c10d665ef8be306b20e1a057cbc9015e2f2a390c2510469171e6f985c71be91c3646985e708311c1616182c506291c0e3cb85a10c491bfe58188c280ff168c03f46fd990e1c5c64446fb888e114c4da8566876b0ed418a46f9801213d428844058e1e101237bc055063d1bd64da898b16091b4e3698b7288cb11945fe46f39d9a3b4a378cecd1da11bbe2328bfe86e30dc45cf469b8d362eba376c9ab13151166233845914b91ba675689b71d5d0b4609986e885970b4425b82cb02660f6c374c0b503651b9e6cf83131b411b96669877319a91b8e6f988a11be91b8640d8821062d1b7e002831e8daf344c12d8d108d9733846718cd319aa331c54f8cbe8d8b1d7452646b585d629c417344fd82861ee4526447789fa230a239c28f07b9112e44e889914bd0e7614783dc871729340ed81d486db1ad435d831686cb1a443804363826a175a1adc6c90d960c5a0dec3b1088e0f7206bc6c50d7e0c5a06ac84d10920c5a005c6d70dbe0d6c1b1837518720db4239844b001606f41b2838b1836302460e8bc9073a03545e58c0b0bfa2e7206acba3176e035c5e48c091756035206bcbc517662f0c5ec8beb01ae3002225c44b17a611dc0df8be688e711dc0df847317d6300c0058c1c8dbf0d7c63146d798ca31d2240c35f18c10dd624086d708ca300c1ba847317d91b5e60c846517fa2fd460b8c0b15223022232c37517d22f9c1ce838786c22f3a1bac36108962f521b0c4650dae1b7c1ba83870da60d8236fc37117411b5e34d8bb08da72dbc0268b708d9f347c0038d208d63356c0028d5c8d4b35a441845c99c5e172471646a39d46114c75246a19dde0d5477844759dee002477c447388962f6423a869b06ca2ed2225c4730d420dc422546a18d362eca34fc1cf14991a7618b88228407334c1018cd48d372eac0448bac8d33302460586590ca60ca234bccfd047e33fa34ac33d063d1a262a786dc8cf71a1c38346799d02105c741466590a6165c2c6432f8d2602243ad81ce864b0cbc192831e8cc7294c4e78b0f13a9075e0eb8a4c8cc3016c03081ae89431284529465f896e0c7c325c0430a4d19265298a0f122a273a323c6d71495190e32383288c7f0bac02883e507ba03b431f464193ce24144eb463f81420c7a31ec4430892297231dc4df063e00cc0694639881a103c18f4633816202cc18a4631878a0f0c18a462f860a0c2453a4129800a04a409382b68c5b21f457e887e8c5712dc172461d845608d4550878c8a5b294444a852d1115186e0ee81d48c2f073c0e9809b0c2b077c18f4611933a267c14782e28c1f195432b8a5e8c17257c4ad895912ba0ca432785f78ca2297a2face8112c23a0a2eec4b7060d175e0d78a79036510b625f8879052210b22eaca4d0922073a2e8cdc710d9173e32d865d14bd17362cb86208b97206c18b45c991e229422e3c8af11520ca22e2c96312ce297a2e1c88f14a1170648c8917062d16fe6468c9e8b7b334c0f18cd484f3225456c888e84c7098c13c83168b770ec429745b98b1e14a22dbc41d14b916be12b80fc8b531acc2cfc66d0ccd162e346894a8b133adc1a68eb88b0f094407e452d84e614b22c2c24f0451160e7408e8312d625b4194458184ba03f229bc7990a6d15fe52888ef0a0d15f654080f68af7370c6ec45799c760d1c71e45719db215c22bbc25701ed15d61d8849c8ae7118c18145498a923b8a2b8c5491dc115be4ad895914bd1456354868d0a2915b61d5855c8ad3253458e89508acf1ae44c545418a8229322b2c4630609158e2c783168ac31cc4333455d94a6133c297453f943614fa0a7c471029d15662f388c28aaf292c38786690db9154638887088a9b1c4438a8a5e88233a042088e828a933b741a98ede8a8f1a444a545458e8e1d1418b45438a06273a2a0ca110a7f1a443ae453d8e861d0418b453b922a252c5078a508a73178431045378f5608aa29ac7ab046514ce52586d515d61b4a298ca01141a297a297c4a314a514b616e83288a431e64290452b8a061052294c8650e8617842c64527860e2aac18144e986a613a2044c089149a16e4528452584ae08ca291c49f14a5148646b85e70c4102365268a510b72023228fca4b0aa6267436a451d857a0ae418a451b87ba0f94050840d063d146644582c71121145e5268a130eb9145619c87370cd6199a289ca4d0276075a287c7210e4a139a286c23b045d142e19c866b0d6a199a284ca510ffa222a283c89316022242282ca51141e210c4454503923a247c18b44ff91ca23b452f44d189a2288452644e79136139a27ec8d11196297a27cc4bf10fa139e44f832889cb293426784e3810e073a270c70b15ce1c1226fc0ff02020c7a26ec9eb094513665078a5089ab21044228316898729340eb8a9703a513060438a4d1426294225fc87905aa21f225ec33306620c5225dc399097320fc46144b786160c4418f44b59dfe) (ReplayFast.packedGroup 6 0x297a43bc9b506c921ce73c8e8c90db20e43f485490fde10bc2b8849890d726e4004486988122972356c6a90d5a0c5a433ccb1198d218e2ca83868edb2934342876d0ec90a9e153829f0ec9218622b843e90bf23742a9885d8b421e8431048538f32210235bc7950d6e1e32428c8cd11b215ba426c1d1152a074a424c79510831aac3c646c18d821af418b46b78d6e1acc18b483d85ca2a9c174483b8d66167a3f2c7950d721e321dac95d12be0ca21d9c3b307691f8e141827c827f04fc3b343c187820efc18a47e18bd60e1a158c91112260c5a157c2af0562252a3efce850d351f7672e8e768fb7397473844af9c9e388c25747d99bf238323ebc5b91bd11f566e68de88fa737346f147cf9b4a36ea1ebc3d71b1d1f366bd8d8e8d4b35ec6ca443d887a1a92367c6cf0d491f2e66c8cec8f933364679449b8936330a3e1ccad19851ef66568cc88f6f31ac640435f86be31ea379cc6b18f51a8e3508e870fca39ba350c5c90fca39ca2e4c5c90d421f8c72845c98b92397a350c67d095e1f84712467d8cfa1f7c707467d8ce21f746fd46718b721f6c6f245b98b721f646e745b9895a1f5c6de44ad890a1f546d3448587ae1f4c6c843d787ae10f424284ad1a850f5e1eb8d7c887b16a421e87cd1a0916a62b587cb19dd15ae2b087c919b5158624d87c31989126e24d87bd195d126e24d87b71941126e241849b191d120e1af848318f90e8e19b8013097a0e8a1afc47906be31b2016c00f001a0cb4023851d005913ee35e890906721a34338856089570cdc2d285b888e30ce448987450b510e6e3e7867c84d328bc2b5409184d202421c9c39b072500e61cd803888df11c4237417b88e205ea0a5c4fb02950d861b084aa87230d845fc83910d46304223cc36108f21a845fd45898b121bca3f5c7eb0de51fce2c487f290731fac3f948359cfe3a4a419ce7d1d2520ae73f8e90904b39f474848239cae39aa40ece571cd1206e70c84b2903337c470348179bde381a40acdf11c09204e6f78e049023370c6ed480f9b8a376a406cd9b1b61202e6ce8db0901336746d948078952361a358c6b11b0d0f2e67c83ca900b33ec1e547d199f61f42401ccd119c920066678ce48ff7334467347f7994e32e2005c00b193112ae5fc847886c312ac1b08bd089572f345f244759dce11d224ccee508e912067738eea885f3b9477540af815e320a005c0af001632121bac42f18dd02be3fb8481095612640578375186d1fde2178c728feb10bc63844759dd211d22a4cedb0a911bce76586f28fe73b2437946f19d8e1bc23f7cec50de1162675085888fd73a7c2c446d39d3a1b4a3f4ce9b0da51a6e74c869a8fcf3a5c34d47e59cb617263f18e4c896738ac25944b19c5212c22bcce270af2172471a45798af2390a3f1c7e10fc638842e48e308fc715e471f47e19c161f7e6fb87dd9bc21f6e6e587d99b721f5e6d187d59b1a1f4e1eb8d788953352425446b19a9612a2252cd47094912366a2848c8d4b350424243d7895a1a943588d3f07ae3542358c6b11abd1a963528d6c879734341e547d19a1e0f2a23dcd0b08f51b5e684847a88ab341c22a46cf9a0610f2256c7cd095a1b3c68086d71a291b3e3678d228f9b33ac3e5ccd70f9333043e1ccab0f7b32743dbcc8b093731e4241c35f18d111e6607839086bf1a8c1af849b090630c4606847886bf0d7c62d46a397ee1a865e68be086e32d841b844b596be0dc223ac4b508ea1a8477a447588ea3bf225ac4b50d461a8477946a388ea3bea2c4c5891d6a1a8c75545898b123afa369c6d31d661a8c75446d38b123af234dc69b1d621a8c753469b8b123aea259c4b30b9238e2259c5791c8d12c625885c91c6d12c62bc8e44895f12bc2e48e32895f15e472044a9895212bc1eb8d58895f1ac46b344a98d4a35d2252c4a509520f5c6ab44a98d623592252c6a51ae5123624684a507ae3552252c6b11ac512363528d70890b121424683d71aa512363588d60890b1a946b743cb8796121436b8d1c890b1b3c695447b896611ec36b8d1a88f71b3c69444558962115436b8d1888ab1b3c693443d895e10f436b8d16887b1b3c692442f885e12a40578c35091910be1af8c5e87230e44252848508f630ca1c8c35f18b90dc622a869b06e210f41c8842f0da51a2670f8e1d11a9185e020810100aa044c17288d50c49164e30b8a4c80d70cdc043806a8b1b0cdc2c9858c8cf71c3c33d4665866e01bc035464194961c4c344461b866e02a4043806a8c1f0cdc332459f8672167a305c64114a51736526813b0c3505064ac895b0c1e182a095c33902ce050409545358bbe1732294c7990a69100619b852887f30fe452541cf949a0ffc20081ce8f6b08ec11943e18bf21ccc1f047b180a600a407e47ad8c462b54314478f84562a641174789893e294a2bec57d01f5146628c8a508a2b247c28a40a7867a029a3c2c4a314a51d963b28a4c8ec31d8452647638ec629323afc75f14991e0e36e8a4a8f030d344e2477786a628b2280c00510290d561aa85008ba70cf42e94775911a29423b7c89514a10526349814884fb000413e4769868e24023b3c33902550e9e1a383a68d4f0cfc353475d866e01aa3adc32d00590ade00282b682cb0cfc0b2447d869a11f202fc00300bd199e19c866683a3074452641d383a62932138c00704e1))) (q (ReplayFast.packedGroup 6 0x2086416835a8b9720842e54a598bea39d452bce591cc1295602580f48ef701f40d745fb8bf617e42e04763949a16b43bd87618ec62b943b046bf8d7e26d448c898a949f0c5c41649b384a203e2209c9b3082529264168317148f17842ca872d147129160d680670365290e5268cbd0dca29066638cdc836f01ec0db48a389be228a30ac1dd0c29110e48f8442947f1c3c34287088a7f14fc5264a3d8b2e28e228bca4d0b661d0c28b4a3b90aa216418b4a3990b216cc1c34a3186620a0c15c88dc858305d400682c1006228c2467c03105c5111622288ce8d97338c3658cbd198d28de48283b512a528d6507860a946702e43ad4a31862a18cc3ad4a2f918a229419448d791ae154c3114a2d844e33a22dbce811d0619e42db46c199a61b0466a4a2b85ce2a941724a2987320c0a4edc9db09d118ae223862a944f02a4055831493a7107c18f896b13a528961c08a5c944723544614a21933e3992221c4430c7a27041c08395074d287e17582e70aaa23543104a178b3a0ca2506c5fb0bf20c5a505c0f3150a03d2503c0890e492806475872493ff284c4ec49fd809615ca48ec399123927be4aa8ae7129d27b6021857c93cb1e5c2d0862093bf1cd44f589d893b72284528462b857618aa4ebc04301f5275609881ac93a7000c194463f851e18fa34ec8290d39074652681d5150207424e8c13107b926fe417882d0a8910564df8414939f0c0c02149cb91de2942290c5530a4123ce4828a0f13b1218607b805d01e5110622088608c8b1fd40578c97192a23cc3db46438c8a190a4e2c28f088e0b8a04fc1ad013e06c24e1c28905d52706081810514b926ee077831e936f292c33b89990da915d65298574935f111c23949a585160f6a2a1ca531422150a337c66d0cde06f247dca530f0a0f1425e84a0887b0dd463f8c91194632c46638cdd19e21154246843d07ae36043e78d931b5236fc6eb8dd3102a37b440d8e01103a385441284b11072267c2a48e6511f639e42b88e8d0fd21fba440c88110f523e625a88f890db1ba443647eb8dd21faa350c68911fa0dc444684b50d41206e344881a895f23f434484ae8fbf1ba43ef47e78dd21f9a2e4c4b511fa1a241b8888d0b9239da2bcc6890af11fd625a87f48d9f2234367448d911a1232252c88d0949201e446880686eb12d41ba40af896a02ba2dcc371111a12d42dc8de2890b12d44468371090910f61b8888d096a10f21ebc371096a22341eb449b896a0dc424d4561896a0dc42b0467186e2223425a8670895b0dc425a888d095a36ea1afc371096a0d7a2d4c4b506e216a22b5c371096a15ac6764483896a0dc42414479896a0dc423c41bf896a0dc40df47f780161fda3ebc4b5111a0dc43eb48398dd220e22c4c6e90b111fce37487f28da71ba436947e98dd21fa2411c8fd1045207647e881c89631a2425844b38d12386c25949a391fa394a4cfc8fd1ca9178e2ef85e3062d265e0a187668f6b09443da49918f2e26124c7c16702d60c524c6c31f0c720a2c1ef4989828a07524b3c17302ea0c523bfc5bd19c11df652586410a9e1c4c4b346c18efe1df419442af8e761cf43dc8691055e0c5c36081c306c9261e48f83a714b926163df86c30f19260e470874a92f721ec57d887c92f3292c3c1896795c6191a4a4c03110791f46669820119a90a6e14d876e8d630c4401982e888f7223434488fd0dd2293465f85bd0f8633743e48cf708f61f4425286b11b0620346cb857b1b5a204c6e0881b1baa20746f588251c0220e470a8549096223ec72a85711cca1fbc73c8e8d0fd124fe4da898a927b294c39f8a130ddd24e62d685c28f1f08ec3c74935949a28443488764925f302c3268c089253294444f826d0e91249e12880ad045d24961b884b509061bf42df49219216144248fc30d061e297248ec1df03ba197c489c4b7052a0c22488c6e71b59243e47e86891cb2362c6c08d931b5e37046ea8deb1c0238542588e551cca241c7308e530af238446fe8de71ba236fc486c6e71b51241e3748e7b118e20d43f987e9120315243f7857111f523fe3af8af30d89002e25a8c6511f2002a47ece491236392a25acc2d026a30ba1b8ca4b06e2155425a48fb9dda11d247cc375015d23de3578a4a91eb117c21f48f38dfa319a01fc03f005e1d6a2f8ca11122a27620a8c15112a517b62f685f1062d23c618b85c10d1e142a474c90b13b10b5616a82b30edd239e14885a110f1220656a8880807b00bc01e875a91bf05b412b822891bb0a5c13e422d848608b430f41518592252a01cc03902a1236e26784a6919f110452e48cb8e1e0ca2464c31506720c5a463ce8d1d1e10447368e74918b334c3bc8cd487231bf4648436188a20d520dfc361037e0e42460cda9117f35fc6c94723990e1c8c64448bd90d20f9245dc219065122de3438953054a1c2213cc27914a122d67308e7491631dec19448af8ff20ca2102c3650d22081238fcc870e3e3222456cca919610a8e52686850eca0a8c38448a986da19a2452ccd30ef63352451c085014d21a6205886884e71dbc13987248cd319a433348958d2226d41b28205840a1c22447c76b111d224e3338316832f065c23e489184ae03ca447c77114bd1c2e6f58e008497092c103870a911b34ec1488d3c85330a6413e488b84a208a210cc6d504321b6a444c9931336) (q (ReplayFast.packedGroup 6 0x544194476b84a2130a3a7c9f90e951c761aa88bc85ab1fe444a832884971d943b585a111a618043d28a51107e21ac3b287710e9e220c16a832904961da452f89ad0e3a1c2233fc67f0cd1213611d81b090371a5c18b480f87720eec18a47bb8b3228e234bc19302e21cac47844b991a612e2319c0b701720c5221ec81b103910662aa853280bb017452543d58c2a07421e9ca510dc50e4646988c2863326cc53a8586843b03e453a80fc80b7016c03081b0833337f40a5c9a31c2215e20a3c14b0291041e0108019149a1854042884c80cf321c0cc8c8880bb13dc4698633043a051c03381a1034e125c761848909e6085c11f823b046e084c1068ce90d5e296c40f8e9511860e6420c883118ca2f2c09a80210032326c704831900ba164c08383d907a60f544cc84e90f761b52083c10d0c4615542a7810709d21074205839111de29421c8c33d10c2012c02689b514a219ec3488a1b130e0ca2083ce590dce362c6bb8697195223e45378ca5196a0dd43bd8bdf08f21edc1c88ca3196233343658cf50dae12946c18d971b5a1f443fb88030796201c4068a5b1b6e37044078df307323b54704891f107a041c52e844d1456371c6ea88151036207452888ef1bba2fd4430892500961ef463b8cdd0dfa33c42b084550f961234367890e86332f7c1cc8bcb14ce32f418c857711de294218ccca918ca0dd43bd84790f6e0e446518cb1103e1b9c6c58d770d2e23e45378ca5196a33343658cf50dae12946c18d971b5a1f443fb88030796201c4068a5b1b6e37044078e951be604d419e8ed518ee1bf432086f30b7e160c3e187cb0d9e0c640b084e910d20f4c7368e59087a272c5fa43199be6207c3738d8b1aee1a5c65488f914de329465a83750ef611e43db8391194632c466686cb19ea1b5c2528d831b2e36b43e887f710060f2c403880d14b636dc6e0880f198e33746788455091a35fc6c98da91b7e375c40a881b0f9a1f3c6e98ded1c023854258899f10463a541cc8a79063229ac6ef49878ff225323ddc91f0aaa0b9a2bbc04b0aed18ce10e8a5b11a6230c1cc808b00c6084c10680f911de294210eca7114da38246f9863300f2371c52d8db711a610646c5881f0dce35dc34b87d1193632a43fb806718ca23e45378ca5196a200c1ba8bcb0ef601d45ef84790f6e0e446518cb1199a1b2c4028807101a15ec24488c3073220bc416805b0f7633d436b84a51b06365c6d68dc11baa205440d85a3026a0cf476a84971d8613dc74a821d11a6296c46188ef14a10876516821d04b61abc6548c6506ea11e43db8391194632c46e386971b6e2fd407a892500961ef463b8a511bba337437e8deb19e2158470084550f96385424686cf0962267c411890f133218b44c3838894e301a404781b094db019403e81b0945b008400c8a4d04a2164a313c6251592189a4c3c89b11971c4c465421d94b6234c461863300b6261c3578a5b11a6230c10e88ef14a1087610e8a5b11a6230c1cc80fb04ae013443b49878732261c4778a50930f03d4026804b0d5e21da322c6b90f3219123ddc021003233a451686b904421e6407c85930f761916532878c8c67296c469882d105e230c1cc81b114ce01840ff81f7149a13b42798a790c6633a451686b914ca088407c879914f518ce52d88d3118606c40308a6709da32f40fb81ff103e20c43228a6d070229c40338399026213cc48f8a5d089a0b9c065863314a223bc07d80f9009a012c12d8a728c8b296c46984191b16207c3738d77193632a43fb87d11186299c65e88010d2e0f2c403880d1b6e15ec52681b103ee07fc0308df30732019c632837502622f2c3bd84891daa382424b8ec30c8a207c4168399106213b4279891f130e252441e844d018229a452880cb11de0c5407d80f9066e0134025825b06da21da322cbdf08f213dc27684f30c8a1edc1c88e95130e3294651844d196a32c45348ccb0d96331c1ec8cf519ba396436b8cf1094a11546c1848d1b2e35fc4888d931b8236a46ea8dbf102a374440d8ded103a380470a84b1133e39944838e61134615e47088dfd1bba379a53dc7bb0f1929e640f8dc7051e0d14534844d130d29ce52686af10ed29be37e8c9494db296c46984191b16207c3738d77193632a43fb87d110021a5c1e58807101a36dc2bd8df3118631941ba8bcb0ef6122476a8e09092e3b0c5ef847909ee13cc32287b707223a546528ca3196a32c466586cb198e33d466e86d719e2129422a8d83091a365c6bf89111b2637046d48dd51b7e20546e8881b1bda380470a84b1133e208c5288a6b9b161a5c3e88ca906ea1dec23c87b70722328c6588cc719ba33c422a848d1afe364c52d8db711de2fd449287c30f961b3c6ee831894d320c448f82ea94cf008400c8615014e0212532c73d0e760c5a530c021003e006430a88a28ef7302c604810c8bd301943bd40678bd20e643308a6100ca019c0d98213041a03e44778a5094c317a41cc8661035a06bc03e8213041a03e44778a508fb327d43a545e98bd2296c46188d28bd319842f4866100fa019c0d68213041a176c3ec45e9836606bc03285e90bb608343ecc0fd14ea03e218ecd9f1562368218ccd8b0f9a36ac6df8dd11bce37f470885791346399c53084af0fb21f4c3e78d9f1b420c6418e8a5c94c71f642574a619cc6241a52dc85b14a1) (ReplayFast.packedGroup 6 0x1cdc39c831691ff294447f8a1310b620bc30889d9011e0e824c8c46900960bfa4bec25b0f721432498c38d144923fe528808f13ce271c00089c911fe032c070891d026a24c418b882e92631a2c33349218d1e199a48ec3dd08a606f44da898a91ff294404780d691bb26d4211898a9193077c03a884c8cab2664525464f8c9e19542c144d799fe0efc67e40af89ae02bc4518c7e815f02bc64a48a3990e322454e8c7691273a041068e8285630ac4449488392be0ed42ce84f8910308e419440bf835a02fc0d745ef94a612f423f434f944e0d3a2ddc5bb14a517ae2f585ef062d21d6485854513b1208e2cb8386903b29443928b0b0ee9200e18f86150ff701e43f0ca6d14e2016c05347bb901e1d9a3dbcdd51d1a37ac73c8e01049628823d5c8d510f91e9e0a58dfd1bfe1b8c6ef87d28ed7292c38786750db51d0e0d98a45014612da397c691136a252a396c07b03591c763f688808dbb294427383290ff21dba34bc54f0c450d963e283648cfb334c0fe8cd48c2320b4417853c8b3308ac54582308af3200c3fd8cd319aa332c65f8a9f197913d6407878884eb188c13a8620825704c409544db903e29a2259c8eb123912c625984b0891b12cc40e445588aa123226bc0af192d12c64cf8822895f267c7334401880237e470944a9895e22341b884b50cf91296252888d09523622227c4a51b0911062528d82880315e44d143c99c2e12c21e0c5550db90efe3d58a4a874700541e043778042228a1b9c23b045d0dae2ec899086c3248452943518e6616643f0434f801a0e8a11fc19d0d2d086e1df8a30841b10844e9414f87060d8204ac7310cd61acc33340938fea1eda047c5970b661002045c8d30bb6230a034c08501f1018e04a814f043629441a8834f06ee0dac1b98069011e018c0458341073208341e484db079222e41cc88ef11a603ec02384d7107e13b42798a790882113c3c4824d09a216840498a79047d024e04989b509ea27ec4a989311105024e4178831008e26d427a894b05320c5419c8a4903ae024c1ce845311ee262a26dca53108627ac5078510841b06c4109820d11de03e21cfc453139508fe1cf823e87930e6448d89151636294c3c484f309da134447783b701f6013427a84db01f6013448b8b1b0c22096c38283c906c9184607c80bb05ea170441744db949a09444d9821312fa1c1c22782710e2e292a227c81f041229a21e4c5b301ad0e7e07d804705ea20b4418882f11ba232217cc33906290bd639687ba847f1dac526409584362944034806301160d0404a88ef073203ec0238a79088211fc26d84d6812b294410d834100c6023c034834f11de022c1cc80fb008e29e447688e5107e0d441b58373036221340d78135047e292c46986af0a3e02540d78259089e04c428e409581f202ec418882f105a113c17a8339012a024c18b847f03ae1d0c51e42f5862a0f2430889730aaa0e7c310871108a621d444482eb05f20bd41ac827d14120ee428843c994961abc28f85330aaa243c17482f5079209f2382c25b04a223fc52644f58d261a440eb82511499136e48a847e89af27ac41f8a0f13b21ce439b8445905e20b418b4441907e246c4078a5313d61096507851081f703ec54580f4876f095c52a420988a2113452e414f843629441a8834f06d60dcc034808f00c6022c1a0814f04120d3c034808f015a02ec4698425088216843d386210576292c42f83b6888306bc11f81350576292c1a786af0a3e25dc299855513891096528821b06820d3c1b98351029e2a2c41f8063011629c41cc88ef01ea02dc05680b90176261c4698a0f088205cc4b387051496217c42e8555121e0ba421282f504f9110611889df12fd08261cc88ef01f2096426b82bb073223bc4d98a4d01f6011c3ae89870e5e27ac50980f9107e111412c82090766110418c4445876623a45268259049a096c38e844506aa0f94348854114ba105c44389b50ad1135e15d844e876f15544e2414f8732294404780630116007c27b84f514a620fc4778a6f04262a2c5388a73141e03d44f581d703a6130c288804b09ae0edc26d8905029e29ac0a44a6f94a6018c04580f9136608345268a71142629ba08fc11f14b929e605b875c94e713dc5298a0f14df27ac397850694d7111c04983dc88af115c2308318930f294c318847e8edb294c27b847e8e57179c3dc873f10a51c7612c824d088a1c72125ce150961086e528808b00c6086c526824b0bb612e2024c0490eb50c6611e823714b9092e51c8318843729441a8834f06ee0dac1b98069011e018c0458341067a20fc417882d130e20b4417883114a220fc5358adb0b661dbc18b833914721d7410d8047062a29bc14c421b94a220c4417882d14d616d451c875d0b660c5c19c883f15b61dbc2d7858701f603f41cb825b01ae1a2c537844f05321cac18a876d0972092c525866b0a1625cc491853308fe155410d875a930f294c50989870a7a16cc5334a6f94a229ac2d98317067216d41dc86330eba0c5402380fb14960e5c34b844e94d7294441f8a1b0e91299e529882f07421bba51cc0bb09710f061e088dc939710241f2498794a2210c5098748889f06c40d7823d047e08dc09a8a4b14ba1abc28f891f05d20bac2aa844f0a65243e2a9855505c523e6525854b136d23c648a8a5290d725743fc894e8ee3)))) (q (q (ReplayFast.packedGroup 6 0x362c6bb86e711812abe469862095331ffc54a492d8b66208a492c9030d1a254449686c8921b139c2ce862c920f1b4c480471d90861c7247ecd8b1b02364c4864893953e07f60a482b082cb334c0fe8cd4827b04f40b242018f5a29e41008a990c4900ee017803a83e707cc30f488d92ca25a452f42d385a60c5a436cdd31bcd1fbe4b583288ee730243bd8a61063d1ba64b283e48d9739b473a8892823f1fbc2b840f185c60b9c078811e8d47294c26387848d4327ec1ee408b907e23bc045460593ce0f72254c6cb0c0a326c254447b8d961dcc23d469b8ee6241a344cc9b0c0a249226bc77310d912d664d86050d96135c35043718d96326c30284d70dd212d447e8689111a0dc4351869a8b931b2c64d860509ae17223e7c6cb0f9d204636588108af71b2c2bd45b98d96181464d84d70b710f5e3028c9b07ad126e3028c9b093515863028c9b0ac119c63658c9b0c0a135c338435f8c0a0d7a2d4c605193616a22b5c605193615aa241c605090506fe30281be8b7f326c2df47f799361fda005cc9b0016329c65d47d78d96326c30284d70fad15263b985488ae31dcc2b84aa98d9636fa552cc9b19492a8e64d8ca295431b2c6e0460b941e182c1ee42d38b821a3c4a5422d845a139c19482d310fd00ee01d875a953f1a1c4af8950953b021407a4a9991c60b8a54aca1b0e5d04e609c8766895b179c3c6448599361b2c30284850f9e2a2c25649018ee61fcc4804a938b7a32f2548ccdf19521f0a547c1f914b91bd648a86f48f931f2422a4a8d826206b2545c31d1b151dce5288ed5143a3b5a365cdb514b636da314cccd0d9508063128acb0c5107c63b981f1149907f610081fd063d2a2641f88d310f91dfe5268cbf19961dfa543c61503612a167448de71cea28de6fe8a369507288473c48cf870a233a540c6c30de929fe1288633045d0b6e1c282da94fb0a3c0de462b8f961b3a164c2c714a21fe44f7876f11ca1712132c26513de1fe4528427b863e00cc3154265858e0b24132827a94f70a3c1f24a798aaa292a53ac28f05d50b6e01982ec84f726d4222827b02a10ad615a82db13dd0b7665485bd19622902163c2c705ba27ba3baca510b862c443ba41d78c2a075a23cc4790c0b2f245e580ba85b332cc663860485670acc16c89ee94e720fc52842678882365a132c26704ca170a537c7310e660c5a535c4b703ee247a497c133035d11e623c81bf125e2fd2534ca4b0aaa25e2364c6c90ccd25464a88b0112a52986020805505cd2956015802705cd292614583e4864b367c1928da0947b115466e8cf0946f052c7304a3187560e724abc69112ad21e62d0887888ab135c22a44a989ae12a2367c4d70d9d1b5e26b86d6900b135c40243cb89ae0f2a242c4d709090f5e26b83d6895b135c2564a2d87560f92512ca110e5d21e64f58878942f0ecc223843e882729442688412941308ec2cc49ff90ae27fa4cfc04b112124fe52988570ddd17662ec87970f192476099840f07c522b667086cb0dca22b247fc12507c520765288a1b0b662072393cc870e4e3222302c5bd19b9180e302860312f123de4a58b15129923261f58e6c84d7294444f826b0e91224e7448e8b0bea39643ed48839d023a0c4b688928e3b279c47945dd826a0f722b2c7110e2a13fa0e9c8cb0cee0e2204dca4d04a2074c04d869e8abf294427386dd0b5a119220cc1bd088e0e3a1f4c1dd03650e4e0d981af077e168c310438f81420f92158ca1709f105f603a8a6082f3157c1b2414991361c720a3ca37076a1a1c4578954820f0ed43fc895481c305c40c986a90cda1a2c158407d80fa074a06fc0851459037625b8564813307840ed8a5c806f00dc4134039810a087201bc82f092e23fc52680370072207c5288a0f122a124442d80cb01be03840008a090a8a27644f38a4b0df61ad41f283dd06160c4405088c9063d00e6056899e806f2944507891510b6032c070800111a600dc2f3855911da2394417854513b2279c4ee89e30d86292c37d885307ba1ebc09a84ff1112220a01bc8ff149a094400080e10662294442d84970922245450780df01b6032c4178a0911a602644d18037020e062c1cc8a39111500de06f80db01c2032c1988a51002e004442d849111fe207c4698001092e2454507882f141202644d18a4d04a205f402180df01b60384065833114a2005c008885b092223fc40f88d30002125c48a8a0f105e282404c89a3149a094452586af0bba037400080df0196005c008833114a2216c24b88ff149a2454507881f01c2036c248882f11a6282404c89a30bba292c35789b5077e00dc525842312ee06f41738135083100de4c5845305ce0f941ee83e90aaa0684050803703a200e40a440dd845e166406e843702ee24742ea81cf02f204cc0a3417d860e0e641ca84bb14721784445822f062e035c21b8177047a1afc0be845307260e3c17548838e2a0e222eeca4b0d5e234c4f388e9133224fc46e843705ce16644458555077e02ec36a82630c4102664da8a4d04a2283c48a830b0622164c30a808503a212dc349813d013a02644a983df0366279c44183bf11ee1df2083c04b020e17342ee4a0989ba1cdc4ec49d38d2607524e5c82f0a890fa6525899907ca0f741f481a103a127263578a4a938f29340ee813d03a1268e1848a750609267e128850c8e6f) (q (ReplayFast.packedGroup 6 0x17842f28316916f12dc18f8293060d0b5645b82d490db2b9443648939d06160c49d8892960f0a944a64873904a21ca582c89f10fd16fe2df87bc96070dfc26d457f836a15fa580c5e108891f2e24d85bd0f952bf63f4857095f701bc40747ed94361ff448b872e8a031fe43f685008443088434f4af98bf2111213bc6c304ed1bc66058113181115c62c487e70a921bc4240857108e92bde25b86b495e7302449cc11512712bc6411831695d32ba436746959d023a0c2c18421083e1a52577c25d01e527d620f83e4906b052c2578e790d3620d47308e590bea27d2576c4af1cf12bae53c862095d32b343e54ae59aee362c37385aa8417082c3104ae392da0832570cd9315512b7e67a86d695bb32445514adb8b2e18b24e1c30b13852b6604c81b0955336a45544ad780ea12da2d2c5a50b190c86190809895ab1bcc2df47b5815a1ed215bc30b056d2b4e4928e8295a316fc6594acd8b7e1f0a565c7e715931bc42b84ac78f8618aa562cda91552374247ec8fd15512b0e1028770952305940028a2e948732cc52149f994423b0c4fc4a43997a290c6638a909583379c0cc4abb93ce276222accf108a92ac618f84b7056d287e2df8cb3198d01b6036875c93f339e44face8d12031fa448049df94a6245450886110cc5260e229898a9273045c52e449f9236245424f48c191822aa22d4c5a90d9d1dc645b8770926f2094510887390e6135a496c953124b107c210831e91f700c40164247848e0e341aa48df815a08ec39048758d1a02523e7c9f913e6297a1a8c5b106a10f5e1eb86e70f9d1f3648a8a0f13bd1a2e26387848b571f343e742d594360b54397457f833e294427385ab0afd182e3f6893683e3334c0f88cd48c0b1a3428545f1826a0862288c7f911f510ce1cc855e818303042f38432886b1f04004443394a220fc21b8433018202ec114825b1496237c35789b51116293451f8a51143608142af88b88183234c0604265810a0c7a0a3c5710fbe1bc2061c1310ecd03065258437086603041df87990b3103060a380c314a2210c525843108461abc22f88c312ee03044ee89e30c0a159434540c194961abc0618977059220b440f89b5084610c448a860b141e210c21a8437086617c428889d904ca293443a83290562222c1a280c08d1704d436d46678a9609d2305c59f06c20f922aac74106c71a2c333436194961abc4cc876a828f051c525843708660efc3cc8598828f292c35781470186294442184310846117c507836107ca207c3058135026619042aa4361941e210c4f38360828f292c21b8433028e0efc3cc8598828f292c3578a51018610c42118435086e10cc47a8a0f103e25dc16483630186292c357881f105a25dc1648875086610dc2cc823d046e28242188435084623d448a8461136a279c0a385f10b3a293450f8925094d0d8e1b183dc924b131c48f4875905e10dc2198431086a108c47a8a0f122a210c43a854513b218141b1c3e508320d8a43ac9e7105a20bc43a4147941e1df40a348fb92d6253213cc7f904f119ce525870f0ce61e0a449ca51113e24e2337c73d125918765018a5e8b3f1a1c4b6895089a3292c4af867512a20a741c442778f721e32061ca4b018610dc3cc8433077e1662100c7b30f8e2222061c0c3130225dc40f82c909a226044bb82c9086e10cc2188435084623d44bf82010186292c4da876b04ed134621b8433086210d421188f51302294c52883dd07ca106450d836284ef1a444698a51107e139c4a883b50b3a18b4504847f0c420d1448742018186292c417882d0f721912061c0c3040209da1b1c1350aa90b2652587130a9e191a13bc437086610c421a842311ea207c4bb898114a6292c29783dd07ca1064528813509a20e243898555077e1662100c4370866030c10083bf0b3108064da8437086610c421a842311ea25fc5288a9f105a207c41789811496266452680c314e6234c3be84e71186222c2cc8201017208dc11e827708c2294c2188423086611fc1a288fb098e136a13bc62d0b2e1114346859e84c70d1423f40f186721112061ca4d14e62aec5298a4b13321e6435c88d30862108c21a84330efa1dac06189f115fa27d423f8a5109ce230c2b289790db6243c337834504ee21fa061ca4b0f321ae44cc876b0efa118421b8433086210d4211881f105a20bc4bf8a4d01e2294c52589990f321ae44698431084610d421b8433136a25fc417881f105a23d43be876b1186080442987af0f82030c4fa878514a2239426889250ade098c4aa40c394a6234c4c180c3065214bc52884d1059103c652988d3136a03c447a8a4b0f3229bc5288a5311a6292c449878508fe13441a28265121e0bac02883290a660c2c30a836304e903c630e823b046e08f455880f114f214cc29a866f08892aee52587990d72294c21884230866157429783dd07ca294409a813309a2147c32085559496108c21a897f12ee1b5436d85550e1e0b9c2738313096e0cf419482b30ff22ad64b5850084ef165c2224263888a221c41142018ed61df44698a4b040227c457e89f508fe2944273856512f21b6c4878263068a21fa100ca5311a6030c19482650a5e134452840c38b3a11fc06080c3068a1eac13b820081830b8c48780c104e917c642586110be12ace2f3888a9563293452984c70f09082e10586249183) (ReplayFast.packedGroup 6 0x111c53a4a579d8212bc51a8a570d352e6e1cc862f14ee0c1a09fc167026204fa56acc771496319437e8ad481fb03f407b8a5101120e6450988570e491cb611d872c854b0a9415083888b1724644da858a96af2d5c2e14b8792062e1a462c7a10ce5126e24d88c50c5516e62dc8a630dc52e6618f828b0a351f7e3ed87de969b2b2457e87dd169a1f9a5cbc135172b0a140de4a07940e03f25c9cdff02952e464d183030086011c18f829306292e3e141829888330a3c20c450991de14225c6c9c70cbd0c8e1e88196864307740ef832106460cac18f4b8b938e2d8618f84b7052a268a0ecc14504ba0762479c9e910ae23ca3e0c7af0f82112a57ece6d1cc639d43658e8f15f92ab65b08a5286032ab41804b8980f229c41b34b87936a262a41acaa51bd63804409824b096237446f38dfd10692e1618a851d0093263c02448ad99621dfc66688ac97071a4c348869e970316844698624961f176c5874b7f851e0d9a09ec31f0c2a04f25bec733070d2dee52983ab08fd2de604487488ad732fc2b5488d911a3a02577c08715dd1636136858c88fb169c1c3431b863611f23aec00d097a01cc3ae4b778dfa292a31ac0890c6a03ca5baca5310ae192249fca53141e24fa5b9c1a90b312dc652984f708fd249e11d892696df32a45268cbf0b7a16e25b6c96711bd272e15d89ca96c3133c29149cb94a22d84529884b14a620b44e58648881f04cc20783de96d72c743f04b69826602741ed46b3907e2942290c6b30a412d9e09885d696cb18ac57287d296c7022410e4b6182da0ec423184f7088e10fa2e5c0eb1345020e26f831f010608721c7c38f07b902962e58314813b029404e818e96bf140c49045cb944e01b2072c30301ca0bfa203c295080d14862e5852096bb08642734ad782662b5a5adc57b10252d664d087d889d7165c3134247861e1ad20fdc4eb048d07d6185831103f607d25abc3cd0c5d2d5625e834b151909e652884e704f20ca25a9c295063d18f648f863d05d51cd6529873513d6141a3f0c6150fc20c7a59eca9d167907060e081b289c709742714b5183ba2d42391c7230e4e1b72022c04506052d460ef827a969f0e642ac4a3594a6210c51a424594ba026412281b0826f04bc09b834e969b104474441e583ca247a17ac5f905e907fe2d0852083f707fc0fd831e969718c421f4b0d877a2c321d3c105074d08e62a787ad047225e244bc5b509ce1fe450d88968fc301d43f04b498b621c925a3c3cd0ffe0c121a4c34908fd2d1652684cf028a1a7a4c4ca4d099e2622520c133063d11266588a4108a9091e22482469687024c37e8adc807303fc01c4b1d83ba04cc2eb45078a0e2c7424e4b4199ba1b5a59fca45063d2cf6089831e95c311e45704b3b94e20c7a59cc96b0d312cde6d6881095e718ac37288048937201424d86e50c552b860498adc926b13dc4258a528a8324542a042a7949a1a4410286c5054e1d922a0ca4d14221a442a08935040a0a9e13782a69433362c3738ae08ba716742e947c78f721b0c579400991da28643e38008854f254c0a882a706512cd6517800302c91206240847495ff1d2457f85c295e71e5c2564a0595e6302a1e4cdfd0791231646286988ee3113c6cb47198d22081438c8a050ee11a163428764960b167458247198d220814384871906512cce60585cf181112663488150885f10bc24c4b318d0e253238dc6330e411c6638c871b14bd2af655e847e8233046452e4b2f837e1bca596cdad15492cae0df8b2981162fd258fc07b03612c362628784871709241c54a939cc639d474787e90b12120423a8ac90fce104474445cb8b2e172a3d3c7d50f4d00ee01d8314951f010c02f4a6b9bda38022b8ce890ae1201665485610c562a4c2b5432791de17cc461432181320c9c19041f594d607d448f466f949a097427245df8bbe19ba101ccd319aa080c54747bb8c2227fa2e9c32909ce174a1a7c0130f7500560098015069d03860ce874101c104ae1d7812a8583004400782c0894b201425243cb87961292403c805100d2a861e5880689031524240442f8a9210ba408caa110212ace5508dd6954b2a846ea40af815e2a9236bccf70dad2a8e6498aa28887112422147cb8f96294a521cb0d14a513d627a8a528d171a2c529490981762aca209c4cf082523ee475839900960c0a1d1c01107450dde00f83768d531e9458f40ab815623ea33fc6a90cfd237622988dc878304d41e0483b8e762424347883a884f01342134429826a10a216cc2d914851f2e25e87888d9f1f2c3674b278f7221da08ec11b023a0f6a592c80f161914fe526873d0b661ee429f49ed820227b2591c06f03592c863dc82d594360b52446c88d1d051b26021811301ed1a0e341895105421b224d4ce011bba37aa470c29304f90e6e1cd89a880d701cc035406d810601b23ecc8e10fb10cbe4a88955143a0cba2b5c56b0d9d2b4e5698e80963f23843a74a9d821a2a72480ce8d1d8624020d1c1a303a9018634f806103a910d650a8434963333743e445f79d023a0c4b48e830b06193c4b285f6962f1a5458aca5514c215f2190c3210c291ede04484648a03139c1da850106511c762a2871c89af365c4128dad09ae2a843db4b13800a1852588c04d01e52c3e47788c2961b12f423f4b0b876a2552443c88712952c26407847e9277))) (q (q (ReplayFast.packedGroup 6 0x4d41c442638a6222244d685668447111c47a40f1897a03c210fc8890acd085622984471315070609983e6825f111c231843e823b0bac47180cb85ce29e435a862280ff01fc52680bb14961e6452885df088a1cec13b40818b82248203fc0ad044627d410a8bcd11a602dc05c82270176292c3cc86e900fe16845c089e503fe2eac2a58a790d72032c4c9899b0102168405c82270176064c0ce83390e621adc52182a914a228e4476844b09fe27cc544408181aa0204416844511860cfc0978a6f0b1a0ca4521878d097e294415489f309fd020635c85a10d461e6446980d5105a11144618a6f07c20b7c3c6808905520bdc23f8bbd1112294404089f30239032e5258223044e02b44fa8215179a02ec05c80b70dd201fc0ff86b911a6279453c8d770a9616845d5879917021a8c7618bdf08f21fd4057800b18ca219465b85791c12032c10a80bb0446089c05689f5179a087c05c80b70dd201fc52581ff0d521ae46bb88d313ca152c2d0879917021a8c7618bdf08f21fd4057800b18ca219465b85791c122fd40008017050a29bc52185530f1a29446ee8dc71d2a0aa437188271472362c47688e508fe1e145de86e701b6133c73689b5111a262c5df89030bbe0f8472c8cbf0efe02244428807151220344f9857b09fe204c1a6843d10e628841258e011bd62a946d68d9708821b5c16c8ad50d122e6c3bd8a05096e114428980b507c9032e18a8339025e0354413882d088a230c6c58a6f07c21634373878d01121d642c1847f0f0a2ef465f877f14a2377426788070dc62214736880d0102371c316887f0af63964409843d019611e409f8ad481970a4416c85530dae3a54065411d913a2a22065c44109ad02061a5814f04c60d0441e830f123e12dc49c81e7014d01fe7618a4b0f32234c297847f0aba1acc5de87ab16aa371c03f8b551b8e04d409883150002032c155407f836606b452281c103ba168c03f80c30c42020418a846f0002036c06585530d72230c41382ab07321b444da84b713162e6c5c88903023a11b2155ca510dc639b46ee8bdf08f2319443287f5015e32dc65488ad0d6616f400585791496234c7048bf50e1a230c6c583990a4235dc37388070d7220bc4da880d0af6204c155854f05ba29e42a786b90dce35dc736847910ca1fd40578cb7195222b4658800b0af22fd4229897712e6266448782e71d2a39641658311067a1dec0428a6d0d2a1a241db87bd164211ea16ec5531d2a262c5df89030bbe396465f843d05ba1b5c2208d971b5a2a9441a8deb143238046bf824b0f9228843e188730df61a22155c82f14961ae43cc88d30f5a14d436a8783088a170422989931332266c15583e509fe25a434689528df71bc434a4553888e030421f452194961e64290899d0aa61b52374c9f50446234c05d884b1186089c5258a51132e1e6435c882f105a12b437483390d5a030c18b8693141e183c48a89b5110d1ba63198037050a236c25382990f56245438e89d913c627743d786fb13de1ba427f4281850223825e7c7ab14261e12423c843108e11fa5e6c08b14a1181639889190c0927d6529884b132e192452849978e8e1d1422241398e661112097c12f02711ab60988996851b0a344fa43638d5a0d8a5e5c28905d12f260988a448ecb008401182bb096e0a5422f89a284df1d9413786c4978f04d42994bc58f56283c25042078652232c10387068ab70eac43483e289c3156c38984e0966325b45984bc384b6095c44a40b38f561e12024c0b300620122284ca510b6a286c2844bc1905a20bc5dfc36d0b82262a5deca53099a294c279878497771abc1aac915136a262a091c6af136a262a08cc12302310906120835495ff2bfc5284bb9949a286c1534bb780f6027a326cc0b0c9a302241aca511bba1b8c41a4bb594a60eac556491392260c7a5d9c9b508092ec60b881690d392bd6507842515ea1bba3c5c0bb0f1608ca5cec92715361ed255dca1315752af65298abd09412aee421890b15752d7e3578b86967b193c44645bb8f5616ea440c7ad04ea22020c7c25d0096063a01ec03d0629287623c8ad48d131a24525440f923a2a9c20747ab943a2942171c7ab05220b8a2e9c1b9033e06d42e94b0d815e31941ba437994a222841bc417786ba05da19aca51108e0cd24d3c453134d18f615d863c8c9b193459e42398472292a340c1930d0101260088048961305c45af4afd9612294a462c8c5149526f65868a52826f003c09b47c78e521f1a21ac9bd08692a4e5498afc8f9b210c3e6434f801e0d3a236c9b508d9128e52984a28ec31d845264071866601c25acc831173918d612d863496871ea45ac45df908a177a1a8c84506a121965a18a4a884b1094529486390ca218a5d7c30900560bfa5d6c3b50652163e3fc89ee88fb163c23e45438a86294a5d2c44700a1150e29e854293c31e6430d49a1934227845d24bab8f32082a33ac67507112ea64da898a94ef0c1c53b8308974f04d429945078a0e294a26cc4d90edd2e963d4874a97470efc3cc822e8b170a642c549079d123b044834107837206ac4da810694e329c431d49b78ca20ca2454ca4b0f4226da340c68111512e8603c81ae973f137c0f589c0860311a4025830113211dae52587990d561df230dca4b0d561daa0ebc1d7149901c6038861a973b0f3441b82fe94eb) (ReplayFast.packedGroup 6 0x1b9c59644498b7a112260dc399039130666638c178b7a28f203eca4d010a01f2262c4cb098a297249fc91b127d20666c08d8b11fa364c6e88ab31bda20642468e011c062fbe3718ddf1bcd138e2718a4c963701fc2bb49219afe2c6a0e6c04d17dd07260e481cd01e50d6e18b835b124101f603e821c982b03642c945479422151a036c0b700d92a6e1198a9b045d0996526826503ad204659b8a8b1021304e04989e118cd304637e8b2f159924be0ee892e95c331dc5704aa5965a2a94545ca8b1b25303e3e1862a8b03021c02584df01521602606c04906292bae2238a75145623545754c07888e3002602caa9163222fa5ecc30b17b1300e58282d498030c2c14582e6807f05d401f4bff863206c256ec4f7076210fa040c82f010211121fdc1350cee29f21eac29507f60fdc1ea494f83be18e44a7494d87520f92451cad3021616da3f7c94d16621fba049c09315ba2a8c45186f297fb1eac267895497f7131c266891e8c170ca41da860a95eb284457a4bf98b7e28f422a8bf78b7a2f8a5f9cc6502bd2fc64da846313152fbe025870097db100c17f4be9897a2fa2455ca5109ce1dd23fac7f50efd229e52984f70c411dde3bb88ab114e0ca25f5c91f13452fa626788a497cf1bcc5664be594a221644c84be3997a2b32362ca4d0f721b1234fc0890b662934128869e97c30f8c55383de937729ec1c789ba97bb293465f85bd198e2d020afc15f15ba2a8c4518b2e95c32cac63f8aa313c2319c59749ad9496319437e8ae08fef1fdc4d643cb8f7a1fd42bc877f07950be641882f8954b36bc5524ab39b5e2aca408cdaf102120266d68ab2889f113c4044b57889e3662220c44110112c6e2208d988daf337c36b445599be1152586cb0d19692bfe5868cb680172c3400540af815e32d23fac0af196d1ef6057800a8d131a243de47c38d121f0a23cc6891965024e23c8092837f11e43fa415f837e024a0adc15b02bd176639885d8932f2c6c529412f857604ba3c8caff16ad1e3635587af0f221e3218ec31d14a1202e00f89968d67202c52943e787ce293215ec6b314a102ce50780b280930af40244681833a1a0246dc3ab11b52c263a08b0889431284529464994a223bc324413782ce04da5edc8651aee207a4d6c57913590f2e56f83ca935b26b41e54801949a32fc2de8800965706fc3fa49f5810a0762470ca4d197e16f44704865965631941ba80af17b631941ba80af00162f746548cb50af2201c4568865037e2fd44fa4bdb949a32fc5ed85bd100e33846658cb5196e32a443281bf17ea0dac399873108892f763e38b2a97b30a2c35a4b2b98ca0dd40578ce915422f644328a5116552f6e65f8a4d001616f44004bd9801632dc2bc4af38e761cf422242798afe09e23aec84314a115ae015831e8ac315842b541f380261d720f6c1ed03e511c6346847084d709ac43f4a07867a2b4a26bc0f70732281a130c261072e135a4e8c3bb13a115ae579856a97af12f45eac28f119d2f4e0258aee97a306d40cf855e8ddb264c37646df8ef61bc436f8698979b02d42eb4b4d9cb2398446387e90b122d3424045c98b9212d474547df8fbe2b2203ac021003208ec30a807503612f2e056825100712efe52984bd08fd2eae05689ec948700d436a45b59486294a18ec5b511de1c920dbc1330c2a06da02aca19063a2aa2015c02b00aa15f25aac0bb0bce08a2452c4f7077a129a233c4f716d90d661cb846706b11af645287d1110515064da85408bb31af42ec4b498b1210ba3a2c8e50e892c8615d816d025d27962f389e49637284c57ac53d0ddd01ae05b806a95ab1eac50784a28ef312dc4d146f98ef2078c52644d384a2117c1cb84d30df12b1e52589990711290e1de8620943b362c373880c94030a2c18f49f5811629424f0cc770dfa1d5a4d6c8ad15bd12862508abf0a45265e00c802110051e6e50e87c28f271e4c3cd8a5e92f3292c2a58978932329443ff8a0090170eac3c248099012202c5458d968de711e437946a18d4221fa4c1c29110fd1a8614886a092af26d436189828eaf31fc56e44eb91a6178427547558eaa1d5c380427d857e09f2420c7b9108113a6507884313b1057e0af809909d1253e52486149223253c58d894c91eb111419c821b0629088e15d822291c3332c67048878de22a42442ca1d158d21ce48189b512a5216e65485bd0b5120d646a884b11851f9e42583908fb326d44ab47c99096234c4614745919a230a38ecaf514a50b766c5844f1b2e2024488857b154a37ac40c843d104a38041258a211cf23a343f48589085e2b243f38e891cea39840a58dfd05ba379a386c54508f91bee42b885b08fd037e06f8a4c8dd30a5c4c846b78f361f62354c7990d511ace2da88ef0a311aa635c84ac8bbf177c222464990b22d22310ca53099e128a2c6ca6504ed09fe13f88e08acf2784525455d8a8a24fa022c4b708d201144894535896e0a5418245319436177c169452180b629b41db4513899a135e2358358897f0c2c5e5447b94a61d1449f43e994a61d1c5ba42dd9afe0b7217cc827088a22dc17c42dd9432374203fc07f05ba294c1dc83bb0c650f9e0ee851285ef0c2c188880285bb0b7405b42df936a2a7a16eca5100fe215c05c880f0c921d1c3a2844485b320b44178a6f14ca2934165c13307d101fe418807e8557)) (q (ReplayFast.packedGroup 6 0xf4a54cc6e7166d126e6548bdf0de62b3424d490d921a0ca23c1c8cb158d1b5e54c87830b810a8e6548bdf167a32c466381bf015e22b43cd86d684df0a8c13745a581aa16925fbcb4117ee1b5a5f3ca4b18ca1bf45f34bb1980a37421c5c38b149928de2238a4d0752253c26149b19bce28dc72c8e6d0d2a26c21d7c173075d12be73084ae8a572ec4047852a9403111c3bd86f114022ba25d0c77b0de230b2415ce5914a2377437188130e16379c21e824b033220aa443ce8111060f1c0ef8ba08937126c0d5888684e724141394c4386620ccc4b348bd888e22f261ec3a1132d30de74689069443398c43144af90c612bc5104c1393321abc4c54b9f8d321f0a5c9c8cb078128be32e85c4857b18ac4438a2f057a2fd2549c83315252d7e72c8b931cc2218c5a68a6307a5221e654862b110e15825a4ca8315092cf60df8c12950b3a3473089b19cea241e41c8906812b025438e8a5085b70c4416d49018d5a1b2c36988d08537139c14d471d94a6215c48a871c896b1bac25a48d1823e120244bcde7079215c65418e8d0fd220540cc843d1cc212bc73a85708c1719dc4cc860a90ab23bc41f88968b931f5c0cc414b8b92052a3d1c99916bd1a6e7468dd1150a031a287c7df16911426056852483d7319404941e59d2a1fa204ac09514a2022a0e8c1eb03c9032652888550a11031e36984751885025604a8257015a031c11d8232818f292c480816f103e059c528883f09da13cc12b80ad167a29345e5883101921eac50a8a03018e15dc10e83990112021c2328c0d11322344142888908a6001c35a891f096e07ac20d89da819329444808831167a29345e5816f103e05ac0b3883f04ae02b40648831149a2f2c5288901107e13b427b804b149602b433b89991206262c3768bf113621d3c287869b0f3a2d645a3810301b21e8a064c0c7043a1e7404388d1181a203c2298285186d031e5268bcb09da13cc08180c9018e20f4185830f096e2fec5cf813b03a123465288a4b0f420b241fc84e68f4712dc5fd809a8e9f23443d1874e986f1ad425b838e96f325140914b3d94a2292c11f8a470889240604a8257015a143240dc9eb122a1cdc274479d84ae15dc10e839916f1143e525844b0f3a143c36d48179d1a3a2423a8c3d09011cd61b4836f14b91a6e3b7877507323112266ce59186d0be672c881685eb2b4c480409594a2022c04a8bcb149a292c52882f4812b294441f87350d362944525804b167a097440d83991416022404383e1105e0bd422285c10672025403f857700922eac60686930206041440782f9050a07740e884cd098e08241c7481b8bce294425c42f5905e20b417a881a967b292c5288a4d047e2cf257ac7bd087a379c3f9824b150620cc2a48481070e0f4c57a493d92360eac49e4c458112267a551c81514d612345514a218dd6288225ac4b5090130d640a8a6b127d205e40b88c70fd20e1c61a84809877066441c8a631875310e1c3842e919f14744674c4198ca057a61fc70b13f3209412589f8987b1b4c1c34c379cc230da49bc8130e1610f449b4c3b95922d32415ce61095e205c46386eb105530e674684810fd20e1a61bce59102e231c3f48387085e30d62c48c33906620e42088e6c95eb06643f48e61118d2b2673088169547209412586eb150628862408e8d096924fe21e824b104a2a0c3758e8d105710bc25ac7e9023d10066fe8400828f12d40a347db8fb63a2a257c4af1055218e2578e7a907328844154817944239ea3f9cded1c051ef66f588168af31ef42bc400b801615e2375cec110711ab676087f2823f3b0408f45499d8620e223acec30fe50e1e761811e86e3168c1c3414b86e22c341ba8c7f0de62a8c658862915be099c5968deb1c02092c5108e79198e28f46bf8d93155237446f38dfd0296398473a8e8f0da62b240058579100e11042bd8813087a20cc2c484750a923bb21adc5c106b50f561ea8a4c836f006c0db415d95ea294a0adc15d02b5144e3758a4c84bf097c28945d9876224fa1b1c5e110c50b163df85d8833b064c0ce836284470ea4111403f858a00fa344c4790d110ebe1d786ac809300340244b0983262c2223cc09308f11dde3e787768be3000c5cc898d08a617c2618c0031731191e037863a8bbb17743234c2f936a1b0c4c54b3d85ea11124f2c57b10291bae04384c2807317cc05d80388cdf29340a2866e8d37292c3ca867713321ae436d84fb0dd6111457c87331091194646989e48b072cf432885828b4f39647618dd31bda38041258a210d3639840a585a71bf92ace2f388409003002c40041e583ca12da545c80915162aca32ccc0b0cb23022616c91d173130ae6e38b2c98530cdc2224c2799aa1be46694be5804600841924b078032006c19245a79bba379a2c8c5a70b222df249bc24b1d8624da3c1ca1b0b662f922eec78308a617723ecc3b50fb109be137832886a70d4c2e7429d853a2c1a60cccbf18322932612c3b10aa51b9630e86e5168118765688bdc85e70bcc30e4c2395522aca1fac3f5145930763b88c1c984335fc5524c1995a23062585cad10b7d09ce1398b0a92c7258c3c04aa596ae2a9260fc07f19d1014e40783e4805300a4029857c804f009c020857c819b033406881b095d318e44a6456b90c215aa327ca4d197e16f457445838c9e160c32b888c983b) (ReplayFast.packedGroup 6 0x2902014c77b0b3e2b8c2c78698804f3a047418679083a10840858883096e24942ce8043004e00a430b805e82170944034810b063229b22d5c6e70b5521b6043828512cd12a625489de8d5b1ff42a345a797462b4c34a80850b4e25c416444a9922a12a22fec6f10d32001413244a997be06fc65480af167a22b42bc8cb117ba129465f8cc7149a16f43738a510dc639b452586fd1b8e396463b881f1aee11042bd85a919d228f46328b391afe308431588150d4a2aa46e88a6b091a209c6c58ae50faa0f242548e61080237743e944a99cb22a0c4198cbf17ea2f7c73a88c70d5a241c2178e811d06047c4b5896d0da61a643ed8ddd095116a623d83e90889169e3488713040a1c1c12d8b10899b0c6454d42b58ff20ad455a42d581ae0b521b2c1af03620efc5e341ed83da207a15ecddd118230120f6cbdf037e32a40578b3d0bfa33a43fb88ad15be35dc22081ed14a616a45288e951cb232c463b89c906ca292c37e8e091bba13341d586b3179e1bec63286f317f235fc5ab8a99104e230454587bd087a21b46548b3d19621bf463b86f317f206fc05788ad15be35dc6bf8b5711822a2c2b68cbd159a1c4c38782bd0b8e169a436c3ef105329ec5f084530555169e57285a6899b29440f685a90bfa292c37e8bdf037e32a40578b3d19d21fdc4568adf1aee110474a8cb118ee1b5c6328d8b0de6099c5fc8a9917be06fc0578b3d115a2b7c6bb8d7f16ae286c34889b51c121bf463b8ddd0dae230454586e3099a2fd404544cd9cb21ef421e8e6d17be24dc3858e811d06092c288896d099a1a640cc856110d91b5e41486d686cb32a45ef8b3d196207b42fe8a5315e615b465e8cc7037e02bc67487f7115a2b7c6bb84411b8e15ec52886e31bba204c2d483ab179e20fc74a8e5918ee292c6328b390dfa0d9422a8bf51afe308424d870b091a38245184af394a2022c5fa8e091cda2f7c0df8ca9015e2cf42fe8ce90fee22b456f8d770882371c2bd86e303da3a5472c8cb118ee292c63286fd0de62fe46bf8c21102a10f451885610cb21bc434a8ddd126d28c63718dc71aee1a9402a8dd114d6092c26681991bba379a466c23d123d1e6e48d8be08bfb16a43dc8a4b0d522bca1ffc3ff17d916a640f81ed149a15b452586fd17be06fc65480af167a22b42bc8cb117ba12946bb84411cda32fc66385bd14a23a5463b8ddd1c12022c6328b3917ea2c646bf8b57102235dc6bf86e31cb22f7c41388c1151624dc57a8e811d06374c4b6896b15ca1a642d4456d8ada294a0f6c81f17be06fc65480af167a22b42bc8d77100e1e6c525872b19d22b7c22086af0dfa1b9c2fe81ed19622d7c65e8cc714a231dc371808f104e362c1338b371c12022c5fa8c651672126c22a8d8115ca23f46e98a8b119a1abc5a68dc71462114c1aa4b4d8822396440a8a6b091a092c41c8e950faa06647308863169a298c6ee87d2936f1a4428b86d0919b04d4368cb09088917f6528879b16ea184224cc11114b9081e12d81cc83db2454528879b142626d4348895309321fb45af8857105e002429e89ff05de292c3578bbb0dda2ee44cd825b0f66222427f88cd118602ec2f08ba3062e020434081350d9a1b4438381ed0b4617f40d78763040e1da444c417981ae05e20f6c61f03da26da5afc79b14a2023c5af892308892d7e3cd8a4b14a21abc5dd86ed0c221eec4ee875890572e6446e89128eb3266c35789b500121a4442b8a13011e020436687090f661d6427f844b0e9118de42b87ed122a20bc4cb43658f8a1abc4da84e106ca2ecc31b855e8f3732a45ef8b3d196232fc6638a4d0b7a20ac3cd8b18967331dc5f3479b97be1e6a415c81f149a20ac59c84cf14a2292c413808b01be2fd472c8ca917be2cf465881bf015e22b45ee8579094a113c6bb8d7f16ae2a6437188c115162054704843d1d2a30d467483ab0822362c37386af0dfa16f465f8c77122a26d410a8c2d18ca1bc41eb8ddd1ba61c2c5b78de7049620e45af4c35949a133c1d5840f11a6215c3578b4f01be20c432f801d17162e6448a88dc967332a45ef8b3d196206fc05788ad17ba15e4252844f1aee35fc5ab8a9914a21b8c525882711822a2c40a8d8b0dce1abc37e8a4d0b7a32fc74a8e5918ee39b448a89b5105e0d543768b39105a266c48a88d310ae179c2a2878d09d2277427f8558967333a4704808b087a2fd463286f30c9e2b946e98a6b04962a0c6ee8de7033215c45498e811d0616e42cf8b389057207c41544af902a066421e84ae905732a45ef8b3d196206fc05788ad17ba15e4252844f1aee35fc5ab8a99189633a452586fd1d2a31dc61a8411104e23047048a8b18ca1bcc3278ae51ba620aa61aca510dc632a45ef8b3d196206fc05788ad17ba15e4252844f1aee35fc5ab8a990dce312c6748a4b0d5e1bf452685bd197e3a5472c8c771cda24544da8e09104e022c6c588c117ea08544188a8b102a10f46268dc7051e3194379864f15ca374c5358c3504963a047418a57083e10840cc87730fad313672c8a510dc6205421e89b51cda3a546548c7717be37445358c3504963a047418a570b3e25ac0cc86990faa0d7c6234c4b9892294254bca4d04a2007c01080df152e0992624c91507d211ec2224c478c9e2b92622c6990909301672c8dc7183a37443de8de7087a1fcc12584cd0332))))) (q (q (q (ReplayFast.packedGroup 6 0x19041eb88cb06521c244b687530d4d0f5e19e84ab0c7e0c5c46a85e50ccd0c6e6ee870b04962a0c409843d002e004452887ff0532250457284bd1d06374c6f3819915090b3e0f682c3088e26d4128802714962e8c36389af026a19041438a5110ae283c15783cd0ffe2454013828703da111c1f282c3136a14441c789530b3e0ca419e82a3096e295421b8304855f0f945288a0f16621fbc2b4852d067a0e6458a82a3924a0f8c1468a408297017c364831e828f39b472c8a8b126e1b8a085c7bd127e1b8c3854069940e221a013c02701162942013c069004e15b45268bf5197a10440f6845f14961bf452983b11cb20aec223840f140229443718b7b109e1acc5e78c65104e38243b280c719d2051c1f78403129a0b3c4d140c78f32179c13b873b0bbd009e72c8dc7004e29345fa8cbd05462f7c0df8ca9015e2cf44568579094a052c6748cb1198e07b40348a5316721154227857b14a21b8c63b8a4b0dfa319424d8d81154a20546ee870b091a1a444da83b1016639b436b8d8b11fa37446f383c9150620cc70481991cc239d446380c71d121f6c7408e8314c614444b687d30d32042a0a5c02703da01a452983b1149626d452880b3149a179c3cc8277055d009e0f6806914a60ec40a586911cb2377452886e31b8e2f7c0df8ca9015e2cf4456802719d22b7c3fb8cb114961bf463b8c650de62fe4227857b1026382421e89b5016639b45fa86d71b163074385824b150620cc40f8e6d1cb22f7c4608dd11bce06647308e75118e031c74487db1d023a0c531851112da1f4c34c880515c9052e5258c771952371c0348bf50dfa009c6748bdf167a32c463286f317f2193c6c08a510dc637747048cbf1cb239b40df80af115a2b7c552870b04962a0c2de86e70fee113c2bd8813091a20cc0a58d77103d009e0f6806914a60ec452586af136a294442380b30f0a01fc0138cbf0d221ee420281cd040a306c2af402797be06fc65480af167a22b42bc8a4b0dfa31dc0f6806918ca1bcc65885bf17ee12943cc85bd1cda371c59c8b19089e15ec40f8ddd14a21b8c4098e591aee35fc610870b091a294c03f85e707622ef422382bb11a629443718ddd1cb2209c25d8a19004e37444128de707922a0c74680c71d1239d47308e090331052e7368e590d4a052c7368e5917be1a945548dd11bce06647308e75118e031c74487db1d06298c4b6896b188a1f4a0a5caa91d021a6a034c06901162942034ca4b03da01a40a5831b0e5633a437e8c6514a2284c3718bf50eba0ea42088e590576103c5008e09104e1d94200872b044605cc35783a9088e023c46d84d304a200dc4b3863314fe021c11b823d043a184404081350bd20f5a200ccbd103e051e6ee8dc717be06fc65480af167a22b456f87f7196231dc3798bf9089e15ec4028d81154a205421e8a191ba229ac12588391b161b9c6bb8ae50faa066473088631d1a1f4c53187dd1d121b4c2c4842f028e309c3e881650cbe000c219431b91a61d7452688db006e0ebc319825109a6133c06f89c70752117c15d8223088e2e6425b8967003a209c2728513010e2e344d183f103c21ec41ca8b4f063613321ebc55b07c6044431c420d893616aa0a5c14b03da25fc5288a130cc618420a5c1ed029625fa0deca4d04a2111c54b8a3710da2ba20a5c81f00d238245ef81bf195202bc59e88ad0af232c45ee84a5197e331c52685bd0822371c72c8d77088215ec59c8b19184229446ee86e3104e204c38588c1087a092c6e88de7033239844318c370fba16a45318ce916c904365fc88c080d301a4528808a80d3245440f806882171af41eb406994a207b452584a90216293404786af00d206f42224069821629343488a51141e12a40f682bb136a252c1e683b1088e00a452586af1b8e32a45ef8b3d196201a467486fd18ee31943798bf9082a2fd465e849b11fa374457287d50dce35dc6c588d310861b8c7368e59021a10dc4d183110616059433884011cc238246ee814a821b154c114829104b6300a085c81f1b8e2f7c0df8ca9015e2cf4456806919d22b7c3fb8cb114961bf463b81ed095231943798bf9089e15ec52883b117ea283c3718e6d1cb235dc15d8447136a30846bf86af005220542b086a500aa3744535848d02161a442a3808f0a56254c1e687fd15ca1f541e48a8310660434704820d037a1112106ce590dc6066473088c704a2234c7368dc7111637743e98a63086e1b2c25d8baf0da6169c287410b8b7a382472c8dc71aee32a45ef8b3d196201a46748a4b0dfa31dc0f684a918ca1bcc5fc8d7f17ea294450783b1088e26d401485610d4a01546e88cbf090a1f5437181991cc239b43738ddd021506f619c8555172e18ca086c08f07621abc12888d3108602ec2f289090a7a0c5c2aa867f026a06f45f08b950522259c5828087041a17a410e410b8296209c6c54069903e07b45258ddd14a21b8c6e38ca917be2cf465881bf015e22b4254872b17ba15e42528a4d0b7a32fc6638b391632113c2bd881318ca179c42188d307622fd45078e6d0dfa396463b8d77088e26d4610870b091a209c4608dd11bce0f2454188330052216c57287d3080239844638e090ab2298c47688e50d9620b441786d30a8a1624274878d085e278c44687de80bf04340344029981630243bd86f10ca600a41f28be10516) (q (ReplayFast.packedGroup 6 0x682034ce590dce35dc0df8ca9034e02bc59e88ad100e2b7c2208d8b04ce2cdc37185bd1962331c51e88c11012205421e8e9518ee1bf46328b390c562b946e98a6b1546092c08e8068837b396440a843d17be2cf46588cc7147a23047368dd100da221457241a7815e15e20d0cddd033216e454940d7804a207c03980bf105e215c4da8915141e1fb4348853d12a62764177808f13c6035c040835505420b843ac89a7073610a205fc82f10ae26d448a8a0f149a18dc3f68691001214f427984ed092a254c4ec82ef11a6023c4f180d701020d5410a82a7026a0b843d9847317c20f7452f844b082e1074148834710fe29742d180be82e3111c15d828b06160baa0aecc0b18121a6432d8a2e823b295c37885c880e72944039802509ee0fa44bf847b088901ce528802517be207c6748e0909ee1b8c6ee807312fe209c08e815d1426198c308415d837e32a40578b3d115a2b7c6bb8d8b04ce16f46588cbf198e28f46bf88c115161c2c1258e590dce15e44038441166e204c21e83a90822111c5fa8c771496247437e8a0106be193c5728dd31bce06647308863186e1f7463285b8823b00944bf84f7149a284c331861080e7009421c8e59004a38243718ddd17be06fc65480af167a22b42bc881f1aee201c6748adf088204742de8cb109ee111c49a89b500e632fc6638a3d1afe2d5c4088813087a283c7368bf50dce31dc52586fd18ca2ce431586a515522a2c385824b150620cc4bf88270052362c57285b91ba61f5c0cc8e61118e2402039c08f0d22002403985e50fce070c0f488e50eaa1c1c28389dd13c61534525411d936a009449a84f7149a023c0398171088901ce28186ad0a8500ae015864a80db396453587d5049606645418e611066231c25a405597ea083201fc17102d21b82013c5b306e100960f68027004a0ea422f881f0576088c147844702e605d44a68bbf104e0154269803f037a2e94188838306fe268c45e83ed07e20e2a02ac1ed004e0094111817302ea0ea45df8a4d007f2944223828f129a0ea42078827007e05d40b982bb08be086c25e8967114a01b41f68778807f2dd4308402583da00945298027076211fc198833312ce00fc351881f05760a3c22389d115ba1c6c22b830d06fe29d201fc1ed004a294c01383b108fe0cc4199896714a202cc5258a4d0d220a3c22389af14f61abc4da89d1026a14445df8633007e00b429b8a790a660f044ba88cb12a60cf41514025804a29340f68a5100aa246c1d8807280ab29440128a4d004e07b452589af026a0aec3578b09051e215c3958a11122a1cbc3f6882f02ba0c5c19b8055006e0a62039c8570fda057441740558d22259c4da8953088e0a3c4d786af071e0a340988633062a08a401f825b063e0cf45614025903e07b40138055023a29444778857051e0aec55c83b10bb6292c21d8b75144626fc4bb890f138a270c1758051061a18541b2807900e612dc1d98133059600941ed8237047a08a420d82530c79047640f805503da009c15d8447023a0efc405863f11aa294442b8b0e823b245401381ed135e04d415d8a4b088e1abc320828f07ca0e3c4da80550bb62944507859f023a053e16382b3056904761948643067a12dc08e4055903e07b402a80b701720ecc528802714960aec1478447135e26d41c783e50d5e04c4319800103420f5c1df880b05ee053c31f837f122a1a442a3841512a20f3414c841713460d0c2308ad8834324546548bdf167a32c40f6802714961bf402a8c1f18ee31943798bf9037e02bc4568adf1aee35fc5ab86e70c9e1a945548a8b016e02e41d989af026218cc3fb844f102204d415d84470d5e0a3c1f2838f136a02ec52888571c1239642cf83d3034e25944b4828d12d60684194833d0c7e12dc46a8a2b14f209d41a284e70f3e1ea414c84ff09b1069e5288a0f1cda27bc18d89528343000c32083bf1005015640f81ed00aa292c12881a1197e1cac21d8228834307b40138a4b04a2069c528822900aa0ec448d847b0bb21d1c34e828f05762ae40d082af03da09440d38a51045201541d8891b08f617643a3832d062e20b2157c3b300e6021c497821d059e29841ed81af0bd2185425b84310b95069e0f6843b00ab207c02a41a18d560d74114405580aa07b40138a4b04a22e8c528885705760a3c22389af0d5e0e3c4da81350c8206841678cbf0d220f5c3fe82ae834304c415d8967062a1c6c023875b0342069c53c836512ed0b3e5ef81bf195202bc59e88ad0af207b40138a4b0dfa32c463b825118ca1bcc2df8bf7094a35dc22085bd16722c646bf8b5710222e8c09a8641088e0a3c15d86e717ea01ac0438333043a2984143885b18161dcc32980051726301a143ce591c1237741e98813087a1a546bb8e6d0d4a2aa4545870b0496209c5418ae51d1a374c4d8405583da009c52582511746294400082c3050e015439582290d8e207c1eb405587de207c3638ca917be06fc0578b3d115a07b40138a4b0dfa32c463b825118ca1bcc2df8bf70af212942de8cbf16722c64227828705862e8c5288857141e2fd47048e6d1cb235dc1678447135e35fc349868715ce0e3c09a8b57102217f41e9864110b61a9402a8a8b063624541c789550a5a0a341cc8b1504c90fbe0f682c3004e0a1c2a943d78d22283c22389af07ca26d409a85111612) (ReplayFast.packedGroup 6 0x184450888d3011e1f9c4f189dd088a0db447686810dda173c3d686270a9e167406340d7942220c4417882d060e26d41e682d3011d031e45788aa804f015424a84970426215c05d80b9016e24544188611004e0c5414282991449009e19c8131088a009c0d64055949601542f3873f0f32210202ec13305a22f8202bca6b112d015652880250c2220c4525881f1aee2f7c0df8ca9015e2fd4632815f115a33a456f87f700523a5412b8e09122a32c45088e6d1cb2215c4ff8055091e0ee41dd82610c6608bc114823d046e0d744c78337088a02043478681026a015c1cc83950b6e3774371855f0cb21c9c2418bf905ba371c43887b703e5015e02580f300ae06bc0fa8a77079a26d429d405590ae00943088a4b103e35dc5ef81bf195202bc5fa8c6502be22b46748adf0fee00a474a82571c1224546588a11009639b472c8055006e124413080c702d6059c4c784bd0c660cdc02c8ddd1b8e08bc22288910dc608f411b868107320e542af85b716ee196402e40c7804a015401b8257045218cc19c8445011d01762418bf905b90156012805506ba017425386111062095c508804b07320e5c1ca87e70bc202ec2228081045e1a3c09a823d046e2f84092891f14ba117420b8b471221017602a8025122a012c54a818b16b10156012882d105e20c412b8a1104522d5402a805d027e18cc4da828505320b4c047405d804a292c12b8231046e08f442b8b550e8a129c01489150c2227fc4188a1100961a4454a89c9136a2eec0048953079a2d64376821513360bbc53b815514be247c3d988ff026a26da02ac3990fcd00ae52e845d11f500a61d88b20804b209c012808b14a100965288055149a00a40638a5307562ab401281a10bce017452983ab081e12dc52586ab0f3229342f3825100fe17c446984bb1062149c01589b5009a244c415867b039e250c4a280d6834300a45298055149a00940d084f71d2906f64a189450c91035e04488aa80ab209c02a8a510115015652580550f721aa439d873d08890156012802914a613dc74a8055197a06845284055903e1b9c6c58d7719522f7c0df80af167a22b452586fd18ee31943798cb10b7e2fdc1338ce917f22304404802914a6009470481a7100e203459b84f71d2a01546e98ddd01ad06860d080c70052294c26783ab155a207c3738d8b1aee32a45ef81bf015e2cf44568a4b0dfa31dc63286f3196216fc5fb826719d22fe44608809004a38242798bf5034e201c4068b371cb237743de843d0dc60d04385824b05f239840cc8de71ba62b944028c0b18121dec3788ba1022e045431c815b041106866e38ddd1cb200a4704881f0dce35dc5ef81bf1952069c0578b3d115a201c6c5880d14961bf463b8c650de632c42df8bf704ce2cdc6748bf9118220243de843d1ba2379c3f9824b05f239840cc83d281af39643de8de7087a1fcc12582f91cc206641e940c7904e29440458a51103e1b9c6bb8bdf037e32a40d380af167a22b44038d8b101a292c37e8c7718ca1bcc65885bf17ee099c59b8bf5004a00a452984f71d2a382427684f31cda396437180d70dc6207c3738d7717be06fc65481a7015e2cf445688071b16203452586fd18ee31943798cb10b7e2fdc1338b3717ea00940148a5309ee3a547048e6d1cb2031c6748bf91182202440a843d1bba2bd43858dd304962b94541880510661dec03940d7949a32fc2de8b39163223044048815087a377457a870b1ba6092c5728a8310b620cc6058c090de2152408a88a3187101ce37882f4805300a40458a50805329444138a4b00e6035c012802910861b0c2f388d3018e20c4417882d0e8a12e425d8a4d0a8a23b4128878d044e00ac0d08a97091612544e38915105506860d0891b074213ac3078089098626cc4a781db03c212cc08b812d08b10686421849d0dde278c4ee826281af245406b411d9246111206bca4b103e01cc3718bdf19d2209c70480291d2a035c03980251062048c37e881f00d21b8c3738d7717be06fc65481a7015e2cf4456880719d22b7c22088271b16099c59b8e090052104474a8bf5196231dc72c848b092a13cc27680bf1b8e2cb440a843d023a26d4418899b0d5e1bb450788d310ae1a440048611011e1eec22286d113ba19a409a86cd07ba0f8c384829107d60fcc3d98b051346112c52f84ff06261da432b86dc823b293465f80df0b7a331c6168a3d0de223041af8dd10c9e37745358ae51bce1f4c1258c3a81af277c37381bf195202bc59e88ad15be35dc6c58267149a16f46588cbf198e28f44608809034e201c2208b370822396459c862b15ca374c535824b095e37746f340bf923a0a3c53d839f07d6102c1f989a3061a07d425b83190ff501a62298123149500a60398029122a26d450788570bce20bc41687450a8a27644ee84b911da292c3c6821e8053207c6bb8bdf037e32a40d380af167a22b44038ce915be110401280731cda3a545fa86e71962382441380d7005202fc6c58cbf092a1b8c2de8267198e2cdc51e88c1101206f46e38069149500a652580d700e6009472c8e09103e1b9c5ef81bf195202bc59e88ad0af235dc4038ce915be11044138d8b04ce2cdc05f85bd196232fc6638a3d118220243718815087a26d448a8a0f1cda3a545fa8c770dfa1abc10a802906be193c5728dd314d6092c5418c650fae))) (q (ReplayFast.packedGroup 6 0x3964028830301ca0c4418780570c2a007c09985cd05962b4c5288ddd01fa083c12f810a80db0ae403640659cb238243738bdf037e32a4057802711c2069c6748adf094a28746c5809d00ca207c6bb8267166e377452685bd197e2fd4632815f1962331c51e8d7f11822a2c3de843d14a20e541cb83991d2a009412e8e6d01ae207c6748bf518ca057c6588cc7147a2304525882d1c1239645ef801d004200141e98ad30e16092c2b88de71ba62b943e48a390c56178429487c3088a0db460586990bfe155a06bc7c90dc628e45aa870b0a4a092c11e8237150616dc41985711d1a379c3f48dd30b122b94240862b023e1f0c2458c090de23052032c83117be06fc65480af004e23840d38ce915be129450e8d8b149a16f465f8bf518ca057c6588cc7147a1dc454c8a4b013a382474a86e7004a012c7368e5900a20c0c072831100ca0094526825d00960a3c02b80dd16d101966e38b2d00ca007c5698a511bba207c371870b1182035a036c0f50a3901963738d8b17be06fc65480af11c233a456f8a4d0b7a32fc5fa815f1962331c51e8771165a0c440d384a5143a2a64704802504ba012c72c84b70c9a0f4c04280df103e1f0c40a83b7118218ac21e810900ca37445728a8700da08f45fd40dd88a62eea02bc31119d229342de8cbf19522fd40af8cb1198e28f4373802504ba012c5ef84b70ad6193417b8a9d01be02ec3e183bf047a08dc46b862b17f6360414388d30d2d01465ef81bf195202bc01388e1034e33a456f84a5149a32fc632809d1c123a54012825d1cda3964235845d103e014400d801f026607742e68ad314a2377407e40519b162f7c0df8ca9015e009c4708ce915be29342de8cbf17ea31940af8cb1198e28f43b8809d103e35dc6bf88c11516069c2528a1d1532382474a802504ba012c7368057051e362c5ef81bf195202bc01388e119d22b7c52685bd197e2fd4632815f1962331c51e8771013a292c4da881f1aee35fc4608a8b004a117423581a7094a287454c8e091d2a09740258e6d1cb229446ee86e30e16092c0288025004e29445078d8b17be06fc65480af11c233a456f8a4d0b7a32fc5fa815f1962331c51e87711aee35fc4608a8b034e129450e8a99013a382448a8e9504ba012c736830b01ba0c1c6e983cd15ca252c4aa862b0d260a7c2fe87c280a319343e1862b15ca374c6f385711d023a0c20e8bbb031a114c132805107060dfc1ab809917fd015e6e38dd100ae19345ef81bf195202bc01388e1034e33a456f84a5143a362c52685bd197e2fd4632815f1962331c51e8771153239643e1862b1032382404e881f1aee35fc4608a8b1ba22b943ea87f304963a5408686e314a104367368a8303322a4c5318ddd0fa503f650e8d8b0b7a32a45fa815f1962331c51e8771153235dc6bf88c115161ef421e8825036608f4371870b04962a0c2b88e8d1bce1fa46e9858915ca1204315811f0f86131c50240579cb200740108ad314a23774371805681bb396400e802115a637741e98056813b00940b68c65004a118c22382bb013a2944417882d0a8a2b745ba409d9c122f7c0df8ca9015e009c47081a717ea057c6588bdd094a287465f8cc7004a118c22382bb149a09742de804b1cda362c72c8ce915ba28f43b88a99013a0e641cb839514a2377440f8b751aee23046bf8a8b0f7a10f407e828f16d2009c5268025122a027440f8a5110ae111c23182bb15ba10945ba8a0f072e0e6412e804b051e04341478447057600840b880dd144603ac5aa843907c904363e48a3910e22d543c5879d0ede10e4277823701b229845a383e5023204942c940fd9c1239646e387c90dc637445aa878b0e16379c2778237049606642db8b48813b111c23182bb149a0974025857301ca03f4099809d16d20f9c5f082cd010e10e4519808081fb097402584b70ad6148405b80b90426020207ac63315dd035e6e88896818f19842f480f4804f009c3088b7514a1025e098809717c102060b683b3025d015647d80e50ded009e0128055092a009c113821714a201742f3825701020e643f340818096218425b80d6804f294402a80250096009c0638155041e0314525815506ba01541078025092a13dc48a8857004e184406386e71b162f7c0df8ca9015e2fd4632815f19d21fdc40688ad15be207c6bb8267166e37741ca83991c1213b42798e95196228447368e590102371c371808f17a21c8c596870b088a220c12586810ae2157c6f386591ba2120c08640c580b629b42d7408180ba12dc308883104ae245402587e70bc2020409a8be103660e74093844d11ba29745a380c501f90556012805509ee24545258857004e184406386e71b162f7c0df8ca9015e2fd4632815f19d21fdc40688ad15be207c6bb8267166e37743dd882d072a0e6470484ed09e63a545088e6d1cb2149411b85b702aa0f4c3bd87d10d1228f446088090e16092c2b88de71ba2371c438808f0f3a0db404081350bd10556416861110ae245424a8a11011e2f44222836d01021a3c09a8be115c626d44a840c7873228e2013c055004a125412b804b004e2184063820f00ba12dc06b40c7804a009c02a8a4b0a4a0efc12b804b01e602242bb886110ae125448a8a11106220b406385e1117211141b6872516121a3c1e68135074a26d44968be0818f13dc48a87bb105a) (q (ReplayFast.packedGroup 6 0x362c72c8bdf037e32a40d380af103e35dc6328aa102be20344568adf04ce2cdc41f86e3072228e45aa822f02ce05ac11e82370b6e037449b8b2d1b8e12f40328bc515fa02240358519197a035a032ca53097a07cc57e405d9cb2205421e815f1962331c51e88c11cda2bd43858dd304962b94541862b106601cc3e14051906200940138a530102207c525879900962c6c2f38065042e13b4279882f105a0144188811300820444181883d08ba238c31285a3036202642c68a4c80a3012c12b8a5300fe21844da8a4b0d721e64014881f1636179c41f88d307220144145831f05960b6413b8a4c80a301744768a4b009612dc02888b700aa1174036891b0dda23745f880cb13360d4c49c406d94960f945f08453026a04c45e086d5066e031a032c025004e294c025808104ae01fc430882f0d721e646ee80291d2a207c6bb8b1b0dce179c7048bf51cda362c72c8bdf037e32a40d380af18ca057c4568807101a01945bb83110de2044c020830309061a2441e8bf711c6099c3128b370dc613ac2ce85c11106237449b8a2b18550196012804b04ae020403f886115a61b9c6c5802714a6207c6bb8bdf037e32a40d380af17ea31940af88ad100e203465886b90f3203cc6ee80291d2a022458d8e091cda3964417882d0dc60194099809d04ce2cdc49b8b2d1b8e0a3c036891b012e02d44da8214816b2da41ed821105a101b6099847f07be0d2c05a4065907e179c52983910dc62b4c35c87991bba00a474a881f1aee1b9c7048e6d1b16396425b805514ee26d41e680fd096e29dc1e689b5063e0a2c002805111a6042c48d806511ba0d140368c01178a29e41e0829d1101042e05983df07ca20a43ba813508a60a745ae40fd9b8e15ec49b8b2d04ce14c45ee40c794f22e1202ec13300ba0b441ed891b042902766548bf502be32c45ee8a651565025e099828f08d6117446e83db08360b4411e823716060c62014c4f700510206373802714a6009412b8ce91c12012c5fa8d8b17be06fc65480af18ca057c45687f715be203404b877b0fa2218406385210d1202dc05c8131042628f44078081103e17bc3b88a991d2a0af204bc8310dce362c5ef81bf195202bc6748bf518ca057c3fb880d115a2b7c04b8b7719621bc42418bf90ee22a641888003004a27f453b881f1d2a26d46c58ce917be06fc65480af17ea31940af88ad15be32c42418bf90ee235dc6bf88c115160f345258e09004e39b472c8ddd15ea374c572882d0c9e20bc50d86910d5e1cbc169891112e616cc15288aa812f20c43738d8b17be06fc65480af19d22fd4632815f0fee20344568adf004e294c04e881f1aee099c59b84f71d2a2b4c7048e6d1cb2025c07a88c11afe2a2c6ee87bd087a1b8c61f4097804a095c025802714a6027404b80f301121b9c6c58bdf037e32a40578ce917ea31940af87f7101a22b456f881f1aee099c59b84f71d2a13cc2768ad31c1239b472c84b7063e0f4c028830314ee001422e83cd1bba204c21e88250a9212041c387e91d1a2a0c125870b1012230441f80d7197e32f450d85bd039207142e18a3d13b628143444097809602dc05c8213101e017445b8051012d027656986e71b162f7c0df8ca9015e33a45fa8c6502be1fdc40688ad15be0094704802714a600a474a8ddd103e037407a809d106103d6654815f19622f7c19f8b770cfa04cc5fc8a3d0906331c34c8cbf0d2226d450d85110f36054205ac0b5035d03766bb8d8b0ee22a644608d7f028d035e0af8cb117be331c51e8455184e2e7a04ec31f004a009c5298257009622dc02880e5012e062c1144097816e02e4319898f101e025c061406d863e01444d2406581ca23744e14051896e0c7c0758a76804f01442f38915004a009c526825d009601fc5288a0f10ae1d1446987e7169e20b4418882f11da03cc4308545011213a441189dd1042111403288fb14ee26d45f883cd0d06170c4aa88ab10de0b843c9820a80cb245452684b70b9a0b2c11e823717f620bc416855c80a32f7c0df8ca9015e009c47081a719d22b7c2528a1d013a3a543738a4d0b7a32fc5fa8e6d1b1639647048c65103e057c6bb8cb104ce331c59b8a3d118235fc54580511b8e37445288ddd0dc61ef46f3870b087a0f240cc8a830ae22a4c7408e8314c625b44b587d30d32303c5724051804a027440f8c651c122f7c0df8ca9015e009c47081a719d22b7c2528a4d1d2a097465f804b1cda39640288399072e29446ee8831141e215c032801b003e04cc0ee85cd07ce2b4c07e808908ba0c3c02b40659cb238243738bdf037e32a4057802711c2069c6748adf094a28746c5802500ca02740b7881f1aee099c59b8a4d0b7a32fc5fa8c6502be32c46638a3d1afe230454580511bba294442b8a0f10620e6474a804b1cda1f2437185e10e161114125806d0e16092c632815f1962331c51e88c11cb22f7c00e8021000a2b4c2b88de71ba62b9431587c318161a642ff86010aad01b6036800316ee0c4437884830c9e2b946e98de70ae23a04741896d0a5a062c5a3406d949a09740c2826480af2d1c3924051804a01940b38027149a012c0368d8b17be06fc65480af004e23846748adf004a0194525809d103e35dc1338a4d0b7a32fc5fa8c6502be32c46638a3d1afe230454586e7034e129450e8b371c123a5412e804b1cda) (ReplayFast.packedGroup 6 0x3a24108423196162fda114caed106607cc24083870bea0832113c70b03e6092c2408a83043f08341c3416d89ee05b2109c1ab037621520f2ce8f03c9084674786d2841f3a3423a420d9d1a0792101ce610fb907f674a8aca83e73a542a441ed9d2a1baa0f4ce950fd5077659b87bc83b315ec3de41c9966e204a0e1cb37102906de5688628835f2aa46e9417182e22d4207ac97b01e9069e2eb839283472c9452941a194ca0d6a0cbc023036d063e0b8827a80a3117c028418d941e16ea0b0cc4914a5056e0b0815a830b266c3a7416f8e720d8a0b6ca4d04a2133c4528127006e259c2cc80410286068a0aac9b90011054646c89950e950316062824a828f11a40a2898f031d04f63998a4e8227179c021808b11a61c0c25d81130af904be416882f0f72179c3224127866601aa092c73b0bbd048e52587990efa186c0fe40b588b60cac05a411d8f42234c08741198bc62bc2088ca4b133227ec087c5a107f20b2427c410d80322a5a085c967044503f62e7821c81eb0b8c43d40d994961e8406c40f3852e2faa06ec54b10b9036635d88f881970f344d140c587a61c2a05fc5a1155d025e23c8cc68127112c049403f807e140a049c7cf10f901ce2ca853880d31ff447b40678df222c202eca650d8901464da8a9e808b0f0c1e28967008318cc445403d877e1e642cc4025804a209a003c5b7000e2232013c7410d010096012808b14a10096013802514a2011452983ab081e01041cc8395072e28e4418805114a604ac02584690ada133c276803d096e0c844fa403d9346027414a805d016a02640ec8087007901760258469012e18544fa4051997a39647048027004a29443718ddd0dce362c5ef81bf1952069c469804514a60eac20780410976179c674881f1aee2a8440680af18ca024c4568adf04ce2cdc409843d106217842f28397149600a474a805d118235fc545870b04960be42e08e610332379c6e88dc700a213b403480bf0245010612b812b14a60eac2348301052e18cc4cf857700e60104088810f062202d45c2805916f61e2427684c480ab29340a2824f099e0182022ca51004a022c02588d31096009c234812b04ae01541d68633008a33a45a7893d10620c0443080e507ee2e32022c02700aa0ea474a80250116246c0658ddd17ea1b8c469884b1c122f7c0df8ca9015e319404988ad0dce10446c58e590fee2b7c40680c516ee1bc440f8067090635dc6bf877111822044545870b008a092c25d84af0bca20b46f38997188e374a062c02700aa2adc48d80cb004a04ac469884b08d2031400f8023026603641cb84bb0bca20c44168997149a04f45c583d50992268c06b874281b3009c012805507fa0c0206bc23711990156012808b04ae009c02588d3109611a406b8ce9183e15645a785771062218402a840e81af032c01380250256022c6ee804b17ea1b8c469884b1c122f7c0df8ca9015e319404988ad0dce11a42088d8b1cb21fdc56f880d01ae2ddc3788311103e019c241809d1aee35fc3b888c10c662044545870b0496011425d85e50bc220c441683a1060a265c526864f028a2b946e98de7095e3a540b6803b0806138a06bc027004a04ac062840e808b006c02240c5909611a406285e50bc220c44168b61187a2a5a065c025004e0eac207812b009611a40658311013a18cc01e83110006292c025884b08d20cdc337811d142601141cc8831088a184418286810535032e01280271496022c1d5840f04ae04ac23480c50bca02ec2f083a100e60e541cb8831105a11145b0836d152e032c09a8554807b263c01e40458032011441840cb87562f84522840908160c62062c08b04ae234c25d883100e61ba431940b5881211340cb403d8a3a00f204ec29705720c1201dc51d0075025e29a831e810318e4203831e80e7012c180886116a50146095825700a22efa013c02701162942036c61114cd019e6548c65012632c42418ca916ee2fe2013c02714a101967408e830cf22b4c20e810f093101766548bf502be32c46638bdf01ae28f422a800502ca1bc43e14051817205ac1144027804e01441cc85e70971009e4188a4b00a20e6451c8025009601cc0628025004e294c41f805107320e442f08445067201942768029103e31940368dc7147201cc292816b097a1b9c6c58bdf037e32a40d38ce91aee2a8440680af17ea057c4568adf04ce2cdc3718e9504ae37741ca83971c12017440488c101ea019c60486f101b20c7c0f9898f101e09fa02ece59102610f47368ca90e16092c54188330a9212041c387e91d1a19e456985b70406043c0ca827100ba076c65e40739cb2382437180511bba1b9c6c58bdf037e32a40d38ce9004e294c1cc80250052019440f8d77154220340578bf518ca057c4568adf04ce2cdc409843d107e0e442f0882d06da11142768e95072a0e5c73683bf046e16dc412854909020e1c3f48e8d1506092c3858809118203d40338c0b0ef61bc42ff831f000a155c34c406d8dce362c5ef81bf1952069c6748d77154220342bd8025004e294c0148e9500a237741ca83971c122fd47368e59015e057c4568adf04ce2cb43de8af5087a374446080670ef60f4c378870b15a627e2033cca902be32c4241868917f228f4033820280cb00940138a5300523a5412b8ce90dce01446ee8395072e0e647048bf51cda)))) (q (q (ReplayFast.packedGroup 6 0x22fa015ca4d14a21c742638053104e362c6bb8ce917be06fc4d687f515be099c37383cb101a31945258185107e001c05b8ddd17ea1e8c72c86fd00d61e8403e828f1c1213b427984b9170223b44188583044e22fc60c84831812281408a844d0056136a05cc3310666263c1a2804b051e217453c883105d228cc25b81370979025e04b8a3c80cb220c032889f0f6e0872053c85d01ba031a03cca510e3a014c4138d8b1aee33a45ef81bf135a1fd456f82670dce0f2c4068c65016e37745fa8a4b0f4639640358e0909da13cc65f8a4d00fa00643bd81f1010a018c04b8a3d03be01e445f80a7044e042445140b794a2022a035ca51105e20b440d4053949a001c528871d016e014c2c2816700fa05ac25e81a300d502de5268a510e3a001c03e8053016e02e40d1880f027d0186412824b00c1014e5268a5100fa001c05f858502d6292c4168515088a24ec19b805280570e0c1bf8a2317f600aa05fca4b14a201f405d80b9016e001c029c82f105a1cdc479871d101e0a3c42b8a0f122a1e844da85150d5e08542228053073a05bc23e81350112190412980738b3e053c19440619506010e0f9820d070e1202017c261159239b4619841104e9001e40f8ce917be06fc59e87f515be35dc52586fd18ee31943798c1912422944526871d0f4609a400386e71c12377448b8919127609245fa83cb088239643d086af197e25cc413882f07f20b246c58a3b0b8e22fc0e48c23030a0e445c0843d0e1623b4125858304c6089c0cc8e6d1bce133c4a18945035e22ac57280890d9e026c36f4007949a0924128807d14960a3c52887a10d5e26d44c586ed042a266c418882d017e092403e8a510e3a292c35788271c1235dc6748bdf037e2cf43fa8adf1b16099c37389b5105a20c43d1821504d20f2c220828f1cb21e8437e8c77149a0e0c1bf80070176178449d866b1bba319432086f3183222fc03083ab1cda089c34a8311008629841738587005e021c40740619bba0ce44188bf5051e29345de80610622010c53082e70b0e00bc04384bd09ea0c5447a87ab0b15018670486e7051e396403083d31cda08a2003c24900fa294438e8a4b0d5e209c7048d7719d22f7c0df8b3d0fea2b7c6c582670dce26d4418898b13361e8c10a8269079611041478e590f421bf463b8a4d04ee0e6447688e518ca1bcc60c88bf000e35dc52586af104e362c5ef8b3d19d21bf463b807d149a29443d18269136a262c10a88d504ee31943798c19117e23b41bf83830e3a38240df87f515be099c373883113360f2c220828f1cb21e842ca80730c4e29e42c18a2b062237741138e6d07562ef40304007888a0ce433586411bba001c1d583b91cda18cc58b8226800f0dfc1c186e7051e39645268bbd14f6001c1138e6d11920fcc5d78060817f243c2d088d3107e02fc30f80bb117224ec33588c50c82139c1058465142a280c04480fc84ef294425c424994a2022a030ca4d099e0fd4516863910d20924030426994a220bc416881a84cb26d44818c1284532f7c0df8b3d07961fd456f8d770882362c13381c9087a31dc65f8a4d1846089c3858e811d0619e434a824b083a281438f826504c5089e61181dd087a20943718226821f08a4087426583321b3c6f38ae5035d0986576883303da120408f820d14b20792087ce5904c503765e98399118501f65258a5100fa08fc523844480fb2944525883f030a234c3d086af00fa246413b8973021e27cc2b287510db501f61308a4d04a2294438e80dd104e292c40f87a31cb220fc0c288d30f421abc37e8bf5136a16846748bdf105e1bb410a8831105a206c63289ad050e099405d893b0d1a142c3a688e7085a13e43f8833f0ce609a453c842705ce19ec25b805500fa167c24383e484cb371c37188d3107e38246c586e717be06fc1e5880d1aee1fd456f8267165a279421e85a10e8a230c476809305f62ccc2418c19117e2b14535824b04c606646ee8de6841724a436e40dd94a2292c06e823f148e111206ece0914961e8c72c8a51107e061446986e30f4216846e38ce917be06fc52680dd1232245448b893b0c4e082c42f88c31aee23ac4768d8b0bee377437389ad0fea0f2c56f880d04ce2d6c596843d0e16092c41c81f3085e0e1c1068a830ada39b206ec2611c12294441f8a4b030a1e8c46986e30d5e1bf44da85a11b8e33a45ef898b133a264c41386e718ca037452586af136a262c63288270dce362c4ce8d771326098470487a31cb2061452886e30dfa2fd46e38ce917be06fc50a8a0f14062ccc62087f507962b7c4068267165a279421e8483183222fc5628a6b049609940cc8ddd1bcd03764d680dd050e0a346058c090cba196c329809311da230c2ff88c50db90a3672c8d8b037e0f2c4068d770fea2b7c1338b2d13ca10f45fa8483183222fc5628a6b049609940cc8ddd1bcd0a1e46987a10d5e153c32080730cd611120e3c4f909ce1a8206ec87913d6245427482ad0e6e071c06e427b8cee2b1a13bcb010721098e5648c3303e6098c24042659cb2099213ac1ed041a2342138c98b105e1702132cac9186607cc2178263870e08340f284111cda22d2130c08b14a1097e33d8acf080904e6398813884a729341278b4483a7292c4cc86af03a504f61b582c5027908f614a812882a327dc0a842379496232c33a83288423) (q (ReplayFast.packedGroup 6 0x292a03bc83f0afd018e0a2811514a6053c062807709da13cc1478a4d070a018c1bb81ef03ce136c48f813b0411031605f809514a604541c28145149a2944525828f0d5e26d440f814b023a23bc416882f10622b4c6748c7718ca0dd437e875715fe1dfc56f8d77104e362c13386e71cb201c46ee815108a6085435f82710bda28ec2d888c308ca174459680c5037a39b2062ce0918ee31941ba8a4b0dfa1d5c57f877f15be35dc13383cb0882077421e882503e612041c3820d018a2a0a0a8c63f17aa203a08eca53017e04541c2828f012a05145268a5114961abc40f814b19d231dc63283750dfa1d5c57f877f15be0f2c6bb84410dce39647048bf5179604746ee8ad31242209c6c588bf044e39b426783ab0c72146c5f087a108a604d45218831107a271c25b414f828a2934493414b8d6220c20a2ca4b14a208fc523844482770e541d341159496294408a89fb0d5e2664087411594a2022c09d8095022a33a45fa811c8233137c08c413b9bba294408a8dc7017e025472c8ce9104e362c373808b0dc638245fa8b2b15c202e41e5877f101a2b7c5ad8c1d087a1c2c12582630332379c56288bf103e35da08eccbf149a01cc60b4115822a292a030ce0913ca29ac03041118202044208aca5102290466088831e822b08fc52384448227379c6e38e0903b21fcc021819907a5018621e8060822300cc1888a8e817f292c05f8a4d1739043e41f811c817f0614528809502aa1abc41f8a5309ee286c34889b5017e02b4286825b17861c1420287090abe16b438a88e50aca232c44785c50eed036659780a2816f294c27b823b016e2dc2065cb29165d02fe3d98550816f310c115407395c231dc5258c650dfa2cbc50f405f94d62fbc3f9400b801629445238a4b047e1112005ca51000e293438e84f70016032c53e83b1035204c402f8a4d0196294438e80070762111c53d8a7d026604c40d484f7031a292c1fd89c90f42147c32089b5122a02dc03f85e70e42052c0ba8be900e502de00384f714a206345268a4b0f4209440b6822f00e602ec0a5405f8aea17bc19881750e35002e0038a510e3a29342d088d3107e053c12889c90576292c08787a1088e0ec4005807f03fe179c3288703022629e425d805f12ee301c18f83f90266071a005c151000e294438e84f7149a20fc08788d3149615b47368ddd17be31dc05f88e100162cf463286f30dfa187425289c90f42044472c83b1088e1b9c70482510dc616846e38ce91832113c5ad843d016e02ec11781a9022a071a05bcddd030a38244698a510dc61684053885f0c4e23ac4768d770b06362c05b40cb94a21c7400384f714960fec4e487a10a3e26d408c80d904f622a4388871514f204ec2da80cb09f6111451d85e70e66292c528874510a611f417981448197001c27b85b512060aec0938a5101ba2b54251847f0d162ef4198896700822dcc2cc876701ae1a4c515841311ee108c065413b94a2283c42b851513d204ec47440b79842209445f870b158a02da0a8ca510b4227ac544810f09ce04520a7ca510115052e00382bb067a166c25b8aea828f1dac3be835d008105165288903020e074a09dc739088904de25e8b8e82331e940a840b79bce092c0cc80b6822f001c1478c24822b292c35787a1000e0fe44bb410f94960a1a084c93312561b6207ec9c9112903e653285a5062d03761e183c508760102005c0bf0015031e586800a817f07ac57f40b997e62bfa05bcac9116a205a053c8d3107e230a051cb0b012f305c5f1845481272f945838164810312dc5a3407d936a05e203ccbb11bcd010e125804280ab23b421a4007800e00943d18a4a800f001c3e3800700aa1cc4399844480ab294438e805500f20a3c0038a4b0d721e5c256807f0bce19445c087cd0972022c2a7854b105a0e6403e891910e901f641f825b0d7229342f3844502320cdc23e80890c6a267c07c804d136a011c08a81170cf6203c1948bbd000a052c1c7809b098e082203cc00714961ae43cb84ad14a201fc2f385a10ca2234c41f8b810972022c0c2854f0a9620b43a282a9073223b404989ab0dda264c48c85c1023211f40448635133e013433d8715045a258c194406b90ea1112032cc29101d01563d18a4a80a7179c2ca885916f9013e446821e808712c4087400794a2001c5238a4b047e1112015c8391592010a003c81f00d601f41478a510e3a014c27684f3149a001c127802b1cda11a4267814500aa0eac5da821b131219bc0a3806501460204027834510620ba2032ca4d096e04ec0e881d48057292c3d186af136a294438e8053000e01f446980790056124c1a280b90bc217942e08215106218fa015c07914a21c7402988271b1635dc6748bdf037e26b43fa8adf04ce1b9c1e5880d18ca20fc00380b71bba2fd452587a31cb21abc4da806b0f4201f41478e0909da13cc526824f197e2ed4015807914a21c7402988271b1635dc6748bdf037e26b43fa8adf04ce1b9c1e5880d18ca292c0c2883f11a6001c05b8ddd17ea1e8c72c86af0dfa26d403587a11c1213b42798a4d049e246c1dd83b90c6620b405388b9127619ac346864112a2019411388bf1832120c6058c090bfe194c46286dd142a0572015c5230f5600ac05d85e10bca170410a88b9088a29ec1c780650cd61a342cf8511044e190436f86c1012e) (ReplayFast.packedGroup 6 0x3c44f787fd0081000602a84f700a2049c01e8055004a241415d81b100a2283c5258001006e0a0c13f829913de26d447b868d1276051c0a080030a9e185446981a7026a2724563403d92ce01a4525812712ce00f40128999039501a65258025036624144da8a9f1212283c42b80f1037e292c01281b3136a283c034802514962664349868d026e05040cd844480d301a40a041bf93de254c3fe86930186010602081d1062906ce19c8471008104de525803d026e00920a0c02512be257419488b3004a268449d802512b6256447684ff02821e7c31186270a96158a0a3c02512b623b4388856510a22682028c857028e26d427b885700aa283c15d80510e4a02241288a4b024e241447b82730a8e1a4c5c1800303ae1754247827f12ce266401e8136828f13dc0938025076206fc5b641378a9e051c5d3876680a313dc093813711be24540128909036601440e987f910ae292c238876b065226fc23e844483a7222c51c41b3824e04dc1e680550ffe268c188830b0c2a13dc5258999120a06c43fe87f910ae06cc48481d3008a18c423881d083a7111c21f41d1865a1c3418b413782ea05cc4b38631026d06ce52588cb03a20efc01e81b306ba0aaa0e8c1cb05be0ca20e5ca4b0d5e0b220e3ca5111de176c05341bf94a20e1403d8037057e1f8c14183cd06ce228426c41b1809e002a02ac055149505c60018713063e0e2409a8a4480c720c41e688371345015602a875d0362207c52884cf09ee0ef42538037075e20c4111844700c626040ba8337066611143368171021605243c141b1949a29443088aba82e3013c0d78075163a2bda02ac45f1062009411d804f103e01544bf898100c60cdc0378b23088a06c409a8a510aaa29340b884b3106a179c5ce40d981b2179c67440d99496319406c85db17e906f6389870f0abd06e608089d6803f006400f80210fc106d652884e704d60ca20d7c23b07b20a1459183148293279c0a441a98dfa292a0d1c4531491065e42b8a52830b08ec284417986ba1aac115416f81ee292c316889b133208da0b6c8d3107e292c389877d07121e7c336893b0e8a20bc2b7831709d6165c121862d0f02112a049cc21165a024c58c416b862614020b2c6e71589019e0f18067149905763b58a4b0ace1b6c273866d09aa2b6c18b415191362934033868509cd0476585811c829f25f443b40a1814204cc5f04107949a133c4e340b3921a02cc083414b949600f43be410b833e042a0a2c025076a29444aa84d1115d003e0b9800f002613dc5a54143809e002a09eca1314a104ee6bb86e710ca203209cc9d5062903660af8c770dfa036208ecca916ee2fda08acca9165602bc57088ad18ee292c63286fd165e08c2087c25b0f722a6a050c0a11799009600580248217294441f88d30016009407bc1b50372243206ac00b149a009452883b506522c4c06a40f58bce001c4848127008a05d40b984bd0ed903564a88bfd13a5002e06a80070052002a022c4f70089026e541809a81e32eb452840d58e3a2942039cc7700e5026e10788b5013502fe48187d88137084404d40b982ea02aa04dc387090102564b38a16810f113412340798f7e138412f827880cb0664566807880c713dc085404f94a2013c417882d1035015601b82850745014e01b828504f9013e031804f027a20ba027c063009e0154529821b075629440328071099e18845da822501560c540a187c70442022402980f080cb018c3e38a4c80ab025402a87a314950156525804f051e0254529808700e2018c40f860500aa246c1dd806512ae233a02ac09500c6207c027808717961b0c4da8385051e052c02a879514a2294c062807104a202b45de809b042e20c40a8845304e20fe442c859105920ca40028197063d026e1c28a5300e21a8c418815108a6113413889c116c6014a04ac0871796013c529807100c61b0c27b80470c62292c5288ad50f2a0fec3028095120611144cc8361020e2be442c85911175025615d8385051e111c20c863f096e267452182ec810f018c3e38a4c802f294c038863109ee119c00b85ee808f011c160407394963194608406b907e0c9a027c06314a2013c3cb8138809f292c0318605088a018c02a80bf022a09445288827179601fc529804f099e0cdc39983e11092022434f84fd043a026c0e7851d02022d8202ac5f90bf601aa027ca4b00c61b0c529818500fe013c48d88750762255c41786ed106220b457c844501aa019453783e104aa2944018804710921e3402a86350f820e6407a89f308ed013e04a80870f46018c40f8d771cb202fc65f86e7030a1e5437e8e6d1b8e2f6c7048c7714a21b8c41f805502722fd457080b90efe209c6c580f7101a1ebc3c38ddd16b610f46328073165e1b941338b2d0e16092c541883303e61d14027848081ef1b0c08e408794e6018c3ca86c314a2021c4fd83611332240c27d8677088a086457c85910c15021e08a80630f2a294c27b8a510272015403f81850d861a8c09d87af0f0e043c4f984dd177a029c06282510732239427f856511120d3436d89c1026a087407b8b95010e072c0238967069e0c5209dc0630d861e5408e41398be626141a88731105e293a08ec1390959043e3618977021d045652687c700c503161c6845109da090205fc7b90e521f942fc823f0889018e05f80630f46))) (q (q (ReplayFast.packedGroup 6 0x15c63280431cda251c10381ce81cb244c0728e6d149601340cf813b1bba2d6c6bb8be5012606c40258c7701a21bf4632804281a31b0c5934087810e20fc5284087903e0c2c418808701a20e641c840d18612038c22386b4810f207c2118bd880cb034403280eb01da18bc418406580460e14010881f031e024c0118385103e0a240108831097e270c018845300ca024c1c2807b051203a41b384bd025a30ba032cab100ca246c2298c2e80cb0a240d8808700c903460498385036201ec418881f097e270c01882d70236292c35c88dd123601941b384bd00f603444ea412d9236240c0d1406580f60da41b7834100ca018c0a6812d0489068e0988be082b700840118399173622dc07580e917c204c4513857d1382131c0ad411d836208ec5b5409382c22942021cca906ea02bc4708a510dc637747048a4d0b7a32fc06580510eae0474566804310ce099c049870a82bf382452685bd197e29443718ddd19520dd405788e115be099c596870b0086011456288bf147a219c0af808b17e901ae46a806a833f1b8c52840b3920602ca0aec97902b90646058866480fb06440b4807c833308ec0058bb6809f013c0cc81ec80a7289c02940098012009209ec999034504e600581ae81e3002c09c40b781e20092000c001016d03e650680f8805f05bc01740f7833e03da036c13d00d902e605c802481bb2afc06e41dd80022efa0ecc0010f95075e24f88f083ab002c54641d3800211fa0e8c9950d6d072e1de8001114d071e0008b70837f002c42641b5801621320d9c00b0bad01d60058074835b002c396407780ee29420d3c00b19522c3208ecca9023906763fb8a1c823f20940cc820d009f047c240400b809e002a08fc11f00020e1a04dc001013501b60368a52827b04f452940f5800203d2030c00100c1044e0008112802f000400b40438002010a0ccc00103e505be0008262805700040154151800215b20a4c0010bdd051e00084a082830004359413780022ef2099c0011579048600084a282131bd452940e1800226f2050c0010691027e0008afc813300042f7408f811e294a042c001130d01ce000852e80d300043c24065800211fa031c0010a4501160228a5080af2f644da821480a70c54052864680a30dd43ab88671c1229446ee86e301960192022cddd0dc62b02020c09f1675009e03d823b013e02b4538400981fe04045cc40018002001c0d880531496015c4ce845300a202b411d875d106225cc5ec80090092012c02a84df0aee16bc02d8399063e12dc00180330d6a20f45158291050a235441a80410112001c19b8581098211145268519004e06d2020cc0d131e0ce457c818480130004003805708a606c40298a4b133a20c45ec897312de00fc056823b0012040426f8b6b014229341d58495027a184404c4009800206c40038051015a29440298a4b00ae25cc0348453133a20c45ec896f1cb200fc704823b0eba00245fa8b2b13c231dc003899d104e362c09d845310622f646bb86e714a21b8c6ee81a9195204d409984b7063e319408a86b500662cbc133828f07a220f458581c91b8e3a0446a843d165a1c2c125804112e62944308819d011e1112020ca4d197e16f45d5807309762c6445f8ac51bce06640208a630fa62b9432785e719d1002639685d7035a168c0048001000e06c411d85d700a202b45288a4b00ae25cc0348453133a20c45ec80c5163a09445b580451756076c0f084b7043a04441c08399072e2974044812100c61412004ca4d027a1eec308800913ba02143b18a4d12e625bc4cd84531132226c100871902a20eac2078c30810b021418f80a10756125404c40558476015204cc97d054d02160198311107a1ad446a898280d3001c11d8075148a293409a8611011e06742224057800200fc1aa405581422bec04f4053800200fc4858a4b133226d44c5405181162942022c0010362001c11d803f00ea2c7425b883d006624544da8b6b042a2f62020c8391442080c1068e8903d207f4240403f8d5e292a01ec075163a12dc019883d0702031411d884d035a076c0f080990412117419180868003000427b83b116410006528803d004a02b401e8025009e0ec4050844709ee292c11d8179000229344be8041027a015434889b50a2e1c2438b8111007e29341028691027a0014145826f07ca273420f8952807f0c7c19e803f1585010601e8025009e292c11d83b10002293409e84f7088e028402089cd015a25f40bc805505762f6434889b515861c2419e87170231010601e8025015a00f40128a4b09ee1abc0008a4d12fa150402a403d9496000452680e114a2023c22240378096022404284b711f6015a016c2850d69000652880010eba015427b8a0f149600b4012810b11a6052448289e7006e000401680250eba0524469810b04a213dc52580bb12122e8c1ae88cb0efa180c0b74037876226d435788cb153e0ac42a782390ed6052c08483bf02e627bc53f83cd00a500b60d881c709ee0aec46f823b163a00dc1cc8bab0fc2207c016403783622c740e38b9d0bce2f2c3ae86ff106a063a016c42b17b1000652881c7024e06c427b80510732000411d8b6d17562edc1e18037058609fc3f0400180a20154507885709ee292c0938025120a00041e183c5008a18c44b386330bce1aac238876b0f3200b4534870f028e) (ReplayFast.packedGroup 6 0x22fc611870b04962a0c08f88331d023a0c0278421083e079426f88b5008a2b146e3807b035a0e14546802701d20f1c5bf803103b212240ee402198ee31940658bf515c232a406c80a319d21e642ef873b1081000e52886911436000c00ec00510e624ac01f8b868007209c00381b10042007463b8ca9018e2c346c589b5035202b4525803f18ca0dd40658757161606dc5fb84a5143a000c0d88ca918ee06a463283750eae2c2c0cd81690326001c06c809719d2039c10980728007207c6bb82671c12001c01f80ad000a39b43738e590dc622fc61181c3087a000c09881ad1b8e2b146ee8112800735dc0d88007163a01d425b86e71cb216cc4228a1b0dc60cdc28e800312920e146e3802b15a6220c0438bd0800714747048007047606c40028e6d1cb2015418a8ddd050a1c2c35a824b08a62a0c4c5811f1d023a0c44983cf083e000c59f4021803a31dc4138007036232a458686e71cb21b8c19b8d8b197a14fc67481a904763824632837501961d5c58581b7012e2b340ce8bf70ee2207c6bb88bf1846070c21e80211b8e01ec546851d035206c46548acd1c12001c11d80051cda1b9c72c8d8b1aee22fc61181c3087a00846e381ad070a0a3c3588ddd0e16092c541811f1d022b4c1e78bd7171100866c58d77117e38240028e6d1cb20594030805f1d023a0c125896b083e2a0c59a88330c56013c57281e50f4e22d200ec337000e007429f804b030a02b412b818b02ce143428e84f301f223ec5a3881c803b022c12e804b0286001c58e83370042077c0e28a0b0732207400e851d077604fa00ec04b003a0202010c00704ba012c0a18b1d0b66211450d833716ce147400e803714160e6440e8465168e22840be84b6803b001c0c1818b022206142fc8042801301f42e089b50f8a2944064807705a900161d580eb081e001c062811b01f2001407f810100122a9c0818052800b29440458021000a00d40d8803f000e02b40758a4b0476294441f83ab003a2dac08880870e2e234c02c80a6803b06c400e8005007e001c05680eb149608ec1d5840f14a220fc526805b01d6001c52581110e2e00640108005006a00fc1d5840f14a220fc469882700b2230c1cc865f1061016e18f833d00b6087412d8a1b136a1a445d98bc3039a1b741cc80fa80b3001c304860d0c0e21fc14885dc8043007401f8007015a292c528889b113e227444c88cb011600844698a510362001c01f8005011602b411d8b6b13da000c25d84e70c12178430685570889008641f8a4d143626d434887090e0e096c100804d16f2135a00eca51011606c41d580eb081e0014528804b003a0c7c0038111032a02d4056811b01f203142bb85af072a13140318059104e027200ec007015a08ec41f805b11a62c3c2d74005803a0084002805383620eac075840f131a04c400381b500de147408d80f9019a033c41e881e800b2944145840d052a0adc450801d075603ac2078021131a04d4524844d000e08ec525813d000a00d401f80ad023603e4062883f034a04a44698b0f0712014c5288007047602b400e83ab01d6103c010898d11a620fc58782950516046c07c8129081a0adc4508131006a058c05e81f903b60de410e8a4d06f60df4044817b012202340068a1b104e1d241cc830102ee1d84092823280a724c452e80d3072a290c30686190c261ea4461887d0aca232c17885d3011216b44d98a4c806b06c401f8007015a0eac08d80f901d6292c062823b081e294403d8385051e086c0d680ab163e04d408180e9006a00cc01884bd014a03c41b3805308a611340c88735000a0e2436a808903f2184c2e988ca82070024081810509be113411e8a5c80572944371883f1bba3824610870b049600ac0228ac5117e26446c5411b89e6132c03440f9818a07d40d98ad7036903b612c84f309960d6204ec469013a04ac60640eb8f46292a052c28f070a01ec4e884bd014a26ec5bf405d9062207c1888033107a2354035882d097620bc03f89ed037229340448a1b0d220172074c07b070a034a073c04313da0e6452880a68087010c08e40e583921b8a071ca4d197e1122055c23b03a9021e1cc88ef13d901963488ac280af0474021c8270047294401188d30975008e043881f061620b4417883100ca371c6c580210046024c02b84cf1cda292c0218a7701c603ac14986b508a626d44ab8bc1066e04b45c88315031602aa021c6b9033e04ec6ee8b5b1aee2f940028093036231dc37e89b517b2114c63286bf008601ce3dc8a3f040a03e41944057810e207c41880651b8e362c010802301ca0194528883f010e207c1858831012626d402b8aab01c60bf407582930d6a292c229811b0d722ea4138891b1206075c19b845100e604b40a98335062a0cec4a4846f11aa01ac236815b1185015e4da8ddd010e207c1858d77106201940cf8dc71b162f9404981b10b7a32a41838a7718ee2c3452580e901ce2fd457088ad00ae1ee465f88671682099c596870b197e1bf40cf813b1bba2d6c704824b096209946bb8be5036232a472c816f18ca014202bc81f06160c1c53b804d0dfa1b0c63b819f1b8e362c09d8ddd16b635dc5f2809303621c04068805718ca251c736804281d3207c185883114ee362c0328087060e292c37e86c318ee01344da819f1b8e04ec6ee8b5b1aee2f9404981b101a2)) (q (ReplayFast.packedGroup 6 0x4627b817302ea10ec0ee400993920004002890314a2002416f8011061612dc19e80130f56286c06f4013816e1954525800503621df41df817080230024006800309ee294421886fb086e001448182df1392052c46980c1014202ca007c9c9000226d45288005105a05ac0d58a4b1332232c5a1816d158e23b4336893b014d0036000800309ee294400289030576268c1e68a95149a292c16f883f11a6003400184f7139200143b5877d029603741df817314fe036c0e9400d89ce0034085859d01ea189c136818d0f2100365288001000a240c00182bb13460f3454a8a4d04a20b7c4da83b501aa0cbc00c84648013000c27b82bb08be00240068001105a292c0028b43021626644e489b514a20c4c25b810d02aa05b428081bb046d00364d184030281002e00184f7044500260018a4b09ee0384076845f077a0aec0e381cb0242086c1998a4d0806259c09789a301ae1662003c7f901a9000600588271496000c5288005015a011c3188001000613dc0238631015a0aec0fd876508be03b4070800d001228242868967049a03ca000c00f000e0004526853f10761112007c00309ee003c00484371411003e0d8800309ee29440c689b5008e004400288d301ee292c056823b02f2003c185831116d62934481810f00c9003e00184f7103e011c15d8447005a0252006c003008e02b411d84f7057606c403d838503322c7c04c80270c7607dc221800e801701bc0548013001a000c5288005001612f40388015028e293404487ab09ee0524099897d12361a443af886b01fa019c0df400b94a220fc00288d301ee02a4525800300122e7427b823b149a0dcc1158179021e093412c842b0016000c27b881f0576004c00681fb000a038448f81390d69002e48189b514360192004ca4b0d561e642f388d314a220fc00280a700120744416812300160572003c127000d00460018a5b0109002e4f885648013000c4bb400788ce004400b40059496209c0018a51107e002c01283b10576001427b8029031a1abc003800509ee009421b8a08800f2e740568a4d029e2a6c08780fd009a001c5d9855f01f228a2002c01d1cda06c4654801f139631dc58686ab0dfa1b9c6c58a510dc637746e380251cb2382440f89b51aee04ec5ad843d09ee06340108bf515c222b40118a4d197a1a443dc88670012225438b811115221a545a0882504ce2cb4002824b013631940284023888e0aec0128a51103e2f6400581b116d6179c02e401d89ee272c4da82bb14a220fc0a8818d149a1a440688009009a06f41cc801c8043294441f86ab00f1007e00183b1004a06c403d800b088e26bc1c2828f07ca04c415d82db003e000c05c401f897a2dfc077804080330e644e7400b84760092003c4f102b201a2002ca510dc626a2001ca510006179c0024003800a000c526800700ba015a002c01f19d2002c0018021000e069c4708adf104e362c654800514a200640718801094a28745268e5900ea2c74192881f1aee00aa00ccb2915c1001640f8143003200840018a4d000e33a44da8d77007e03146328023066e02c4037878f04e206fc279845303b607840028dc7070a0a3c26d400580062934010800714a21b8c6ee886519520dd405788e115be11040028e6d163a01d41928b5b02be209c6c54023800e293452886e31bba35dc432814319520dd405788e115be110403a8b1d009208ec0028e6d064a203c09f81370a3a30344138d8b04ce07240af8dc700f60e1425e8b7f007a0a04020401f84ca292a00cc8270286000c5268007003e0974528802f150230bc4188453105a2f6458e8581006200640114031800e2f6425b831f0d6a01740888285017628340bf83390075008e01c8042803f000c0188003149a001c0a18b1d122e24642f5823b003e207c25b8a5100d620c441e8033004500c65408c2f1062114c5268143000e2f6458e823b003e2dac25b803305ca01ac528402380462daa017c003149a00bc00385fb00b900be00385fb00850086010823b000d0086010816114a100860108a3514a100860108d77000e2194674800b0006069c4708adf088200fc5268831136a23c410a87b500ea39642de8ca9035232fc5288ddd0dc60b2c1928e09104e362c5ec826700620c7c0728dc7022210f4596817f0e1631dc632824b00a200ba018c07b051e0b6c5434021807e0422001c00313bd00761ff814080131b0c3dc87088007007400580070476008459181350162001400480030a4a29443f681a1105d00760058007047600845918135016200140048003030e0074279822f14a21fb40d0882e803b26d4003800b003a292c0018021016200240c38bc108a6207c0c4817f0316209c024805501f220c4003830517b229441e68a1b107e0c7408880828043001c01f88270012012400189b50062062c0c48167131e147440f8021101e13cc04f806901b6055c17f402181f2008422982708063001c00e8a4b0012000c4da8031103e01fc5e084530092203c00580550476095c11a84f301f200845e489d101860a2c0c081188063001c0048184804314740168c0c803b1e8c5254009801632a458680c70352209c37380031b161a445288a1b000a00740048e5914962fd457088ad022a129450e80210056207c6bb402b800e02b40028e6d14a21b8c6ee8e09001608ec13380e5087a) (ReplayFast.packedGroup 3 0x3000a00240008b9c800b29440028a4d000e002a002c00514a100260128a51001100060008092801700040364009800228d2003c001011d00160cb8001800200a400140018002000c15d89c9104e002419f8007086e0044085800f13460f340058a4b000a2d0c416810b133226d45288a1b02aa05b405f400b820e0032003c8270002002400d833f000613dc4e48005120626d415d8a510016052c003882700122944000800309ee2724002814b0016292c4cc8903136a286c348814512a6042c4b080030762111c14781c0800f293412880070216045a003c0070651))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880082008000000800020000000001000200440a0000824100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880082008000000800020000000001000200440a0000824100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880082008000000800020000000001000200440a0000824100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 50, 53, 59, 77, 79, 86, 90, 101, 116, 157, 175, 203, 213, 219, 231, 235, 250] 0x4000880082008000000800020000000001000200440a0000824100080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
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
