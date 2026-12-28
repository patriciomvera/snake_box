import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x10e1bd)) (.fork (leaf 0x1b617c2d81b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x720d419815) (leaf 0x114a27)) (.fork (leaf 0x15224444809) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2b45288d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233448851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023f460881)) (.fork (leaf 0x1722644a889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3a472865)) (.fork (leaf 0xea1cc2a835) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbbd702de)) (leaf 0x10f1b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842e851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13625c49883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61d439853) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1da394668c5)) (.fork (leaf 0x1822c4578a9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea3746a855)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xcad8e240)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1742a84d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2b44888d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c6589b)) (.fork (leaf 0x108a0f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc4782f) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21a433865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2402803004003004)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc33837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc357f2fc)) (leaf 0x1ee2e45b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1c61ac33863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x11de34270))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb2d5e2ba)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be35c63897)) (.fork (leaf 0xf61ac2582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3b85f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd259d338)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 9 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xba16c2a84d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3d479873)) (.fork (leaf 0x13623c45883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc35867) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635469893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ea39452865)) (.fork (leaf 0x108175) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc214426811) (leaf 0xbfd782ee)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0xe61ac32863) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61dc39833) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c698c7)) (.fork (leaf 0xf61b43584b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x103145) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021f43d83d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xced96242)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa334628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10d18f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61dc3a873) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21a433829) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12222408809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c53867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xc758723e)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3746684d)) (.fork (leaf 0x1ca1d434865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x10ea1b)) (.fork (leaf 0x10d197) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb6d66234)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b435865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa212423809) (leaf 0x20230440841)) (.fork (leaf 0x1762b45582b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x20220430841) (leaf 0x13be704de))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xd5da4346)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023c4768b1)) (.fork (leaf 0x1922a444809) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x1da1b42682d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac32863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x5)) (.fork (leaf 0x1b627c4d893) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1d432835) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xbdd742e6)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae31c61847)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x10e1dd)) (.fork (leaf 0xee1cc31853) (leaf 0x118629450))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1b235c6a8d3)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61bc3686b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15426845) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10817b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x121892)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1742681d) (leaf 0x12789e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2444788b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021c436851) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1da394568a5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c69893)) (.fork (leaf 0xe21a433849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11620c05803)) (.fork (leaf 0x1c629c51883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021e43a869) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0x11f80e)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a23346584d)) (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x112a23)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb4d62234)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x104147) (leaf 0x720dc1a833)) (.fork (leaf 0x1762bc568ab) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239464869)) (.fork (leaf 0x2022043e861) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfa1742d81d) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3746d85b)) (.fork (leaf 0xde1ac2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc5382f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12e82c))) (.fork (.fork (leaf 0x10813f) (leaf 0x7506a)) (.fork (leaf 0x13e25c4781f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1dc39867) (leaf 0x13c848))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11e80c)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d232462889)) (.fork (leaf 0xe619431823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x10e195) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61ec39853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb0d5a2b2)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3646b897)) (.fork (leaf 0xde1ac3182b) (leaf 0x105603262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1941a825)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3d877) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd0d9a244)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca334648c5)) (.fork (leaf 0x10aa13) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16224447889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61d439853) (leaf 0x115623444))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d21c434865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ce38c63867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x120810)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca1d436865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1422644b889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea39471865)) (.fork (leaf 0xfa1d439855) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb8d6a236)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xa213c2684b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14624c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd7da8248)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b61ec2d853) (leaf 0x12589a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023c4778d1)) (.fork (leaf 0x15226444809) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23646b899)) (.fork (leaf 0xda1942682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2f45682d) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce1a433847) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023c460881)) (.fork (leaf 0x1b22e44c889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3a472865)) (.fork (leaf 0xf21d432855) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbcd722e2)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021842c821) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a625c49883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61dc39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ee39c6b8c7)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10a169) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2bc548a7) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x10317b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xcbd9031e)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19631461883)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x11218d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021c437831) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c69853)) (.fork (leaf 0xd219c32829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14e29451883) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021e43b869) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xc4581300)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xe619c31823) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e27c4b893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ce39471863)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11a804)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10760740c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1622b41882d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x123816)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfa1742d84d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19626c45883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e6354698c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21dc39837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc0d7a2f2)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a232462889)) (.fork (leaf 0xd619431823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3cc728e3)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61bc35863) (leaf 0x131832))) (.fork (.fork (leaf 0x109145) (leaf 0x7a0d416825)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43683d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x122814)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x11318f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee1d439853) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235462855)) (.fork (leaf 0x1d21a433849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ca1a432845) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x114197) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239471865)) (.fork (leaf 0xf21d439835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb7d68236)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b43582d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda19426845)) (.fork (leaf 0x1762bc5588b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da394668ad)) (.fork (leaf 0x14622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x124818)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc21742d84d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13623445883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646a859)) (.fork (leaf 0xe21bc3584f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb613425843) (leaf 0xee1cc33863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea394628a5)) (.fork (leaf 0xea1942a835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11d88a)) (leaf 0x1722d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0xe619c32863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee1cc29833) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61b435863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f43d86d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xea15422815) (leaf 0xcdd94242)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2781f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c434831) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d21c434867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x14620c11803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021e434839) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x108153) (leaf 0xc658523e)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1a432845) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb5d64234)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10c147) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1e23b4728cd)) (.fork (leaf 0x20220438861) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045f8b1)) (.fork (leaf 0xc21742a81d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2444688b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2c45782f) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c69893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2102202402803004)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee1cc33837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc2d7e23c)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d236464889)) (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61cc31853) (leaf 0x138840))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb1d5c2b6)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61bc3582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xee19c1b827)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23a473869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd1d9c244)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842f851) (leaf 0x128820))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16224446889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc31853) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba35462895)) (.fork (leaf 0xf21a432829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61cc3585b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc9d8c240)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c234466891)) (.fork (leaf 0x1ca1d432845) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023fc7e881)) (.fork (leaf 0x1b22644b889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ca38c52865)) (.fork (leaf 0xea1cc32855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb9d6c236)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3bc738af)) (.fork (leaf 0x18628c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd8daa248)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 2 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b616c2984b) (leaf 0x12581a))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x2023c4778ed)) (.fork (leaf 0x19224444809) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235c64859)) (.fork (leaf 0x1da1b43584d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2b45282d) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1a433847) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023e460881)) (.fork (leaf 0x1b22644a889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ea1d439835) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbc5712e0)) (leaf 0x1722d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842c851) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16625c49883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61d439833) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x104169) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x102a03) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xcb58f240)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18e31461883)) (.fork (leaf 0xba1542681d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021c437851) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1de2c45782f) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c69893)) (.fork (leaf 0xd219c32849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc3d802fe)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b63346588b)) (.fork (leaf 0xe619c31843) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb355f2bc)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x107607262))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22e454889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a472869)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd2d9e33a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xba16c2a81d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19623c45883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646a859)) (.fork (leaf 0xde1ac3384f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1b635469853)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5b036)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ca31452865)) (.fork (leaf 0xf21dc39867) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc05792f0)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232463889)) (.fork (leaf 0xd619431843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa2644a815) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf61cc31853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1d239c728e3)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c69897)) (.fork (leaf 0xf61b43582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x107145) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2bc53827) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021f43a86d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcf597242)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x11018f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee1d439863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235462895)) (.fork (leaf 0x1d21e434867) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c71867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc758730c)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3344684d)) (.fork (leaf 0xd219422825) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x110a1f)) (.fork (leaf 0x110197) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21d439855) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11b806)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xba15426845)) (.fork (leaf 0x1762bc558a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x12622c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x104159) (leaf 0xd65a5348)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023c4748b1)) (.fork (leaf 0x11e23445883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc35867) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae35469853)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x85)) (.fork (leaf 0x17627c4d88b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da39462865)) (.fork (leaf 0xfa1d42a835) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11d80a)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c63847)) (.fork (leaf 0xd619c32863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61dc39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ba36c6a8d3)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde1b43582b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43d875) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xcd593242)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c632c61883)) (.fork (leaf 0xc217c2d84f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e27c4888f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21a433829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9611421803) (leaf 0x12620c09803)) (.fork (leaf 0x1c62cc51883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e434859) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x101153) (leaf 0x11f88e)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3346584d)) (.fork (leaf 0x1c61cc35863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x139842))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb5563234)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10960b264))) (.fork (.fork (leaf 0x109147) (leaf 0xea1cc1a833)) (.fork (leaf 0x15e2b45588b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1d239454869)) (.fork (leaf 0x2022043c861) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd4da2246)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742a84d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15a2444688b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2c45788f) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10a13f) (leaf 0x79072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1dc39837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11e88c)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d234464889)) (.fork (leaf 0xe61ac33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x111195) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61ec39833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb155b2b4)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61bc3584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd159b244)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f859) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14224446889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1622bc56891) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b23544a855)) (.fork (leaf 0xf21a432849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ce38c53867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233464851)) (.fork (leaf 0x1ca1b432825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722644b889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca38c62865)) (.fork (leaf 0xfa1d439835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb956b236)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac3282d) (leaf 0x133836))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2c45688d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23bc738af)) (.fork (leaf 0x18624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd85a9248)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1b616c2981b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023c4768e9)) (.fork (leaf 0x19226444809) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1b42682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x20238460881)) (.fork (leaf 0x17627c4d893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xf21d42a835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbd5732e4)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ce35c638c3)) (.fork (leaf 0x10218428821) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16626c49883) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ba36c668cb)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1b435863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15424845) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x121812)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19631c61883)) (.fork (leaf 0xfa1742a81d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e2444788b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021c436869) (leaf 0x13583a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16629451883) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e43b859) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xc4d82302)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x10f1cb)) (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae27c4b893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb4561234)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1328b4))) (.fork (.fork (leaf 0x101147) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x2022043f861) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x123896)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2dc5789f)) (.fork (leaf 0xba16c2681d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1962ac45883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3746d89b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x110619268))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc5388f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635469893)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x10413f) (leaf 0x73066)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21dc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc157b2f4)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b232462889)) (.fork (leaf 0xe619431843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61cc29833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ee3cc738e3)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1ac3184b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10c145) (leaf 0x15a29416825)) (.fork (leaf 0x1622a453889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c72869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x122894)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2781f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x12223c46889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21a433829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc8589310)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1a432825) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13225c4a889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da39471865)) (.fork (leaf 0xfa1d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb8569236)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b435865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc5582b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3945686d)) (.fork (leaf 0x18622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x124898)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21742d81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19623445883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf61cc35863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce19c23827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x87)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ea39462865)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x128649276))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbf57723a)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a232463889)) (.fork (leaf 0xce19431843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1aa25449815) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61dc39853) (leaf 0x13783e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1be36c6b8d3)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3182b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x102145) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021f43d85d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xce595242)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21a433849) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x18620c21803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c63867)) (.fork (leaf 0x1021e42c839) (leaf 0x13065927a))) (.fork (.fork (leaf 0x109153) (leaf 0xc6d8623e)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3346284d)) (.fork (leaf 0xea1a432845) (leaf 0x12b826))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb6565234)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762b45588b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x20220438841) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd5da4246)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023045e8b1)) (.fork (leaf 0xc21742681d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e638c59873)) (.fork (leaf 0x19a2b44688b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1de2c45788f) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c69853)) (.fork (leaf 0xe21a433865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x610a212422843084)) (.fork (leaf 0x1be27c4781f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc357f23c)) (leaf 0x1722dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd619c31823) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb255d2b8)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xde1ac2582b) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x620bc1682b)) (.fork (leaf 0x1722c454889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c64869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd1d9c336)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca35462845)) (.fork (leaf 0x1021842e859) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x12e25449883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ba354668c5)) (.fork (leaf 0x1622bc56831) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ba35462855)) (.fork (leaf 0x1d21e434865) (leaf 0x130830))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b452825) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1de39c63867)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e234466891)) (.fork (leaf 0x1ca19422825) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023fc60881)) (.fork (leaf 0x1422644a889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0xea1cc32835) (leaf 0x125643274))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba56d236)) (leaf 0x10d1b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1b43582d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd214424809) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2c45682d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1de39c5786f)) (.fork (leaf 0x13224444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd95ab248)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x115e3b58a3d1449111e5498159048911163a887570789110e42388e4888323b45a288ea887f295444388e4887b1b9c1fe443b92d625b413d44399296253c553441d8b3e2a4a1e2c8f50789106e49f8939154d10461cf83a104ed0f261e488c9078b23e414943b987720f14187c30f04ed103e549859d011e08ea1fec6cd12da1ab21f9c733165a1cb21f8c115022e0a121edc885111209ea1e6ca93048a2b7412043cb811e2a4a1e4ca95118a095c46443c58772108c13b82bd06910f061cc839504ed0ee6211807b01a50ede1ce839b04ed0ebe2188437110624c21d6c37306f20a121d1c29707a20ef403843899e623d0215ac2b51aed0e1615a8d7486c70ad46b9435f856a35c21aec2b51add03ce0798c8886b703cc643435981e6321219cc0f319050cd60798c8085570aac63d4331855631e2197c2ab18ed0c961558c7486470aac63942ad855a317218ec2ad18b50c4e1568c58861b0ab462b4301855a315217fc2e917fd0bf61748bfc85f70ba45fd42f985d22fe217bc20517b90b6e16d8bcc85eb0b6c5e542e585ca2efa175c2e517790ace5d782eb05662e82179c2eb17390bc6547866e85df2a2c32b42ed951e18ba166ca8905990536544814c85cf0c2427642d58e6e1adc38742c7852e19344488648856b35ac0008d6c856301ec03841a7834e1c42157c34900ae0d42156cc510532314a155cc6f18e2059e54981668413317c56b8c6081e731f414f8c7e81c30384614400b801630e4614820900160aec1748c3901e62fbc5ff8c11001630ec60c8c228413300c5688c0481e730a45f28acd17cd002e17680f305d2300415d8bf305ce2f8c16d8bd304120ab415782b1056a0aac0058f3f1e7a2d8a005c00b16e10aae1558b7e856b0b1c5c442b1856a2e5a157c2b1174d0ab61568bb684130b545e240f385d20aec10282db05ca305460b8c03180a2ffc5f78bf117ca2f7c5e68bbf01e60acc1578b9f17422e6c5c78209171903ce5d780f317510bb660c8c2685d70bac5c5829517190bae1578b8e85d32fd414d8bf6857708141738be0840b0ba417582bb05660abc5d88bb317562e7c5d08b9b171e08145c642eb85ca2f02174c2db179d0b9e17382e505aa2f0a173c2db17a10b965dc800317750b6e5e3829717910b5615682bb17690ab615882ad17490ac615a82b117290ad616382b5170d0b1e16382d51e7a3cec5b042d580162dba163c2ab16f90aee15682b317450ab615882ad17250ac615a82b117090ad615a82bb1e763ce45af42bb80162db215ac2ab16f50ace15682af17210ab615882ad17050ac615882b31e723cdc5ae42b380162daa158c2ab16f10abe1568b81055e0ac479a8f3316b10ac60058b66855f0aac5ba42ad855a0abc79b8f3516b50abe0058b68855b2ddc155ca8d16e5002e5448b648013002458b800a8553002458a800a854b0024589800a85470024588800a85430024583800a800f0024578800a800b001455b8006853f001455a8006853700145598006800700145588006800300045578002853300045568002852f00045558002852b0004554800285272a3c5458aa2850b2a345448aa084f72a2c5478a9e84ef2a245468a9c84e7002c540800884e3002c53e800884df29ac005426b9412002a133ca0700150986501800a84bb2174003425790ae001a12ac851000d094e4268006848f209c0014239904a000a11ac823000508ce370800684631aac001422f8d52000a116c6a5000508ae3418006845319f400342278cee001a112c6470005085e31e8006842b18e400342138c6e001a108c6130005083e30780028413183400142058c16000a100c0070c0a00120ffc0070c0600120f6c0070bfe00120f5c0030bfa00020f4c0030bf600020f2c0030bf200020f1c0030bee00020f0c0030bea00020eec0030be600020ebc0090be2002a0e9c0090bde002a0e8c0090bda002a0e0c0090bd6002a0dfc0090bd2002a0dec5e3001106ee2f08008836b177400441b38bb200220d4c5cd001106862e58008833f16bc004419d8b5a00220cdc5a9001106662d38008832f169400441958a5a00220c9c52b001106462948008831f149c004417f888600220bec43f001105ee21d800882f30c04002417785fe00120bac2fd000905ce17d800482e30be4002416f85ee00120b6c2f5000905ae179800482d30bc4002415385de0012099c2b5000104c61598000825f0ac4000412d855e000208fc2ad0001044e1558000820b0aa400040f185460022067c2a10011031e14f8008818b05ec00240c182f2001205fc175000902a60b98004814f05c400240a582de0012051c16d000902860b48004813f04c4000409d825e000204dc12d000102660548004812f029c0024095814a0012049c0a3000901de050800480df027c002406d813a0012035c09b000901a604c800480cb025c002406380de0002030c06d0001017e035800080bb0194002405b80c6001202cc0610009015e02f800480730174002402f80b60012016c059000900ae0178000805300b4000402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x174c2ed82f505d60bcc2f5464b9cb639643258e59084a396a325c941152916ae12685aa8aa315445494573852e023c2b94135853206240af81348c930a5c325864880e30a5c03c80708cdb203c2fa466b852e02b404780708b27092c0a285930b09154e15e8a95107e28dc46345138532144a0acca9302b2154a15bc001057e113c15b45e594aa296c22c8a92898f002426342d585aa2a422ebca3912ce28921fec29907f910f614c843c87170e2c54c42c78d221d9c16342a9801210bc2dd85e48363105415484fd0b6e175a0d7ca91035e2b540d844dd89ba043a055c29b015519a63888a9087ab0f5454a4665800220b2331c2a90bad197e4638a9485e30244178465b80020ada150c2a112b9195e14c813487a70f4c54a43d787ae2a521ecc3d915290f761ee8a9488930a842244655853e1b92329c29700e1193e14a803086070014181452f854614ba323c1af152119160018066835706ac548464383622a42272c4e5153119062748a9889cf139c54c42a785321ab211fc23f152509061208a92847b08f45494007800e0a9a121c243152513b62768a988c7f1c34548463d8e0e2a4231dc70f152118e63848a908c6f0aa453b4633801229ea257c2970c9112a600485e4862712a42578aa485f727d451d899685cb0c4c1728c47187e047461e42e585f6306460e82e5180602cc60246319a7a09f469d45239c5e148c718462f8fc62ccc3f341ad835a2a42312c319063e09da05dc0bb017209da311c92b168e24c230cccbf0e7e330230bc45504ed121602e802d090913ae54c84eb160213a22f5c5eb1759177e2ef8f048c2b177c78142fb85f630ca2edc5db17b1174e2e98be88c2700fc02e834a8c2309341258285058a16ac1a8460f843e2b64111460d9bba0dec6ef460b9c5e23ec71846098d420422303c34902de0d2a302c321063624b2301c005050918066a888131a9d17fe6908d0519f917f60698acf01a117ee4a0893d06120d222fcca5b14aa0b7c24d45f7901e1f822fac68f0fc117ce3f987e28be3059424c45ef86a217b655d834c89c7058c549438b89d62bec27142fd860e10c42d842f7883624c2174c8f711e62a9a15dc0db1576035a156ca930492090a155c18109dd08260798534840b0fa447d8a9482970a5430c40f382961afc54840e19122223413d40df9bba0e2c6ef40bd925e2d2c495400b841217b407982ab05b631b415682fd05ee002c10282bb05d2313461e8c4f1806306406f8c03187a02f45ea40df97ba2fc40708c03187a037c5f240e197fe2fb45fe8c131846038461a42f785ee303460c8c2085fb306417e8c23186e002c62745ed830e325a104ccab195217b464c8209193517b616d8c6906620d6c18ec18719290b6e18e85ed05f630dc16d82fd184917b662582fb186230a46248c3f15a630f217dc2db18323082172c2b318110b6e15982f7181d0ace17d85ed0bde0b6c17285eb056517be2ed8bda8bdb174c5f545eb975201545d545e99aba001c6af45e79b3200146cd45e39b4e0c846d445e19cd6254c73445098a123b544fb8ed68a132a4476a85091dad177e7808a3b1dfd177679082a91e450bfe79480091e550bf617b8c1305fe174c15d8bee85ef0bf42ee85db05ed17762e98bec8bb72f540438bd6830f322c0c38c8b0de232320c3ca91191a061c54c45d99b1a362c17145d5849a01fc10f423b84762a4a2e9cbe501222f9a2e8c88f0b4d173e41d88cc8b9b266c5a1899c8b97230c54a45c5952605742a945bf94462d345154245848a2a4a2dac09901260872173ca9905cd16c61d6828500920da22d7c70b152116b602783648b570924125824f050a0e342ba8aa48b5307bc0f882768b4f28dc4af8a2c84fb1fec13e8a908b4b13cc27e8aa48b3f1fcc3fb8a91008203522ccca990a02060c2724593959208822c2c24b028a088a2c1c3f1050a00f406e457d8b0e093c10f457782c608ea2bac4f3071e0d422b9c1f100e115c612581ef0272088a2b6c4a3094a0a122b5c46908ce09da2b4c36b15820dba2b3ca95107a24f44478a370aad0c861908a988acb2a544648b431195158e1d6834a8aaf231454a450b91de142c47245538496090a2a8c23b0482028c2a6c24d050915263fd84230a870214069453d85021f8a29cceb913ae3aea29bc3ad06d914d610e8ac5044114ce19084e88a632a64275452d952615842a7823a8a5738144588e0688c722a423145298dda1de43f1452790c209ea292c8a710c224b2291c90912060a4a28fccc519b5147668882511a25146e4778b1f11d1146654c845b0a1d145e4668a948a2b1bb4289c6b30d59144654c84e31612139a287c4e31531143677482a31dd5142e114825c8a0f0a3408844f5852620dc46644df92a2110226ecacb0215136e7008e1689b339dc1508e7889af3c2c26b42a5854a3c5226bc2a51e2513564e889cf154d132e5288a49154d132641e8a94898f294440a8a7a898b1d9435644bf8e721cf455344a79d72129c75d44bd95221c6c392870a854b3c3c1528f1089771dec3bc827a8973228c450827a891b2a443848b2f0e0d12265258a53154d121e4768b5111cd097612e8292890b05940e34479907a28dc4cb43c987922a52235c80f0fc9118e453827a81230244549430b86160c1413b430f862a0c3a12ac8e504aa23aa22cc1650921) (ReplayFast.packedGroup 6 0xbc06941cd997e0734660466191f2198447547a79d363ab23d2c09100e11e8e03f82650c1d1e8618e835a8f3f052410d479d8afe15ba3cdc5170456155a3ccc08d01551e5675484a70db23ac4760877c8f230fc406c477789421dda3c7c8ef04522392095c64d04f5049661f8c3d024a04ac142478d854e09ea3c5ce271c7901ce03986528f0b35e41658d7a85c30b8432d42178c72085c31d47819d623b023bfc20505091df63708699054a1a7418e84d706b51dde24f8aa48eeb33bc68247738ca2233a3b8c61f04f5187624f849889eb18740a543c9952a0f241e2865109e91dbe54c84fb0a611db654a883d148e155a0cac195154902de05a80b704ed0b2e41f82cb15291dae280804106911d8e11f8adb04811d8613d875102951d7e3f986e90fd91d763bd87350e6612ea3acc6f70fc11d5e3f08b310fcd1d4637a86f304f51d3e37b84e48e93060c13b4747954e13544f7899a8e6b1bbc376827a8e67187c0a5416182c2195a396c34b15ea0d3a391ca950c9a291c391472b93ee2a42392ca47107a2662289c6ed0a251c8e54a883d0e011c864b0896304f501664198664807300e402c80d88e3f09dc2d481348e37274c4ea82928e33118422d81cb947228920d7ca91039600fc0d747178b0228ec5124713862202dc384461788a6185a2a1c2790a851c46143828f15491c3e40387f10fc9141640987e083572a44282814903562b7c0d641c98392072c142470d810a0f52385ca9104f204f40d64709806e062c3274707810a2a52382c96712d209ea212c941084a2a52381c941127a1404020834a8e032a5449e85568dff1ba43f987e88df71bd434987e08dd713e454c844b05cd1b9e06d8ac701a91b9627c86e38612190234bc16309211a3604080d68d133a5c75746859d2e3aaa1b1ce8b1cbe0d8a341ce351c911a062e18e248cff382c712467d9c16387a33dcde31bf119e617c8dcc8cef36e46e645e99b72374a2f1c5e90bc519ce68b8d2a8cdf345c69843238646340232ccceb1a0118d66758d06821f043c66d4187830e32da300cc9f196d179e0c38cb08bc3327c65845df8bbe177434b8e8c8bbf178474c45dd8bba0d8c3468e608bbb17643448e4a8bb3171c3428e368b8f170c3418e208b87170c3408e0c8b870d7433f8dfa86bb0cbc3008de4865f0be42f38dce85f3170c17c832f06ba36022e1c5d91b750be629082f90cfa350a290c3b70cf634b21dbc3350cf2346219ac3230cee340a191c3230ce633b2191c10f0cde3372087c30b066a331a033c01b003a000c1f88049021e0d5c033430b830e0c8c65942b1852e004c1db82b0830f0c040c38ca0831b06040c685f3152100c6007800d052a013c18580308a2b1bd4407868b0fc11316379896305321b3435a84c48a1b0a644b487790a29130e5008634853b29c432c4151853a0542169c52105a5053e290814e85e7171c26142cf8b860b3a159c2b3185a0bcc2ee8c4486030acc180850d185d142628485de8d371a6c2ef469f8a121a7a370c69b0d3d1b7e75b8ec68dbb3ad476346db9d6e3b1236cceb51d891b5e7498ea48dab3a4c75146d39caa174a368ce2d1c851b3e7158e428d9738b472046c99c563902362ce011c311b0e6ec8dee8d83376c6f746bf9bb637c2357c35f1b890ad669b82b48d5b34e415a46ab9a1a348a354cd0f1a491a9e6718cf68d4b339467c400b8016334a351c00b19a10ace35182b318151a8e6038c1e85ff3c6417f435b9e2e0bfa198cf191e390c7678b8f1c85b70b6c65d42f585b632e2005c2db001632f2172c2f519450b6e351831d06b60cc417282db18d51a8e17a8ca68d430bd465242ff9e360bfa152cf0d0549177e77e85de8d3f3bec2ef46159df2185234ecef70c29142676985088d373b4428445eb9d9e17aa34ccecd0bd5176e76585da8bc31a5c74445d39cce174a1c2ce650709136673184d90bc239c226cc4d91cfd1a5e34686971cba1784736469789b239ea346ce470d1338cc342ce1d0d073824340cdf70cff3784300cdcb0bcf17646db435f9b0e0d7a1accd8506b10ce66c183388bc735fc19745d986ba178c2f38d7d0bb2363a2f3c5e71b39178e2f18daa856b352c15a43259a8e0c92186cd45061917a66a082f886bb19f41ae85e91a7e18046a945e98bd2358233ecd290cf7345433cccff0cef33a4339ccd90cdf330c19accaf0647061c64e430198860bca0c3c5dd030e0cd41918c6318820c020c3c187191d1776615850d980e306a175cb9b05d50e265cc82ea85ff0e2417f85dd1e4d0bfe17f8f2e87130e2428685dd1e49143617f8f2c8a13143477385091db914362868ef08bd717ac77285091db517ae2868eee8bb7176c77185091db1176e2868eec8ba7174c2f08e748ba713647414385870a1784739438589b23a021b1c3630bc239ba1b1c4d91cf90d7e1af83630bb2365a1b1c5e71b490d7e2f18db286b30d641af85d91b290d7e2f38da286b3178c6d8433986720d642ec8d9286b3179c6d043398bc636ba197c32f067217646c843398bce367a197c5e31b590ad615a832f0c02356a197c5e91ad10c961c283250c023562192c5e91acd0c361b1830d0c02355a186c5e91ac90be61af82f90c02355217cc5e91ac50bd617a835905ca319c19742f5830e324a179c2f306720c941868c6485e7061c64842eb85f2))) (q (ReplayFast.packedGroup 6 0x28ba063c17d010a16f42d985b90a7615542a3855b0ab2031a351c695022e2412063c309018d1a5e4b380588be7211c481423f9526090c565823e87db04f41f2c2790435031e0638a9103061902102c4230ed5031e2f980c7040a1fcc3c8809d0c8108162f9869305321a4413d889b040a24043f488130be61a4c14c86910c82027c3e4823b012209ec44d86bd14721c14445849109320b8c0b580c5050a000c1f28861124208e424389090f82230c4cc43e58e0a1ebc33282cb007a23c2102c705121601642118641013a087410d819f019e2a4c406824b10ee2332063c69305321a4413d889b143e286c549869700b21a4c14c869104f62a4c34b8423121a2a4c34982990d2209ec44d8665124223bc472864107da0f941028091013e08fc063824b0d462a9234bc84710921a5a351c6a305092336466834a921b0b2c41a83d480b3218402c490b908e21242718490920b00f421180d89207212424848f188460d22461c03d10fb108c43e45f39202230c3b485f29187230c3fd821b013a1902461c6410c5e2a4c37487e5013e031c3e4819f0496240c47886a3070e230a481c28502d605d42b449018de21902469c7690fe618ba3c8c28104351a8e1c9842309a300f41a54191808612320bec0850b7a16cc2dc853b0aaa151c2ad855909a6134427186570a022a4409c817d0d2a1a4c34881910d2a046413a82ba83230a64079814313ee1a8c21188d307aa0f9c19e879082fb195c09c8a911202195c548817d0fe61fec10f819f0b4a108c1f088cd0bf905f6548817d02fe0644552819f0f921ba43f2417d918603cc0be4901818e1d5c40982ac818f1da454982ad0492031c10f48fd8ff600f406848c5851a2a4a0beca9109f227dc31786e9091a287c50a87e50086265c3e482cb033e0d1c0be85a49187226c311843706d2230c02488c491e32a940bf817b07c20a14024836891c3211c424849a91a713cc2d2842310de0f8406c88cd807a0a12465c8610cc900e634a80389193055454948c78d2a045c06d48c582d60a12461c36b15820dba45cc95f116b295451748af90aa2a4a451c0f30c85191e3f987f70c8d225e0858069020d223634984629117295425c8a2e9113168c44d8a289103034c03780d483bf32fc66081df03ce0a1243fc6a105b6333c66687c30c0121f616484f9069121ee0d680a70c8d1cae280872a90f3086c054821e90ef0b0c1a8486f8232046c55241578272055c32b486b901e1d7a180c25706011f26409824285f720cc17d4347868e2bec1a747c589ba189c1fac425086e0fd449a446b8d1e11aa3d7c70500b11df676f8eb30dbe20843be45e787121f12087c389195a1ebc60c85e70a3e1f0c08747959dbe1e5234dcedf0ef9192e76f869a8bbf192c3e4838905d61e142ef8eaa8bbb1f241c482eb0f0a177474546d38c961b4a1b1c7c90c960d8a2edcedf0bb5219e1c487c90c960bac3c285df1d5d136632584d88d430e2435045e38f0a178a17cc3890f0a0bac17c8dd286731e1419c43b787120bac1db8d3086b31e141ac46af8f0a1aba17ac38905e90b961c482e4830f0bac1c4818685b70e2416d45c385d61e141c485c31c3d0cbe1c4878505d60cba33cc2eb07121e1433c432387120bac191433587120bac19a45c785d61e141c485c686bb0bac1c4878506ba37e2432c2eb0712179a290c38905d6148242fc2eb07120edc695485d87120bac087430b87120bac185430187120bac18042b387120bac15946a780161a9a352c00b0d491a061c4878505d61a02370cedf0dc1142676f85088d3f3b7c34f45eb9dbe17aa34ccedf0d311b5e3e486d68dab1f2436a43858c960e122e9c64b1cae174a42dc7c91d1d21663e48e908867168421982910b7612a242bc1170076036a42ac1630cad214e20b802e90a3059412147d58a3a347a3e8c7d50fa20a4a427c80d08922a92426c0d91572035a334c171050916be5488669165216ba0d5ca91008209e40d5484b9532062c2874839882e00dc069483790262a4c0f983cc905b0b8c477482b86f200f41a74829952a02142c683d2904f03cc35e82228247048c09085a4904b257c38d899c90471c1413d883513411a8e38286a304f520867608ec30a723aa4756481f90760a4a40ec2eb07120c2c30c851e9037109420b8932903320341a5481784f2034a406c37506ee2a92405c24d049616c4404c3ad05ba0dba403c085010e155a401c863100324f4496462781aa2b1406c414b8c4e186c0a547ff953214040c086408ffb01fc12682228a87010421185428f3f16343cf47eb8fca1fa434584ba8fcf18346f547d38c1a379a3e7c2a50d3a1f3626b87c68d4728dc41a899680170e2435187cd195a1f2c3e2800a8f9b0bd400547cb839a32623e4ca991d0a1184743438998be03cc63042eb85d6010c1c447c79e3e0bfa3e2c2e505b51f0e30c8c9a8f8327ac4f4829284af30fc08e8c3c806b013c01a425384ae094c4774035806a193a3dfca9113ea1af424642c185821ef616f865a8f7705e41f7828487030e0414247b98b2e2a923dbc59d0add1ade54887370d6e0b5458c86688f6b022c03944f189e22a923d9c73705251e7e042879e8f63186466442b398320aca093c1d5024e001a3d7c38900860baa3d6cde70f5736f46e84755997e1d5466047a99d7227ac75d402f81ae) (q (ReplayFast.packedGroup 6 0x23920b0c18902c1138e212893d07b10bb63498922845303cc4ca4137826e287c2dc85550a8e156c114809d0bda257c3218a910a021a52114c5bd045204dc50f8a1d1d76031c71785591be614ec2aa85470ab6138c5498135195a0bd430683091b921a4c602851518520acc67e86fb102618bc7228d271e0e335432b87c90476060c70d80911522326476489230ff6178467387911a7614740428a951c0a200c6da87b11d521f34176469586121902321c62f013602743ab813910261f241568a930416093c1848499092219040b685a5050a0fc420f88fc8bdb1a4c348870485db26e421f4229826e287c50e853b0a8e156c114809f03062a4438286910c5e234c3ab87911026021c0ce823a845315542ad8140833b024425741418cae138a09bc5590a8e031c14c8137111a1a4c34885550a7604fc0ce81410bcd067609b869305321a4413d85590a8e155429d80c7027e22342ad868f0bda190c332892106421a542ad85470aaa14ec14c827b0c8616cc2dc8a9302c604d442a823f03061bdc54880f10932127452a815311de2394114809105e208ec33a88130986019c142883f0dfe2452033c003009200f403382ed0e7e0fca078c173018a06741d683f1050a16c4024803d085a03c432246438be6026c04f8855152517b62ac8547018e0a6409b888d0d261a4413d85550a7604fc2ad88c9028217b42f9809f10aa2a4a2f6c5590a8e14ec0638299026e2234349869104f6155409f88c9028216cc2dc855b0cca0c844308a37033e0a6452a888b123220fc5498535075a058c42a88a309a617b20cfca9302c6215411f84990922134c062816d075a245c1424141853209ec04e809b0be61994190864101e628dc3958822827f1a4c14c869104f60b2c41a88c8826f202c0cf8137059604fc5488143122504de0cf81370c8614ec2aa855b121e138446985350f9a2a4a09fc13f02822662321ca91030609e40d6419f901616f40cf80c70b6616e429d85550ab6156438585590a76031c464880b053216f40cf84631186026c40582990b7a067c23180c70a76151c2ad855912ae190c0a18913106a20f425d827b0eae204c11d8091095e22f44968321075a24ca461ca91027e05044cc883d0a02230c21283090ed51c2e38588d30a6a2334321890f1223027c26984e111462aec1d6834c919b0a6423188c90e16234c49e8525097622bc37887e3107a201c3c848c9952a0f7456383d69147195c2698351055e16ac54946438a7615542ad883f119223343f981390fc61bc432b4137901614ec2aa855b0596190c4668a9302aa04dc32b81831221190e2de8299033e118c31182cb1262109449583211016190c2de8299033e118c4058623059624c4212891309f20b14142803d0ac5190e54881830082140430382850c26190c451813f133104de09b813b12262a42466c195152520fe3b488cc9017031c29d8559146e179a0cfc0c70a7615642f38a37033d179e54a8423010a0f620cfc5550ab6067c3b4892312922a420cfc1e303ba301475d80c71c5e16f47228d270b6616e42a38f070ab633542ac8df30a76155467386310bce031c2de85b30b7214ec2aa855b0ab228840cf808507da202c548419f9526065454a880306120eb4499853502c621540c184d315221f34498842506960d440cf803d107e247c1d6828505ba125c1b7817307fe0d444a089308bcf25245488c990eae1cd42f387e318320c044a9888f100628bc6da8959010a202a4acce0512b2256c3ab88130136082c121495b915e06246568ec914aa17845498cfd1d52147470d8dc90c1a1ec24acc953111e200c13e88130436087c04d8a93055a093c40683091265230e49683211185255e54a842307b9248e0f181dd1245254e54a8085101525260c1813d115d251e0298368928b1094496480b88460f7c1ec883f0592244a3e6c43710151ec617286010d4e1aac15a86af0d86136c36486d30c3233346708cf31a12347c699832506b237046ea8deb1bfe384c7138e3d1ca20e1442c86d70db21ec428f8cdf0cb233c43398d050bc6346c33b8d2f0cf60c3433e83390d0636f41b185e91bce37f4707867f1c72393426c885b1d423a747588ead1d823af434c85db0a12185415287cc9267050c0798999133a20fc39585ee925f012426e491f946e257c48948cd832a2a4a461c13700820eb41a640c78e160c242aa855b018e026c04f890e835b2a4428081ac8e172a440c180410a021c2a308c7c100060a120cfc72d007a18420bfc0490509031e49788cd0aaa156c48f865711a6134c0638a950b6616e429d8425127a14d4461819f152624541248285007a0d2c0bf8393154924be2de80c7152a223c4668931086e234c48a83ad0ad20da40b580490509247e46685bd018e151c2ad8139125e2a54447891f126210dc1d6804906d124be142816b02ea15a2491c7f30e6a1f8a48fc425007a08fc10582070bf924663b48a3d145d245e01e834c922b2a4c29d855b0329244e4cc8b29133d24464698a90921f215454941ad808206b2486c425121700f42b1c3090ac5065609c824b0a6903c60788194919b031c2aa85470d260a64348827b0e0a23340b18a9292071ba454848cd952a20d444788fb0be6233448d866491e300f431348cd952a20d451b8516918705c40ba85ee9093211c332417d9472) (ReplayFast.packedGroup 6 0x198a354c6a91a1233f2468c8d111aa24aa40cc93d111e24da36bc0b30fc51b562d288188da71b4c36b45d38ba61b5a19cc5d30da90c36186833885eb0bd4666485985b6333a36bc8590dad136642c8ea086bf136471a8e4e86b30d643c2835f1b8d25ce1ac8dc290b70d646e044d989b2216a1c2ce530709069e02181a69087168c54947f790861fda3d7c11701e2036218bc1e90f5d0b0618b8395058125c644789188dcb1b9454c470d952a163438648898b3a22224b7c7690bad25ae54985a310a100d6057803492cb113c160495d946e257c512495b8dca2a62384c3150e1117c62ce85f085630034158458f9476163a48bc319122d1a5e453869682c3117c0b046b18eca1ac437682a68dd71bac54c42ef810e0bba166c2cb059918063508600821b0234086495994aa28b24abca3d1451254e22e894988be09da499c769144924b63d985ae924720f452388ce922f11743de49159ca20e12488c5a314590f6e1ed827b048e23ba487c03701b124364068350919b10c420548c38da61b5245ec30b10ba147c0e68cac87df0fbc3058a94916b254449848a3821a2b04088406580ca01ac10f489d80fe0aea446ce391117216c72684d890ff008400c87e510261544433c08d152509f6049827c80d301fc13e80688ec7008400c8a930a9a02343b147d193c63aea034c0690fa22a4a410c7631525202e0498099043d2006097827680df01bc04a821e8f671cec3d947d1804200642a6808d015509f604c806d04f901a604a806904fb087c13e87d0846708cc149465d8042007c00c854d0cb9181e048860687df38bc1f78e308ff7008400f81248f8f3a5474d8eb30dbe1b8415287c709ae1a7441086988fef1c8441786648d071a0c1b147bb953214043dd47d18fca204c120452790c6149a3ddc6f70c811e660ba85b505091cc6252815d09311ca60ba82848e0f38bc3dd8e308d4b341468d430198320c0234aca39133d19761f887988a9b092c2a64631901a1fea309c04104f20342303c0ab0bcf093454945df872e16042b7416d892205b424c45dd8d72265a2d3c899113a09ea2aac0370691142e13d84bb0d221f82189c11902360c4c1f844e18d1e1382278c4f709e1138e49e888f1006149413d44e19136254431144d194aa169a20fc4371136188a1a6c2df06d50cbe447880084e70a0423542719a221f446894215869a2bcc1a5419f887622d20bfc93d0e0d050627c856280af015c02d80d081e302b40578276818f156c2a385550b7216cc06380f1028104fe303813e82832a4c04d809d047e02a41d6824f04921fec1848640827f184c1424137884a24c2087c8591d3d03c609f85590a76031c2f38137053216cc2dc85470ab615540788135152503c6087888d0d261a4438287f70ed2286c3ee87df0a6a2a4c07889d5042903c6549830902c603c40cf410f827e36d409b80c71c5e16cc2dc85bd0ab237cc29d85550a8e156c0878a2102821da429a8a930492093c41f890f013e134c2708911065e243c04f86e90ed220fc2f389cf13a2275c1d6841f04e609c434a84370ad20da40a9817e883f107c1d682cb09c615a43f281530f220a144868806883f24c42128563007a0a140a9849c865f126425684b5154a0a1420f839109a1050654882790455043e60c8c0506021a846938cd50c5e1974673863104fa08ac3ab8619101e30a45498cfd04ae061c09a851d199232b40878cdf0cb233bc3398d050bc6346c697830d067236f42f481411c8a19743c880851c0a18c466a8c05060221fc6708ce719e633f46848a930a3a347c699832506b2370435286ab056a1abc13e822b0c321a8440782571852061c6648cdf19de341468d8d2f061a0ce46de8dd70d7e136c6f68dff1c261b2c3698f07030632647648e1b065e389c6f48e3d1bfa39446e48e0f070a18342ee8e2310b238e436b8e4d09b2216c7508e9d1d66219c36f8ec30d32142415287c709ae18542ed8ebd1d7e14e475485de842b0c244d889a7135e1ca439887cd042a142a3fbc3090532222c457809f033e08fc078c0f109311ec621285628d2b24c417b87b08cbb1fcc3fb822b9522060c0d6413f818e14ec2ac822b027e179c0a1813d01e62a444fa899708f2202a09fc13f111e2a54211808507b1138e402843889931fd44f88636827f22f409f85590a7616f40638299099204fc2de85590a8e155429d80c71146156c2718a39146e1c1c3c8862e89c7077446682cb0c5e138c4698a91030622ba271c6950f21132613d886309c624b20cec087033908ae45e813f0ab2151c2aa853b0b7a031c45181370532156c5098a1d1432230c431827b0992026c4af8499017e12d4248828505c6000c3e0865d11d208ac25748c3827e16f450e85590a76031c271892c917b04fc2ac853b0b7a031c2718524827f1a4414c869304f621842ac85470aaa14ec063813f111a156c4b386650be6026c04f88551525228e50f8a211526138c4118693027e12ec43086650be6058a271c93d0e0e138a411c525125a218c25d480b859623222b3c0850acd1fee27985a510de107c21684488bcf28dc2f347b1884a2a5404283d88e572bcc1ec470b8f821c6c380c16309311bee349869104f5132631786fb03062a4446987910d2a021426446fb90aa2a4a34ac0850c87021c38045ed820e2b3c08445158122)))) (q (q (ReplayFast.packedGroup 6 0x176634e84d6871329bc26c877d0f2a26821b1ca6b119622f2175c89f119629ac42c83630f0a0bac1c485d91c911f1e53787c6903b29ac465881c8d3729bc34d467b913e19ea17cca6b1196216417c43b7919629ac1db46c5913e1b1226dc89f09b5061e46581868b87227c4658a6b10b2170a33cc8cb14d619e2191c8cb14d60c8a19ac8cb14d60cd22e3c89f14d6232c42c85c690cb232c4324521919629ac290485f919629ac42f485d919629ac42e42b391960aca28fca6b0a3d1a9e53586a6801729ac0058ce319f11a0644f8a6b1196216434042a594de0a9226bca6f09ad2a1e44f8dfc950b29ac6704a8394d6337a540c89f1bfd243651d857f1449195e1a882af02ee1532206c40d121905560aa865694ff105c3b5435d94d6227c4658dc906b91f3e537869f0f9d29f628e8cfa8f8312d414d87c093e327c453dca37010a2a52337c66f061929e60b983d294ef28e44994a75828627e24e1ca2916aa270a394c179018a0a1204bc09700b61ca2539c83d141929c6447895694df3c1c4218f08913f37cc44f8df494db342c2ff425f84be2a4a535ccd503ea335a3eaca9319fa34243ea41f583ea2a4a534c54d0c1d299e14087e4807f00fc1bc821494cb00fc2b14a638f221f92530c10f1d61297e20d85168aab108c2aa4a5b884629223a4c1850e91296633985e294af17540a0c285007a0502528c309101a0dba527c2c906a1292601e835293a7274c489425b9a22096c6894a4599ce147467786a4909b0204211884c8ffb052413c87fc8617232c61482570615239e4748b4f11cd28ce13d85a70cc928861848364943b050c09a4a138a9a0912180c3011197300c0598c048ecf33c468289de8ce3216c6ea42ef9132232a14ec2ef053a19c23b2c7650ece09ea132c3ad04ca20322e5ca950b962d2c32f4a11828e0872506ca95127a145a505c50109cd282604380850cbd10560c4818b082110362068414940f1da431743dd861a346c6974095812a0a1206dc62701b61094403409387aa024c1ee430d90b20c322f1c8590bc50c9642c83248d5b216435642b590b20ad233cc8590cf10d7642c835c940b28ec5164a038c2e13e427745798af2198a500ca9908b6190227dca99089613ec32049ff9bae1f9a4fdc89b144527e62c6821a93e328ec51c821a896b12d425b828488c3118454c49e18a0613e42e6475b997e1d6c66049df8a3a346a4d0ce951d351d3e54c86e90dea1d3a45bc50309f22652308c4b70c2108ce10b82330c7522ce47c822711d915ee2bd8662870322dc459899681bf37746ef80df0701251651b88b890d72a644d08ae10a31208e41187790df520de3f887f9154d1ce64ee82088873109449e876a8267083c2d741318e721cf421c4005800a0a4a034c0690ab204cc097854f153212440b381311342140428c8a910de227ac2a085610002143437d89cb075a20da40fc76910d5184625a861080df01bc44e439b80fe0372034ca990ab204c409980690a0213b2034c39b152a28dc09880690ab22a644d045378d26200a034c89f000201a40f089a880d32a6427c8503152227841cd8a95025e04c4034873b103e0a6c1d689ca80d3257c4f88a910dd2278452a806900aa14dc00b80110822227c1cd8a95023e04c400083f30df626a451789df10061f5c1d685af0086083c4a2834e93e30e6c54a8a5512be25c24f0c54f0a8215841cd8a9512be29544b88a93049614d4050823e8c372a4439d861b0b5d01a62a785410ac20e6c097813300d227ac549824b12be29544f08a9512e214d24f5c491014b029424d49e18152028411f4069825e04c403483ad06d526a625d88b884fb09f432ec07f0cb91bd62808a9080d30e6c54a8a371532153c2ac889f025e04c4099800100d21bec34886930ef2067c4d085010922278454840698a9e15042b08001135212ec3b486f500d126a6098855915262a642a08561134226a42808a9113d60a043f149eb91a617524f0c1670a19277e549854f0a82158403f827d0cb914de5498a990ab204cc09884ed025e005c008841107362a54000889f0ac215042a789df09f228dc281845914aa257c287897113c210dc29b49e19262059424e89d70b9a267c10488ab049a092c47583ad012227841b549e9875a0daa4f2c165092127860e1823a93bf1a4434984bb08b228dc0cf49dd849e092455249db811a228a29bca93051a014c3b181590a6d276614087e8939b2a4c125815d047d20de549807f0cba20dc3b4827c93970dbc560836a906f2a4c046824d106e1f824e4c05306c9271e08a889c938b153410449c3914a288a42ccd3d050234ea16dc85905b6270465a42db85b633324e0ccbf19822b9c65649bf8e0a1e324deca3b146e0f62067c21b019e08724ddc1ef08be21524dac08504f2086c4d9cae9043126c6209894493531bdc28c434989f20afc1a444598b3a11624d3c86309e9268622d84ec806b061401a468b884601042fe42b181e20ac2343c6870d1609ea4cec05308620d924c9c8e51692239a4c7c2850a9a020c418c06f1016019405541cd993618045488cc91996073465685e081c320c407086649317228422149858c1638e24c1ca910e6e1ae431d497f85c60d92412c0850435105620a8aa4903f28dc38d8825123e1ae440f497984422b2411149759136254449548d58b16) (q (ReplayFast.packedGroup 6 0x14ec2a3888f031d11b637482d0848717c422c82e3048611b4480818e84871ba44a88a9302ca156c2a3888f0982093441084cb0485130651b8951111e19b450f8a1b0982244a265c0910a0a286c47244c18cc21842168c2cb123e273c4e8895f146e1a3c447870f0996286c168841b12aa20544fe863285e71bf437c899685a3273c4e8868f126225344aa84d5106e18da0c7ca930d1e13844a8893112b60afc16284250316062413b8079031e1da416882810fca204c0ac81410032022c2a842d1884a175443c8140831f109454985050a7a06342b94123967e223c34783090596212c28784ed03121bc4549870f03e62bd451b81230de20b2c52b891e824717c422c859d0f6e05cc0cd818f05c604141e78277059a2544168893105e601e449c893f0982279c4f18aa709120024416866111ca23ec091861089832a4c0f989130982287c28281588247048c30344cb8d1e1c3c44787e30fc228bc3fc88150996253417b4a578d1e273c4e8870f111e254417b89fd098d15ce0ac8a568177062c0c48277017615ca501c2bf14062d060c48276967f16f418d8417167e15744664b3f882e16f418d850f082a233231bc9f30c6d051e0a38534967b09d4111471380a21c4a0eac1cf03aa0a1259dc7690fe62c8a59cca2916ae2892086c11502192c8e3f18b230fd12cde68d8324954737ac6de86c50b121b245818aa29637216c58d4adf90160a12185cc1906151a766f586c48d133acc344869c95032a4413c81ac8e973a545428e270d9e230c54045899b92183456f4419878a1d2c17442ff8b121062152c2a505fd2cd61f88110965f19f43418b108bbf07cc2ef4b2d99fa0c32272c74909c92cae71c8384919b02c44664b2992e63752593ce3b070919ae0f984690ad6104457f457983fa19aa141c2830af11dce47c87728f1b1d443c64b258e42016413d479583061e52590c6930d221bec3908a7f906a21223a1c31114fd0d6e05989c6863b0c741ad47418e821d0c5534b1f860e233258ec2b30bc12c6e6ea8b199bd62a1258bce1b0cf90e266ea8deb0d8a1b241c44b158082105c06942599526167443783f10962057412c84950abe08fa589c581010a087a1c4cdd1150a2b14713838896233a747568ec30d32142415282ff09ae176c75e8ebf094e3a543424b0d8092191256bcce719de18d456b4b0b99ce0cd452c8a7d10bd2c2604685ec872323e4476438d93ba0e441c6426582c608fa131c26504c62032583c021160b02342a84ac795260a342074aa19d72184475d4a819c1e2b1a3fbc4d90f8e3ac42538ec10dbe2a82158c013002a0ac2070c86103d60382356c1e303d21fda1acc6ad06b10ad615a83588d5f1ab43574331856a1aba152c2a506610c76152831c8d8b2a043624b0395023852542ca811c250bd617a8a8485b70b6c54243259a6a0c92541cccb150518c627e86309353226c4d44aed8502035a54dca9b15212a7e54f8a94907f10dc0298368903f1a3c40f441f8862107a18bc1e3062d113e0fa883e806302bc01841a781e6069a160c44f05810536079814c8ecf2bb4549472981321ca22f1c76715250c8e19185e2952f21bc54b8aa4925f045c4974b01811e09da314c1f900f2086a27ac62909e92bfe03c866a95f7013c2084aa39c4e2a8a57cce3d1c36389a57bc2d90cb52bce14087e28ae7023c083407d80fa15ca03ac08900e9217e42f85e2958f38f47118ac69547230c71e8aa280d708ec035824294df29745374af190261f82577cd1b0cdd2bb667e8766871b0e342a64aeb9c36388a1dbc4bb113d0c361db830c955f0eb414282d906d919ce28f86348acb2504211856486470c8c28e86728d3b3b0475e86990bb61a720e6c1cd15052a1e6f48a868f5b1eb45574ae795ce178a4efc9df15252ba626c8eb095cf18543394ae39b6a37243068a8a95bf37445624adb81661f8256bca930a3a346a56ac55b0a76086a569c0b30fc12b464378626855b2a4c14382ac871338f470789151c46174c4468388959f34cc1924acd9d7212d475d4acb99922a0a564c37310ed2b1e48a8e39021e222c3e34ac59bce2a1a1c6c38d13b92b0e2f0851e957f07dc0fc8276957b10dc1ff893486070dcc181423d95d208f255dc21d15aa087a55cc51f19e12ade04888208c2b147c32c44d78c2a135a55acdbf1ba12ace32c8a589563379c557ca871c1d1f4e3e98a868e8b32fc66081df05361d12556ce2311192aae697830c9553147c6788d0480eb01d43294aa3922a1b640878eb11d822a8634c87ce881b0c1c20647818f5a2a1a290c5210bc51a6e36c810f0f021a6a54fc83d146e1e6a54eceb90f823aea54dc7370d7218fa026c04d015e1c2254bc28b02152a3e00086fa806300dc018457b806e193a214c27f085215ea4d3c629134d2a3640785f7166e1f92331c6790c1a19ea20cc4190cc52a2e33b867a926728f44994a8987e2137212fcd1104be344a537c8110c65171e2e3860b0d0529ae046828493430f344a2c09113251df6126877c908b211428d4859995a2162465c9dd047d1eb66e48db50c1a1eb245ec71113ba091242cc86510b11a7628486150d39227e443894490b3147c3e183628fa737246df8dd10fa51e8612482448e9b0a0443f47458e8a1d341494795827a26ea3c2c5a30b3a28b23bec08d04891a7615284d70f41) (ReplayFast.packedGroup 6 0x2d420b845f025a02dc58f40a7814e014c14680b108620ca41bb837502de13742f68119011e075c51b8887168613b42db87b91399075e0968948837f1a3c3f2414b849a092c2b1803d1682153205acb3b016a0afc57a8a93164a1c4c20b823702ca16a450e8277016e052c544849905c6210c2768951080a1e944c9414b88e61294237814a829b11f423f8147029714d41268140816b2cec05a8409016a16dc02f888715261c4c51b8b4308622c940b282cb029a052c171868f12a2101438781bf12a20aa420b8165110e165c421851b132623ec048807102a226b432084f310de213a0dfc499037e02444c988ed1496294c47c81d7011619b43088a171225075e47987ff135a1c7c32080f30a0622dc3a981c193c620da0dfc07110421c7c105854d040e214a0a7cd2719ce1a9c28e860b1c363bcc2418eb91d921ffc64c8cfd05ca1aac16d833119e6342468f8acf10b61b0426d86c911861b6437082a50bb21a647608eb1021e245471e8e27150a37ac6e48dd4829710c40a5837506dd052e02f8887146e17945168a290ef61c143ff8a9302ca12442cb8a89029a02d42db8713168610c459282a905962544528866102960ca402983708297074c3208189135a052c03c83cf1579053605a85b700be221c5498713146e2d0c2188b25055205941658001002e041415e85e515121244514859712a21ffc25d866102960dd41b7414b92a21a3c52881d3049209d40a8809104aa053403f88071416247414f814b0525053614582230b2202fc0a7814c82a30a1c3d040b58862054405a87b682a3017c4438a930e2628dc5a18431164a0aa420b840b023e0ef416682cf07560e94009807900c22a4c59282cd05a6164416b815100be1a3c4a8846d055608dc0b282cb03ae0b8c19681bf0382163c0e888210476092c409814d14c50cb651b8165067e12641568821068212b20ebcb2502ca0cb41ba838b06e2012c0e18a1283a3075c0e081bf03a2221c421882d11f621bc42744ad849a092c37c434189fa13cc2d284ad13ba066c1048994867f05942cb8843132613b404884fd09e622f2196c1650922165c276818f0b4a0cf403c827501a50a2e2c78abc846f2a4c02f8887067e0cb411b84e10e260d04230812d0896117c4fa827708f20a5c3598b3e846f0134053828b127a20fc20f89350d261a442938779046e118451b8a24846f2c2432040a7851a014c0b280b1086217b40b78371011e04144d68277038e117c06080a7093208dc09a44b389320ab43bb434180be13841a0833b067e12cc3bc877b167d12ce51b888714522c8c2f28641016a2b42256c4b3095a2a92591ca37110e2c8c51486e50bca190403c8ad0968707d42d48a29020a179259fc68f12a22cfa5a0c4b502a7054c2494b3f8a4e20624abc76912ad2cd64d68640824f049c142479193661e42268c88709a12c960b9815315112c264438a37144a28a438285e5052e2b4608289ac957b2a944ee8275043d0aa62d0828f05512a260b2849694cf204c45149d990262762520c0cd10f1282e14283ad00960dc2501c0b7082e102a4f9c769113d276e38e863a93a325443478622935b062c5a047d98a061902134c26d04d20a12145c32d128d07de4378aa50516228a0b0c45b009a105420383f7082207dc0ab816101e61f620c9c19309622a5a4d4ca931042141c08b854c934b153c3e58aca92ab0d5c58483ac874f0a3429683a6839f098c0e7880c929b3b2434c47d987e2189c021803d0c720a1403f8aec8c67273c3f887d90fb6144c4d689a511de18cc174475391ea23e410b863b04660f144ca875314820ba23e8c7d11d7107e60fc807092170cf42798ad091671a4c3488b24906301fc41847658eca2aaa428c275039d1d1e3a389f30e8e29044cb47b789da063c194810506dd07160e2838a8ecb291464c854e8dfb060450546f992161532372c28101a51a96171836a8c6f0b3c1d5460785c627a22f8ca930b3a059411d45d59526167442845738fe61d943f1456183e62a4a2aeccef0d4a2aaa155c501055510a627e84288a9f180430c8aca839f073c003405f80be04b454980530abe11a42ae80f115fe1c242b544c185020342091c43b1091018e49e85271579017e091806301661a4c348830900be014c44782cb15260a3429684c1075a20fc2a78a370ac229544d4898b01220b4459a45618e0a17c422c891302e60b8c25a861107e200f445988f90aca189a2a7c28d00a61c2418482c514060fc404788a282df2a240a9816f06e114b608a89da80c7048c02f88c5111e0c240298a9303e6018c3b18115011a19742d1810911f610dc47782e313960ca4276406386120b4402f88c509820e9c18480ad09da063c194806289832a4c0f981590b3911b64fb84ec874f014c1f88285021600f41d784250c4d056e0ad84a50931051e125814685a3054c0b789ca824723142ad85470ab21d8c0ac80c715260c2457f804d075a09dc031c1051395017e18481230ab2090c091854f0ac20ef408f8559167e223c3478a9300be2cfc0918559061213b457a82d080bf17c40b2817312a224c421286eb059a0b3c1d583a700c2018c02f88210a5a15344098a67005d090e378850e831f212c5a0850e82472cfc447868f06120b2c09185470a76156c5498243167e11b40c786f10dc9063e59f81230ab6))) (q (ReplayFast.packedGroup 6 0x116c23c81c503ba07a41db41c58dd211fc004868f110625444988439038a11e41bd842510562a4c13480910b6616e449f89390ac207e447d88ab115a257c4f9870f0a8e14ec48f84d51042275c40a854d049a16ac18187e5018e17bc1a382d905020bcc2818043006e09dc2c8862883f3220c23c81f90b1e26da0fcc47f11061a3c4a8837b1262002421c81c508f202f4212882b0b7216cc54982690122131c256856113e629542ac85470a360f6c1708821052a09342d580c70bde0d1c13b89e100f207e407980c315a91646079863e8b1f146c4dc44df918222fc48944c783c207ac1db44ad935e26ac28d42698dd2220c26f868f12a224c445688ab127e02f41348963122612b2134c91f139e295421f82691346131a256c9af1356264a23cc47f06f60024347888312a224c4212882b0ac22a4c22c859d02ca0b742a6823e838b11fc4418479095a137c0488561038a17c2265ca5d106d12b6121868f1106254449888ab115a257c4898a5688f3090c23f837b00121a3c441895112621094415856108f111fe2de84170e2611fc2348411119911fe2de84170a1e10544664479952611642ce82e305ba15342ea84cb104111ce16e837306e1042e234818e818328dc4438a93051a014c49e84d102ca20f420e82e305be0b7434b86fb097609ec1d78889052e17b424c89ad012202340e386490c22030411483f11376042a0c9c05309ba046c544837103260c4a237c1f5101e1d5a222ca290eae204c4b5441d952627942f2878514521dec38243ab8a9a0e0c4ee43a985c2107447743a58be226ac4d7894487472a4c14681f300a6116416f82dd02ca2b1c2ea89ad0a9a071c24281d906d210b44ee41c9830207240e34391806a09da1bdc88313a10d064418b3f052e1dec4d682df0bca28a219ec441086e20fc51083ad05c6239c20e8158865b1fcc35e863a82431ae44ea85cc81172a4c0f9808b1042166c2ca8aa50e2209d40a88121036e001a134c441088623dc47982e904f620dc222813284c709a4131410b81e2042a194c883147e23dc53942f792c229fa16bc3010a9d0b4e1408790859f1cec31f42cd85c62672145c37b06d10a1e1e28845052509560ab823785ba0a12107c80d0b4a0d42004c3090011075e3b481c1947a2ce20dfc54d10620a120b9ca550b7d054e0f78a1c829727d4359896908f1002637480088253153409489dc80bf05cc0a9400980be1344004412d8d1e22d205ac60f048a0a0440987ea814f012c1b440099526221c0b2828d009a0024230812d03ae023c51b85a90f0a08ea004c05f110e06fc5498b2500120134146805302ca029c15f85a9143a03c413b808f0a0e0fc41258244814f0024549828d00a6029c21b883f0bda0d94194808f020a2cd2053c2cb00be2a4c0538009164a221c0268a371686053472282371b6a183405a81c1110e02f40268a3716860a340b28329041e13cc19e84fd0a061ffc49884250b2e168448580ad0296063a107c5c50476251c07a83a6838319040c489ad01e2023c57f83a3075218dc16641bf92661da43f9896f0d7a25a43ff86fb031a1fb4320850313b5053651b828d00a6059444380b30d261a442968705122628945168785097625ac24c89a90be61f3430880910721002659d8009058a029c443868f12a224c421282371526112c0b28475146e053424c81f51111002602f8887014e1a3c7648a3706021a8416d800b046e36d45498ea90c1a3bcc28e800908c228b44998cfd1496294c67386ab19e637246848d1f0d5e1b0c6e48a370596244c74a830112a23914443860b1c36349c3878acf05ee216c4f789e31baa265c75c8deb01e61b1436488c30db21b8415285d90d323b04758810f122a38f47138a85160638142c483cf136a1d946de4009967600220dac8870d1e254476489311c8a182c70d8ef3105a14ac2c4874a82df07c4347895112623914779816e80132a4c00481f1046e36d4053805f06021a8416d800b0ffe32642a78cf50d52339c6778d0b0bfe1abc3068e451d92182c70d8ef319fa372452286c3064a216c6ea8deb0d8a349c5558dbd0b121d2c70283bd15fd05be6e48ec90c1a386c1c58d27155636f41c4852b11d620b4048836b0096070c2a683cc8013017c549860d046e36d40538e450d1e25444438931016a1ffc51b893902ca26b40c786410a060ca40b78009036a06cc24c81bf00a20da20dfc2cb0e3e08a40df846a82df13cc19e850303522c9402f8a37110e1a3c4a88931127e24e405e81650596052c4f2849905c6070414a870f0b82172416982cd1162146c47684890cce278c0b741c18a0606a402f8a37110e1a3c4a88931127e24e4165871f0452278c38785c10912172441682d311620b320dfc9e7038105be3828912829724c421285970f0a22244b384bb052a083c38f80f30c720a042e0886f0b9203441698085059902d618086a105b6002c6738cf30d52182c70d8ef3057a381476487ff193233f42a78dc90faa291435783250d86216c26d8dd51bd61d2c2c48dbd1a4e2aaa053ca9300be1c4c15480a7016a112c23082cb146e244c09687131526105c11b8165110e16a43c2816f099a052c11f416f910e02d42308a9302ca08dc20b871308be112c0968277016e28dc2d4878500f20b2c489816f00c2208411d814b10260cf437281be82df) (q (ReplayFast.packedGroup 6 0x245c2048a37110e2a4c38981b70b6e0aa420b819702de0ffc2048007146e221c5498713036e105c0b28009036a13cc0b784090d1e001c51b888715261c4c0db85b70552105c0a5899d068a2cfc16e86270ef604a422241b59056073c16e84830a9a08fa0cbc901167613ac4d680790f6a065c51b814b0681065e08585ef0cae0dd41d680bf0962065c111419b89322a2442187851112165c171851b04621dec4c988fb167e0244085815110de213a0cbc275154905be0038a37110e2a4c28e83010d420b6c0058cfd0d561344754860b1c363bcc3068e9500121a3c4a881c51c8a0dec4ba89311b6a24e449f842508723b244158c990a9e33d43ea86af02de11844998a25145a1e1452281f50ef60c9442d8dc90d8237546f586c50d92230c6938aab1b7a16245818e271c7a065c3058e1b1a4e2aac6de83890a562a4c4438a3703361cd441a8247122612d4476824d156d066e3058d270e1e2aac2448dbd13c607441c44197922a3ae434d416f838a0dec6da8007146e221c549851d06021a8416d800b19fa1aac004868f12a224c421c8c990a9e33d43ea86af084a20ac49f8939021613440b2860d0486212c1c584ed16761c3c69381b7148a2b3c555885b1b7a1b044ff86c503360714305837b1b6a001c51b88871526147418086a105b6002c67e86ab00121a3c4a88931087232642a78cf50faa1abc3068d27159e216c360824316762914276838b0312134442581b7084a20ac08581b5032e0b7416f83570a9a09dc0b78061108620820cbc4fd152605945448491032e168443789cb01fe07e20daca37110e2a4c0db8009122e2bfc13b419b93920b742a68445036a210c244896b142e0ab424c89e3051e070c0cd837506d1074626f8e04838b001c51b8887152613440b28009082e1c4c15481d108c2117c22e8a250f0a16a413b87790ef60ab459f810b105610c40e2806110420934127824b0a9a0eb416e85ef092613f42d2872903ed07460038a37110e2a4c1548713082e254434781650012090c0db8431071613b40c484fd09e6071420381cf05c60b7416f818f052e01e403081d315da04a441081d1067d07de4378448833713f42d289e113ba066c10441d3952614a43f28b3f102620ac50941cf89e613f42688a930552105c0b28a890922065c0e7833306dd073e4378626838b245c50141b783ea16a451482df0bc9058626d86c8821713cc1bb85ee800f04840e28007152610dc029828d0bda251c046811c800f042c0e28a93051a220c02680530012001c587846708d215ac335842901e2023c31189310a0e17b413484250232046c21a820e800f042c54981c5051a07cc105888300a6002400385bd0b66188c498842502c223ec45588ad0cba047435281b7012217c20dbc993074a26dc48941618b6616e4549828d03e6014c15580910bda09a4216820f03a609240a881f71042057c07885450751001e0e28a93051a07cc02981cf012217b4134842d086a058413a81190492001c0a881b70a1d073e0e28a930852082c4418053055623ec32e8233152623ec32e842900a60a8421a842d15260a340f98377075a0e340ac84470b2a03945528275039d0a86352843e846704741b441218b6610a208eca93051a07cc181410b82160714549828d0416220c02980090166248448d82e10b722c3c2d98121012217b4283826905e610b408c811d03ee169440682a312021a942f788ef0ffe27d4459886910da297452686b3054220dc31c412185c22c3c10581c50d221a4c390810b12422a4c441804d055623e447a88f711e60bcc0478233038a2a4c179808f05c216cc58785b904161a443498721051a02cc296810b124207cc441804d00a6002414c827702420ddc1ba83ad068e2a4c0f983ad06ae0cf40ac434782b2165454b41218dda1ffc090850313ea17ba119c6fb000220d422187ff135a1c7c52e864101e61d1c28189e10dd21fc4119433d8a8a196a179c2e10b662c3c2dc820b038a1a443498721021624840598a93051a220c02980090bda141c134842d023220342d286a50bde24044fa88b30ffe0482170c04d0416042c49086910d261c84549828d03e6116c0b28ac7074a11b42e680f30d662a3c38f4269952607cc2ca82e082c31694276412182420f1447988f70d66173410b89cf0ff2132c319410b838a2a4c14681f300a6042c54981c5051a082c44180b3164214b43598a93051a07cc44180090b3a17c42ea8161139a02443e68935075a11041d2893d0bde22ac45688b682170bcc2f6808d021616f42dc85b3017a20fc1bb83ad071a05642ca826882172a4c14681f3110610a4085883f06070ddc1bc8373075a15340ac85950b3609a6406886f10a1042e026810b04d10bce21b843101790aae549828d00a60aac2208115011a10dc08442e1849e0902155ca9303e60cf2085c013002e042a134c0bd10361044466420b91060134029845b04162a4c0f98459051a16740b28ac705c60b7416f826902d22a4c0f985d505be15344d6848484d317c42ea89ad04ee1c7c41f80910a9a09440e380f311da2394001873f11f20f1438586550e4e1d5c50d426386e60de4131420b88b6013454981f308b20a340b28ac705ba0b7c2ea871f0a9a081c105803d118d07e6199862682c3116c02985bd082e10c4466846d04860aac2398160838b) (ReplayFast.packedGroup 6 0x339c19a830d14fa19ba08ec0190036007417e40758c4216ba025c7490a0213ba003c309000d0026184800780ea00240038461110e24ca003c0750012001c44381d6800f00243b48007009606344ad40bb8ada0b7424d404b816600243f98075000e2a4c0b2888712ae168c2f2815b02da126417182df0d1e014c14683f10a5a1374283856d039210dc048808f0006121c4d683c50fb21ba416a4009800e112c03a84d1000e2a4c0a980bb118a014c00481271526001c05d811d118a014c025832f083e0d942f682df011e26b427c8532824f13e402685ef024e2a4c1b983790a9a001c27c8153023a02ec03a888f00120ebc1ab85fb15121794252856d074e01fc07880c30c1e245c0fa89c2824f0d942f682df16010476003844b0d261a4403a888f000e002427c8a93051a04a43498691023a049a094c5ef06f20dcc2a68a370e0a04a208ec43b023a12ec42380e0824f1a4c348888f146e1c14083841d09760b8c0704107946e055a05dc00709f202ec480844a8177012c1bd80090d1e223c4a88931000e13e42f7837906e617ec01b8a930a9a02ec22986170b5201e4139860e8177041c03a804b15260dec004800709f217bc1ab84d10175041e0258009000e014c1bd84f90bde0dcc1bc8a930a9a1a3c4478951126217ec01b810709f217bc1b983790a9a204c28287e503ea0a040a6860f14422b6403c82df0e3d041e1b282e305be16a44b589a08177012c347895106f6002400384f90bde0dcc1bc854d111e24c42128a8902de01fc238847708de0872025c04b00ea134400380b1089602ec549404b80ea134402540b5828e06fa025ca9302ca0aa4003844b036e041c0fa804b0b461dec3bc8009055a187424c84a1016a2cfc20640b589f2001a025c0070896012c32084f9000d012e003844b00ea2a4c378818b020e07d409381b7110e0aa40a98a37145a259c0dc82e305be0b7413b8079038601e40fa81b702ca0aa403080b50a9a012c0a88368838702dc44386530122254447241b983ea2a2424f84a308e211dc29a83ab06dd05461c383aa820f041c4078756824f001c0db8a930896059415484370856070c0fa84b31086165c0938a8905c60d5c16e89930122054455284f10a5e07642a683cd037219020e1c107101e1d5a093c49f094612943bb89dd0e2209d43d18126836f13dc2db827f05fd041e0038107089506d60a483e4820f02cc347805308622a4c1468107012202ec1668925087d05ce51d8146817710c4029828d112e1374003817305be02ec27c84ea82e72a241b8805b0ad905be25283ad149215b20abc7051449047621d817280eb001c228807512b5022e0a1853480eb05bc0fa800708a200240ab84f90bde01d4090811d0ec61514276407582ae002400384f90bde06240c5845100ea055c004800709f217bc0b786f101161a3c3f987e510262a4c1b9837903ea15342ea407595260a340298121023a007c03a89550cb5022e27c85ef06e60de41ba810b03ea11442bf8121152615340a383ad011626b40da4157836e10540c4837b00a6224c0b781c306ca04bc0788157051a2a4a0e1c93d086e24d44308822836f001c0b7800908a207d45498aff135a06d203ac07504ed06d632d82de83530f9c1ef4075957e03c403a41a186d205a41b2419b85ba12720b7c16f0b7216cc0038451113e0e8a0c9c2e306c905be003845109f213b20abc10706ca018409789ac829f02bc327414d828e13e42f7837906e606fa094ca25145a07d44b540c19076274a003c04d146e221c5498165051a001c230845f08ba1e142d4816f04ed001e0038a37110e2a4c28e84d102ca386c0948257009a30a460c860d001206dc0a780c1146e221c54984d1003a0de441f815706f220fc00e88871526134441e814d0c45055e415894112621a4c0a68691106a055a060c193110e27d40a585370181064e6da819304920934127824b0a9a0eb40b682dd0bde168454487290c61064e18086a1030e269416d8cf5110e1f5400586a90d5e3914549828d09a2059467e8ea90c163bcc74a896b048a255c0468ec90ffe339c5228acd19320c9440e885b0cb23724360866f1baa2a8a0b7c3cb0475055e38284bb1449053e51b8887009a13440db828d00a602c421882a90a5a24bc083808f02ae10c4146805305ba0b7c14280bb029d055e0c985b709fa13b20a7c15704ed04a60038a370012221c549816502de04a41bd868f12a224c4212882b029e11842668a250f0a17bc0fa83730a9a08fa0a7c12906f61a3c003888712a224c46da8e45152613440b28ea90c1a3a540a7888702521a3c237837b152600244a88931084a20ac0b2819b05ba120c2a6823e8337001c51b888709a204a4347846f06f636d4549851d06021a8416d800b19fa1aac0048951126210e464c854f19ea1f5435784251d9239140b781650c16386c779860d083a12442f281dd0dde06cc2cb89571b922914361832510b637546f586c503362a4c0b281a913922a4c0818151101a272a0cdc5ef0cae0dcc6938aab1b7a16243a58e050a560214475809102a2074c40682810342087a0a7c4991512210c4ab882d0a56053a094c16f15261c4c094845f08ba09dc2d4840515fd065e13c8b14825305bc2db8007146e221c54984d105521c4c20b8165001206dc4a883ff03360024003816f080a))))) (q (q (q (ReplayFast.packedGroup 6 0x9bc01b8031121e081c2698115047e02842b142a1802a019425d829503510a3e4e685b083532a4c2ac85470ab62bfc13b80c70136093411f4065802a0a3c0098a910ab214ec2a3855b0b6616e437482a105021fcc042887900ca16f40f181e903d6226c49e852701c224d451b88df145d01960d480f115a6031c04d881300ca08ea0d4c3090846271c15d85830236046416181a9041d0a862de81e303d207ac44d82a1127a149c070893511be28dc51742a180262a44374866d0dae1fa44098a9311360a84211852d018e151c2ad8b0f044209dc01b803109a6158c52a80a105450a8651b8a2e851f0a3c31782810ab20a84154807b0af22a4a154c01504ee021413742a3817e1262150c01315220a3c3ab88130a76151c2ad80c701361ba43f187f300ca08ea147c01315221a4437d8735054e059c14c80150ab2151c2ad828f15fe2a4a147c277051e0a0410387c90fd10a3e042826f884600dc2fe4015857a005c00a8559161e18943de426b802e005431287bc84d3092c126838d071e0e4c1424211939a025614283ad05ba272a009c0950ab2156c10880130a76156c063807f07d90846108874915fe2a4a108c55b012a1564018827715fe2a4a0e7c5010032006c5324089811219b20d6c2d1119205d40b589ca82570df44ee4073810a0fb4133407184f22092009c013152a1da404a855b0442099c063808100e202cc105862e80e302542ad8013152a088413380c7022a2132009cb0f00e202542ac85470ab609bc09580130256156c04a8071161e0b2c2ac81cf016628f444d8073152605742bc808700f6155c18481ac839f1d24133809b115d004e24c849105c602cc165889b039e01cc0098a3d0082084449e877304d20cec165856d0592190c3d74211808214040398a3d11360884108823f010e03143d8855684d31a5c30882ac839f1d2428086e2835b0eb4381412b8b7a156c2a3809500e22c3c13587690ab218bc4698309050206b43b4862f0fde1fd444d830904d609bc51e82cb083e24f440186230a4a0b444a5894f025613ec3a480ad00e62a4c4978731050904ae0e78269119e0a3c326812b02ce09643828725054212620d6c50100821eec3f08813152606b405680730af2103c047815d114603242b141ad952602542a3855b0e92099c0d680c70136023411d42a193c61222137c769048509ae3b4868f0cda25d419087ba84cf18941c8426186121ffa038c07104ce098454a426780e2109404a85590a7609841ea809300f6031c312803504ed0986184843880e3226c03841cf94722a5453981b9107a1c1412c82e104de2a9a038c0710b7a24c44a881cf00e2181404a80ad0e92140450041cf80e2181401a8769012a1564587850101121f8454988130a5a031c0e7827681131bdc3204073811201ca038c309012a01c43a48501161e1902038c0b30ab2156c1e5807084b328e43828a2e84430f2c15842118796194a04ac5590a7602541088220848728e409f4221952a08842118a94844302141ea4211812a0af454a413f913622e2089c41f06c9025629d855b0b6616e444782430596041408982bd057228dc04a8243057e28dc15c82bd0226041416585bd111e00047228b0f0ed2010470d821112d21bec76487ff0c5e0a043fa87ef0442250412c8c190602000437d88d3039a326c3b4862f050232b44f98ea90c16010451b8e951c0a14044a0893d1b6a0bfc2e588fb11ea1d1413086f70556191c549865d027d098669383010d420b6c67a85e10a3e33c468585ff159e216c00586a906621f443b4866d18522a4c67e82570bc60c8c5558dbf13fe375c54286bf1c4e136c3688e3d1186245436c810f1d623b0434c8509054a135c2ed8ebd1d5a3a6c4458e391c461624707425985fe172c17488110f761f82110c62f05020b2c2ab82ff064e15a2108c243057e27cc165888f057a01043b48a370572041400085470ab62c3c5178a531496088414087f50fde0b54170894104ce0a8c4f98547161e16f43b48a9313ca28dc4478a2f0b6616e446b88dd058e1d4412c859f016602f415489990d2a1ad4130826b04f60844179849084cf0bfc2a9422195261da451b888f140e1a4c37d8691055a1ad4379878d132e0a843f4816704ce204c402823b083602341664095812a155c04382210ad10c0e05988168443098c55d40958a02250449e8703065609e404a807f0ac60514110824b1525025613c88791576184c02b809485ff021c2fe42f382ce1cba170c5570a2e1e4c1c0826713310b561748a5e859b1e6c30842ad8d261bec34887050d6a2662155c7690c5e234c140887a8553273c4f1849a854312540b3878c851f223c401893d1046248c326812b09c61d4438282a684d328dc46b88d9117628bc25787048487156448b42338d9a1e32118c017002a18943de4223926222c4477420b85021fcc3458a9083f32a5439583d680ef2a5404c872b013201dc1eb41f786021a8465a8acb0ecd077e76086990f9d074e4478a2483a3104c46641cf83fa2bfa095c6b50255071667e885e838730a412b886483732a544488722836f077c30c8a9082df29544fd415b99ce2a4c67e851d0b85055e6738a9319fa147433c4153810a09e43454151983230a412b8b0a829b339c5498cfd0a3a2aca094cea90fed049e18086a1196a2b2c2f0851f15ae) (q (ReplayFast.packedGroup 6 0x286c374889b0a8e04dc140887f0fca204c1088117125e0de421b86a5022104de019855b0ed215645498aff0c4a226c29d85470b7a2c3c0a58a93006200dc26980bb0226006400d892f0ac610dc09b414b84ee0264089892f086e052c498419f845e06b4271819c81c30bc414e855680c7018c4bf80e0833b189416880bb15ee134c01882768297109403b4113952608bc00f81be81770b441b985ee8067004c54886e90ab214ec2a3855b161e052c01982970d22234c05d80c70c4a044c0098a910dd2045c00d814b00660a5c2ad85470a761a4446981e503d2142c05d80c70c4a204c29e866d1136156458783ad033a03c42b481050461067615d819d1145044e1178023033e09dc02782d1040e008c20f811302d20aa2103c3ad0062134c2f7419f95ee0b420abc2df06c9052e0098a910dd2156429d85470ab62c3c14a82ed152602ec57f80c704ee189404c822f0092006c1d6834c80af01244018863083e2a544d8808500ae0f54082836681330ae457b403380262a44374853b0a8e156c01980bb0bce0262019c033087605f444f8a94806700cc54940bb8042007c00c8a930cba06fc4ec820680cb170c34182eb008b182c70340339c36004c54880090dd216f460c866d18521864656889b1932349c722814b00262a4400486e90b7a386c64c8cad0cda30a42a38b0f0e6202ec1208b0f0a8e1cc405d804900262a443748117003a031c2ad855915fe1894336889b0b6616e40ab808512ca01940788277008a09ec0198437085a0884373828104ea1fa43bb88130936144c1718a190221055e2a38b0f0e62037c2538ea91c36349c0098c99001232b454886190dd216f460c866d1852095c40e806d1b920b9416d8cb5159633d46788d0b0bfe2b3c4b98dd50fce002c35483590d7e1b1444d8e45152a38143058a850d96389c71e89150ba61b640cf87f302a21f4c7078e231c72222c26c8eb11d92182c7548b110d0619f433d8156833f3aa42538a950c16349c64c8a910c321ba460c866d185220740368dc905ca0b6c65a8acb19ea33c468585ff159e25cc6ea87e71c0a2a147138e3d00161aa41ac86bf0d8a1b2c72289150ba61b6439880df19fa0c8c3e98e0f1d92388c71c888b09b23ac458886830cfa19ec0ab86b7033d090600e84a71d52349c30c8c1904ae20740368dc905ca0b6c65a8acb19ea33c468585ff159e25cc6ea87e700161aa41ac86bf0d8a39146da81411b7a108c2c48a951c0a2c0c3058e0f1c4e1b2c71e8e23122a38e42e9888b1d9233f436c84d906463ac45718b2e82971c140be87051d2a3aa412b881d00da372417282db196a2b2c67a8cf11a1617fc56789731baa1f9c00586a906b21afc3628a951c0a182c51b8a850d9628bc67e8e2711860c8c71e87d3122a383c0878e231d6238e436f888b0482052c539827b11b61a5a120cea915c619f43418ec91621067e54a8a3d127a067c1e48731000602ee05d8284845f2a4c2a682850a6a028411f422d849601942a642238ef20ff20fcc7690dfd01de01e811701a901b60fb8aaa8013004c548806d00122a52036c17d00da1a4c348870480db004c54885590a76108c042807700da031c211804d00262a442ac853b03f20a5c13b82bd00120f520fcc17d0e0a01b4211817d143e004c548853b0ab61bbc17687e3050221e42fe803d05560a1203bc00907b101b60408013152200242ac853b0a8e156c0fc807700da2082110c22f045a0052088c5150221086e71d888a82fb004c54880150a7603cc35e855b010a08240678a930b7216cc131855b044202142ac8b0f049e093412580c7048209ac111414f8502021410d4065803a031c44d800110c203c413b804500660fd43d74015802a004c54885590a76151c2ad842302fa286c110808504d208743f98099018e0c3c11f81670d621ba440f862f00ca1b5c37d800104ee243c01b80e301ca27340a78241008a134c1ef817506a50ab6549828d12d509a6134824d152509a62ad82210ab216cc2dc8b0f018e2a4c124824b049e09a411182bd04d5090615e82c301e20a141f8890484470c3c21180f104ee243c01b811b07e21694161835282fb00542ad853b113605f429a8223049a2a4a0bec76902f9088e54980c7010a108c29d889b0ab2156c2d985b90b7a15e411183d5057a0904125821d14721da45174223810a0c242118a3712e228bc29a80cf0ef61de4125824f04d2272c15482e3086e10b403182230b4a21dc35182848553272c1b48049009e0a1416c827685470c242d8801d042109062bc83d907aa09dc0b8828500661eba057c28d0a59026643380658ed21bfc4098240802b151c2ad82a9055a0a8c00a85590a8e156c5498aff01320ab403280150561026604c8277009e02bc15f841f02ea05ac1b342bf813203c40098a9111a6156c2ac8a9315fe004c548853b0a8e1ba415f80c7008a09dc20f80ae8133151c2ad80c70136026411f42bf90fe0a0440542b1816602142ac853b08460f540b883f1121e06a2156c08500ca156429d81f88557014c0ba816b06120daa022c3f1018e0a1413b804509ba2a4a154c0a1015208fa151c01500262a44374846b0502021413781a8854316f444d89d0840f0064036855080cb005403282a103c61de43bd889b0a8e156c0d4831f009e02bc03180e1032502be05780850846) (ReplayFast.packedGroup 6 0x372433b4509882e2332254c435095109a654a842304d1116616f84588a0b01e40cb419f94aa067a1f6c3ed0c7d13ee1ef819c89ef09e42c244f1810a15f21a0ca9103c607744fa861f068113be247815d075a272a26fcdc909bd13ae54c830910d513a66e4860d0d85137e4b98dd50fcd077e08781de89ab2a4c2ce8576873715341bfc37f0255090608a839a82d3090418d843100a605a41b444d3995a186425644cd8faa2b3a265c9f705cd131e37a8088864f2a641938b0f04c101be0378658897b1184421854b14590afe15f828485570aac1354033806638ba251c2dd09460a8225ac6bf1b923752259c3010bc112c654c85010c8112be4ef8aaa895b32d456544ab910e1e1224fc085043e2c4c502416f92be05ba243c58d028d0c5618a855481a72a5428b894101a5121651c8888810f021c2b344838dd21bdc27d8a9088ff061427d44798e7e2a4219ec0b304f2240c19e4473952a220c28b446f908220bc519446d9a12347a1b6c05506d91196673851d0a4111362118a95084a223c4984327864e2a62224ca3b14f60f52193c309064d108621088d4845303cc1148b5513350d3e165834e888b0b0c1e941cf8b2614040e78ac90509110e16f89c888832a6418d850e874709ec29383a287fb0dcc1fe443f8ef205ba21ec89b0e3100ce0198e3084e30dcc1bc898e82ab096c3018270827704ec0aa442b86121d3a214ca910fe61efa213ce1b0c16388c71e8e39083b2454445841b8ba604a2189c313095612c4437403f8a020c2401f44158d7a0d02207c7bb152110363a7866c83bf3ac436d81de87fb0b0c1a743ed966218f21f2c88f12b90f7e23084e887b7126442189fa87af00840118309075a0b744e543cb92be29da00ac87f00290d360ee852706990f26315873b07e50ea6291800304d50e9e548818115010e963828a768747169c0094397887605ba1c9c895020d0e464438106871f1c1451c82fc871b11a4208438b911e041a1c4ca99063621aa069c65f010e034a1c0c59d089a1cc21bec809050908f6043808514f628241008136847708f411d437191160d8e58b8e3a86af16f418d81d0867707d43b4833a869b1bbc399434792fa259c4bb834195221cd431c433f800e2a420e8c39703a10cf614087e4838f0a3402981c685531674154433b84f21e7a0fec1fb03fa1892037c30100dd08b62c6822c866b20741b18a90866703c44e34201952a07b410083c5110e197a197c51d15250cae13d862d0ec10bd617a8cbf05b60b9464d8c9915ca330216ac2d51529083e184820e84670784119427d88b609f20fbc85d03ed0ca6549815d047e031424c406d90ba01b20c7c18f1531048e0f4812280272584009414f8fe6053a085c30902150c9e37e8a988507109c141430f93fa29ba186ca7315290bfe23281fb10a90bf65158b51144901ee1ce807a82970c140a542238de6088a130c26115310bce1948a94832710dc0c942eb83e22bfa01ac31f006909ae1358e2e85d3153c0e642e1803a00640db42d98046007c0db42cd8086034a15fc36f005a0d9208ec9cd023a2a4c58282fc85732a642878ae109d90ade1c28e391c76182c703867c8563257c4ac425384a60a4a155c29f0a4501be42c806e8553168c4448b5514450a8e01780b48543126c56e8496853b27742c3820884fb00242ce85de84d738c41f7877e84d32a54164870c84c71acc28687150c7509762b8827684830c6c4ce4231822a1a32116c0830439088615e8916840f02cc2a141d3816e20e413b41ad95221ba44c141a994262a4a0cfc7691472289a0ceca3703a501ee03d857882fb13e4527414b85be0ada09bc5dd04ba267a088c0831575041671486d111861b6437082a50bb21a647608eb1021e2454063caeb1c7d0296359843c81332b2c30c81cc80df32b45488c990c322b0a031c6250a31015e0528490806723fc4838aa6802f1674380401390662122004c53b0ab600cc3b48a930012003c00b80c70352018a004c03315261da43bc877b00262a44374889b0ab214ec2a3855b0b7a2c3c57f8625001202cc078827d000212ec04c822f00de149c30f80570eba0a043f289f5097901be2ad85470a7600cc3b4801315221ba45498009016609f4587855901e22bfc3128099045e006c50f817d06f22a5415489cb075e0414212882a80c716d432e4015939a0a8a004c55b00661da42ac8a9315fe189412b8d2719fa004c54880090c3232641728cad196a2b2c5228aab1b920b6c67a87d5159e25cc6ea87e700161aa41ac86bf0d8a147467387790ef6286c50f8a15113614ec2a385bd1c8a2c3c03786930d1e1bec60c8c2902a2000433187d304ee3844581804f1c521b4400a800104ee013c31281ad00c6067200ac1110ab600cc3b4855915262bfc3bc877b143e226c29d8063152a021400a8209049a08b2088cdb50c1a05f401b8681152a381471f89850b8e3b2448a888b1d3a174c26c8eb30dbe273458883f11d5213743138847086e10941fa878f11ca08e4070406f8ab600cc3b4855915262bfc31287790ef6004c54886e90a76151c2de8b0f04fa067c549804900de107c150892e80df2c3c2ac855b00661da45498aff033a287c0be8a950c4a004c54886e90a76151c088827300de044c00d837900ee0aa421283ae822300cc0098a911526156c2ac8aff0c4a))) (q (ReplayFast.packedGroup 6 0x27d44c187b300ea0a4a0efc67f019a38fc1c2833903bd034e0c28c9905ca2a440c584d307da18646938cad0052009414a87f319ce33bc3ea82e909662b3c29b846908362a4c67e851d0c2a29646df846709aa12ec45385491c0a2a546df877905023bcc4b38a37106a28b4069860b0972236c1778e1b1b921f4c5718ec90d923744707847f0aad106e693818519320b94548818b09a60fb43f98ce70faa2b3c1748cef0c3232b4259853708d200a401286f70cda05446df846709aa349c3f986190cda05446df855504ae30a460c8ce71de637243e98dd11c1e11fc71486d10a922a54447895d1d922a4c67e8e1b0a3a198c305867d019a38f420d45578cfe19f47148e3f1c72106e1af8385083515562a48e0487930e5c34887e2850f0f2414345538d1e2a322a7c7f305a5152e010801f00320a043f981be8a8f101c72244499b7a1122191c257183230a46938a910c3232641918cfc8a5336fc2f440cd8a520d8a065c0cd01960d4a2a2ca9314d606a20d7ca91030214040d744d589aa11ba29dc285075a14ea29fc12909a6326a29dc4170a75141e1258a108223093408844b5995a12d2251c4a309ab37246e8436786d62bf41b344b7886224ba1edc08f00a60fc4056850687031a3c4ba421386e6084a0b9c44b018215b4142815d07021cc41ed878503ea1da40b9430190261f92094c30115962a0c4e084b2820b3a5471386d111863aa471180c7020a245475c8ebb0f5204a425b84d48a7b01c4503453b807a1cb229bc67307ba1054299c51d099d135644583a91c7112e625c895888332b2c3e582b2875724ec49b43998c2a1f2c1cc433f88ba0b7c24842619532098419f438791ee1d0420c41fb83f613520aaca9113ea0552196c32d152104ae09583870a9904ae09583aa8a5f0fb43ea45138c4a16b413b4509901a272a272c59d03e6144a26fc4b30c29055630f8154899f33ec30a44cd9532140427244c98ed200241c742b385662b2c54189c1163912d61348cb51506134c64d8b1c85d31a9c1744331876e0fb435487d50661061e1348186894737b4542447f9bda2c0a237cded0d8911a64b984b488cf25cc6eb444d90b612d2224c85b1bad0c9668e8324882b347455542f585ea33ca1f9c2f519e9002e17a800a85b70b6c67943ed85b633d21dbc2db00150cd619a863487330cd432c4393866a33c2180c3010c010d3618086a085670acc300432b88de09ea031c063153108ce343832a83ef07dc59641eb83d608ca17bc3070a110b8623f8a98856b28dc22441e9882e11320f0ca43099107360f48392817307841a6407d817201f2091c1e30245063e44282f682b721cc43886388027218444c801282ab2a443f98414829b32d40aa8aca8133056c37483010d420b6c6938c19167605340c780990731056e0ad83010399056e64d82e505b6349c0ad82b5159e0b82174c6a905d10e6615a82e1159d0cc656782b485d3133415a42e199ea1f5216cca9319fa1474355426985661a8212fca95078209a2113cd270662063c16d83010d41088e5498cfd0a3a11b20aac25f05c21d6c0aa4213858a17ba0c7ccfd1526002c28e86aa82b7002c67a86a8829b30a412b8186827f0bac13b40dd87e20372070c3ed1521030622584a281771bcc2fb40a585b20c8a03ec39900f901c654c8309076e3a5454c80090176227c54a868f03a2391470380710c1a37246da824319ce0c0435082db19e630a460c8257030e02643ea815319320cd456b832510b637546f58a850d4e1aa435786c309b6386c71386d111862a440a6853901c2143430c86fb0002063c6568b2d0f02383c71180c7122a043c36d8d2702b501c603881f3152501c644d80c10176227c54a813f1476090c038889b018202ec0524071952201c40798222829b02ec44f8a95027e29ec51d824311362a64070855f08d2119c2a5856b00e61894548814d014a03020a6c0b3006200dc3518423099e2b2406c821281831bec42388b281770edc54c80e114aa02cc0fa87690fb61f743ef8a15029a11a429f854b0ad6189414a84bb108e1a5c01a80310182133c042842301761a8c109890e829b1de454c800901c2053437d800104ce0c242cc414d8ef21bec54c830914aa2a6400483b70fb61f743ef8a151526030442387690a3a33f46738c9905ca0b6c6798d091a3e1a9c3558d27159e0d6427485391d2a37240708e1b0d1e0c0434b8c1918520ba46da825703a20cd4522860d1c8a053455587d315c6137c5818e110d8a389c71180c70da2245419c810f0db6056a109c115045d056e0008c9915222a4c28e8cfd19ce14e470d86191d92063c656815b00ca38ec4458e9b0d1103064238a9112be2a5400380c1106a244c4ea82270e7616bc10983f28a331ba437b876f15211436366850c876f2a6400486ea844f221c14983c50402089c47440c987e2032452040e18a5e2a5434980e1110e0bdc1db40e18d1e14bc52a82970d26248448d8a95110e10ec48c8a37076e08e428c80e1131514be03d8a928a57191414240c5818a14d2294c67f130914960f9879c83af00240eb451f90261d5a28dc0071529146654a8a37106a1e6a091c1eb0972048a28bc043008218e228ac0f107e2020448743639c0e19fc1b1405b810a27e2016c02d00b61372289c5810012116c2b7450f90261ba43f4450b950e) (q (ReplayFast.packedGroup 6 0x142c152438f89b20cc218ec38f0639142e198830589b213bc18287a6863b0d8c26c831c89bf0cc426f83939d7a0c141c9400b85ea002a27fc3f30015133e1d583f2896f062c1f94415820a009c26784148963386c25841c58f16090c30581c489630e1c1218e23056d0c3e4a7830e84a71e3c12943258c1612da17cc309096107167038ab0830f0414192406d869a061c1f6837f06461abc567844d02c2130c7178e3107de03b4484806c802307dc0e28dbf05f1003e00f800f00210eae1a683ab084d062e25a826903150cd6761833489df3b0c4a644df9d8617aa26dcec106691366760894c89af3a7475644679b7e119a1b1cec906c51356764864a870b1a741c2446f88de0e12261c4db070912e634e86c8896f11bc3654323864629b2253cab914d90e662858e10870f2b1470842c585021f8a0a0c2c50281078e1c38a98829b0534549406f873201ba0aac1e302a9128e5188a4b1459123e1908311070111fe4508967145911b615e8326830f061c213443d9c3604a21b5c36b1445011e00e8046870f112c15c437194aa257c51b888714590dae5aa8a28864f0e5448b42ff8c1a2c62136c3231a090116446804504d9018e17f8062860b129c74a426d8cfe0dc2121caeb070d04a61218b26808f00640234005869a339c16d8c9902521f546778a91087a2cdc00287fb064d02ae16f830506d5020e041826d07d602aa0cdc56d03360a1222ccce719320c9c1ee832e887b339c339832486a32a4c67e851d087a2bba162c4f906120b141b98350805b01240168368887b32b421e4325966e14cc192443d9522326430c84de818f1c14063422d849a08b2087c10f0dba14e475441a78f66069a213c34d0a7d107645385d688370fcc3ea441986f2296a1fac2df092d0eae1d58128829b33f4297814d08d90f861f083e71549090e121867c879319f41af43b7816212da1d5c7cb0959061e15987cb030d0e6e40987e8863b0cc418e438b9d360e2a1afce3906bd0e4e3428ebe871f136436d410f821e1b6a1c5c10f1d650e1e7148e3e870b389c367437f876e1aa2005c00b0d510d8e77986e0866b3bcc34f43319de617620f5c43710261822008c0110a290776479838682ab07740aa412b86fe04aa0f2c1e503d5091e2d98246847708ec54941fb83f62a4a193c323066907360f181cc81731a4c05c432382520e4a036c00500d9061e0c38aca862b252c1d542f189b61b2a177c68f016614b2149c69315e50a0e0578284831b2a640c68327052506363b48a39113610f417e85d7031a25a437d83090ffe190454885030ebe1ba414142d993ee1902149ca93152205fc22d81650612001c22c86e9152a01ec4d681c70e7e0cb44fb8a0085071c74196426385920c520e4c5031335011e02381c884b7002c16c424789fe0a0a002c7550eb60012121c60d151506de011802101bd063654c8a390ed2063451285d712d21bea0cfc95f033d001600281b683c3250c0f041df927624d20c9c50b1c1d062e65a8418805333f40148a9282ff1da412141739c0e2c62091cac508fd046605987e280cf2ca403340ed9b7a03b2014cab90051041655c867281db119c25140e59532254c3ff40d38c1a2c6a066c4d71d92176a064ca9300322c1a063c887145d02465498cfd0a3a2b9a033c60d163100ae28e855c80533414013c51d07b90096066888a802b0c8c549400d83161bdc069846b001a1fa40148027052a00ac0128185195a349c5488a9319fa1f8c1918c9905ca134c1f687d5159e0cc461486191832095c03684691b7e119c26a87d31b92374423f83c9002a10c444d88130a5a068425b828504b6386c71386d11d521a44779870507160e3c56681731c0e339c74a8e0f0cc63b240ef40159c36389c368889b193230a454886191832095c03687d31b921a447798e4500ce391470d8c9918522a4430c8c1904ae01b43e986911de60e2c00a8a951c0e21f47078ec90209019e13d896f039a339c703851d1c1e198c06380cd1d92107200aca9113ea098a006c6f7005600940c280270052062c06981f5052a12ec3b480e508d62a445498d27195a32646148b1d0c320b942698ab919ce14dc28e8cfd0c2a29643e983ed0faa2b3c6df846705de11fc4b3833108d213544538ef315c6384471486d1001a0f5c00a86270846105c54a8e451d92109a00aca9307e2046c08c89cd0b2e16843c28a3b14f621e4064827f0da9003637b81850316034c2358a9115260a5425d8d270ed232b464c8c29163a186417284d31572339c29b851d19fa185452c87d307da1f545678dbf08ce0bbc23f833108d213540158025004e00a40fa80e515c6384471486d10ef60044007800d01da3b2412388a7152611ac77983d71c36134452a8e23152a0d8c71f83850ba6005452a829b0f1e13bc21b87cd02fe08fa00ac067086e24840bf801480cf262c04882f10cea130c0918a9308d6122c247823f0476153440980668247144c1b5843106f239142a6888b079a136440987c70fca1fa411287790a4e21f2076c2950976229c37b80d3030a2a443568123108e0ac452a8a31146a261c4c689830c76085c076829282ff122c28940ed82621e3a072c8a708d60044007800d10c21a5c1718a9306d6064c2898431086a0fd449a87c502fe045c07680e50bfa0f3413f839a85df37246e840759522) (ReplayFast.packedGroup 6 0x48420b8843124e02cc29f81e507f6027c01b8627022a046c0fb88350cca0f5c2d882e313d507de37d86b3054e2a4c0b381f30866232a04fc5bd124e24a420882990df6110441a8665013e17ca0f2c0b3163d063e01a8a9112521a44349818f03c30d5c54a40c7818e2a541ab892706d5073e08b88f0818f1a4434980c6831f063c13d86b303c9065e5488619195a32643478c291832095c0fb4029846200a408640c7946e031a036c6dd00d9047e54a8e050c160f2205dc7790175044608881ce81ab07d44e64035952602c42a1811f080a0bac13c80410b6e16ec1fc81e101622a541b88795006a137c4a982a10626035208fca9301621e5417b8505032e099c043811f0e8507862de831b0162105c218840b006a0e7c1d0838d0999077e19f85a883bb006400f8021037d075e184882a82e326f40b882b48387226c15841bb8536181c3c741b983420fc20d2c3d9005e202c33441a38ee208ca0cfc60d1561060e082818283332a4c2ce89cc832722a43bd8a22830f08342a687290889028e05180a112f106166da860d044e1b0a0c1cb37065d05ee673826905b612d43ea8cad1522326430c8b1d030d035e058841301ad031605f80c480db135c277839300d90556042827f0b16087a052c199037605ea00bca93002e2a6203dc451101e002428c85f4802f01ec00b86f708b60be200bc0a5004e005c54a8883127a1db43c387970fd102960a9807a81332ad4035407b95221ba400b87f30fd21da202ccdc900cd005e02c8a951106009c49e80171022201459984c50026078417981b9107a291c3b686fb0746149c23982d509ea07741e289cf0d8e1aec32a87890f0618ba035c60d0245018e30684b880b32ccc00b80270026131437d8153152205542b94017804e078440888051666005c54a82f3110620f45238a0d05aa07744f6832d08b6002418482b8802f01ec052845b0b3a204c01380090132016412382b9063207f431287490652005c0b180630a620c4c248806b02da068c0d2836106aa14aa02cc89b0ed207844028b33152205544fa86bd11a60cb434887150e7a1c1412c89bf00b2122443088df03bd029640888051666009c18d85bd03a22a5444181e105e620f45238a0d05aa07744f683890659026614884a880530a041cd4027953200a427c83090426060c0528027114a1bac0eb8a93126611844ab88430e62049467e8ea9031a120c305860d1c3602646da8cad1a4e10142a98c191c8a109c0e1841b159e11340c28183004e00a43758a99061203342068a90830b38140b084af01da1e2c48a86d30a1622347118ab11b921eaa014c1831532386c01380a5114a067c5498029014a060c01388a515320c24066814d152104663b482ed02320e5a0c1ca950306029401388a5029a2a420c1c0a51472009c45287691532107451289690df60c2431782050776082a0a6c76905da0e9408cc69111a503361de8204814b2a4c01385590dd6009c2ac8e1b153205fc17380291529009e0138a9281130d8c025406d89aa0334152404b871e0a92013c17f1532060c441860b06123aa40258e050ed228f44448719011201b4060814b0e621bac4ad8e1b0012009c175874880db060c0258e1b0051009e6da80991a4e06342138cad08362b3c226816107e230a45488027002a01b40768529032602343c58e230a762cac722851481131da440f84c680db1da437487f3167607e408c8a668053095c74a818d1832109c44187690e32182c184860d1d52381404c8db5195a349c01480410a020ae43dd8089001230a42eb834f0df633f420d88d315e609b45678c9b095e113422482ff02c21e2c19c8dc90f562ac47118b2b0a1622341af8e450cfa02c411b80a515c500a612b8e95031a32b460c84cf084e0d343b488830c160c247028db51a4e2a4464c86190dd21fcc59d81f9029a0c2c0148119185200544098acf01da14b4036852903261e2c10083391c462b8c36c8b2b14c2136426a82a5019a3af43d3835f1c3619f2025ca99061207ec0c1820507a2012c105818483f72a440c1804b0fe606120e0c1fb01e1012e110830903061da4447871905260704348869309920e4403d804a85272a4420682e68383281c0c1820b07a20c2410241858ed214f40e04183953205fc54a822106121da444d8719085600242068a910a021eec0e583df0a0201043b48183030a1d2407883b9052e0a4c382442b85ce2a52206c76911a60bb434884c885cf0c243b4889b0e321034215842305ce0ae428184fd1522121435e87f303f2234c04281190a2e204c35180d90a5a12a42974549956a0c1e3068ab083cf079c3224237882e0c1c11b42878dd2203c143453f953213cc276417b82f62a92297c313032108de03b88810129064624c82a102ba08da040c0810d1a0364140819088af010c496434f92d2115a100ca95147a2a84566865111f2080401e83790aca0d3a013ccfd152614bc0134539822e00f41bc8b0c8a6f136427785391d521e9a299c3d70b610b3e1678a9084db109c656886504d90afe0bb82be838730a425a8cad038609b613687c315510b3e31082ce8a5f12d46568a911932186458e8aa88383223c0e044df85be099a09dc6170e9204ea18ec4c31c461e2c461888d16560e2c29c831c866b135c36e833509be0a9228ac88d0ba6142e57486dd06c6)))) (q (q (ReplayFast.packedGroup 6 0x49e70d812682e3052413c89b30369041e03f810682d30e1c60c866282a300ac3d5414d810a0b2420c8a68807700ec08b81e6827b182c17840bd9c0a02f209cc0b30c4d04de21285fc802b32b400a41359c460112093c4b9070a182c0b94121806a391208dce071c36130a08ccc99096500ae5498cfd005503663ba8118814f0de40534073883e01ca038c2cd01b201c208ccd2707b9044e3ab87e503ea0a0415141059522326417284d30c3232b4259810506a1044618c8442821b2a4413c813d0455041e126821880e301c41ea4017802e046207dc017029903d600b876914e10316062800906c5007600d801c81d30be454c40e38b3a244206ec96d087d036621480268193063409c8135032a28ec25e40c799ce060a062c0c5054901460288708818b0cc400440bd9562024a05dc3790aa20a44144880c813f09cc04bc10d0a960c02004c0091531024e70d860b1559020643c8ade80f703c406e4073812a007600c801d0b610026549800880e321e40d2406d907e025c0f54069884609e4088406585ae32b469384b30829013e64c8cad1832049a004c3090011003e32e8115049a0ec41048080801307cc0cc8065152a02142728069073a16042ce845b0846002403886a300ee0084126800f031d00260328a950846005c272839d00d207cc2c0807315221ba4042859d08b6002403684cb00f6013c00b81f300ca2a5427288a5142a108c1ce80690b0201cc5488199075a027c4e5862305c6050405d407b8c5e0b141698b130bfa09bc01e8277030e058c04e8255093901de0c8828502f229e2036c54b10fd019670d860b00f6013c00b8ce703e62a440038077032e349c64c82e505b61f545678619195a1a3c0a8846705d211a430684b904ae01c47548c1918521474722845b001233f40cc801102461e2c48a85d30dd6001c30c851d195a1a3c61482571832004430580b30612183474a8a611b920f5c33183f1070e388c4468c1909da01b40328db5010e0d141a180d880ef01ec54886e90b3a07cc18480770192093443f823f0502058c4e3833301ee03ec0ab4077809e07cc03d8a910dd2066444380090612116c04f83ad0c4602f40f48141012628dc26580bb0fc20b1440983ad061202544e5853300ee0b7c07a81c0817707a431183ad143e286c04a89cb000620ac41682cb0f1e04da04fc437061207cc0cc853280f70024275404f83e6002417b8035152209f454a88870012013c22d84cb06361ba401483f7080e01ec336809f017609cc3bd8b3f018a000c415802f059608f2062c01704fa00d4548831b0dd22a54003807b0cda221c4a88a1b0cc21504235854b07f6167422d80c706fa0a7c06282870931031e18d815d06f901ee1fd831b0b3a116c1db807b02ba058c57d83fb080e0c6c063407b847e153416e849d02ee0dba027c31b0b3a116c00481d1016210c454a8483006a2a4400b81f30afe14940a3807b076e038c208804f018d038e0b18083049a066a063c1b909b901ee01483f700f611ac05d877b0a962cfc0a0409f943e17da049c32105c6272a044c1f3113607d40b782a902ca07c40f7833f009a09da025c59d011100a6549868f005208940fa8929016600d434987db0fbe012c1db8779143e0664195841707ae024a045ca9511ea173a037c43b12b1012e34980290ef21da43ef87db044a07d449480b3006a1c14195809f00962a540458413090e070c1db80c10125012e0148693097607d404f808b009611fc65683b7055a05a42a6404b84ae00a43b48ce70a3a00d454886191a4e326467e8c291832004474a8e1b12521de434982250e0a0cac22c82e505660fb41918acf061601bc52c846709760dfc1ac84690fbe1f6c0598a951c0e104c02c846f076e022c23f81c310863aa406a826b0f160ce40498021036e2b3455886d91c462cac53084db0095027e49480290ef21a4c1128705065612ec3ef87db016600d451b847f108603541db841707ae024e548828507e20a6c22b862681172a541db8085011628ec014876900fa00d45488085082624a43bc8693044a1c1419587df0fb607d4059854d043a0824049828507e20a6c0d38626812700a45078a3b044a1a4c25d87790fbe1f6c4938929124a00d414f844f012608d44c3821704a5024e2188705000228cc1718512811728ec54a841302e2100c1fd808b02d605d41b7408b87a60b42041c1ef011500a6063809f1526105c1888843124e02cc3488693039e04840838a9500fa00a415e82c30a9a1c140e5871701c6003c2d4818e8053041c54a81210166105c063809f15261a4c348843302360c44421892701d21a3c5498107152a1a4c34884330236105c1888927016600d454881150462023432e83e304ea020c2d2890100521c141fd8717012503a638281cb144a1c5c15a83d3080a0e541cb811309e613f407183e701d20f82089ca930166105c0e784330622044c13f8275152614fc27383e1001a16a41174113952601f420b81cf10720aec21081d30b520c4c0b1811302d612520c7c26504ed03a643782750575038e0e78a93050a08bc0ae85a9001a15ec48780e901c608ea083c09f0d261a4449381068243027c3498691124e02140838a948237027c4938461144a28dc54a8a9300fa254c0068030813f031c50c8035152216f4188818f0dd224a406381e108b6) (q (ReplayFast.packedGroup 6 0x108c042803d0dd20b142fe4005850a09ac14d8d270eae004c61483db015e01340048053011a197405880e51d5201b47228623193230641858db508b2001411381e10f5603b40e28ab103a1004e374866c801f226c0b2816f055205b400784610846067454a400f82da017c230819d01fe28ec53d83d302f205ac249400982de00e4004801315b203cc54c80dd001e000437d803f01122a4400b889b09f20c2425d803b00022a44374830903ba152c13987e5102614b405880c30692056c411403b875a29241848141083e02e402a8aae807307d40b74013802607d40b740139532003c0048453007e0224548801709f20c240f58038801f00fc0448a91002e2a6400484f900620c242d4800f028611540f58038801f2a6401885a9007e02245488017001213e4374830901e209dc14b82eb011e00ec0f58a99007e02245488009002e2b640b780dd113613e41848a95105210641008989001e05041d682850026149c0b586fb0eba107c1b6403b83d62a54414858d0832016c116879904fe09cc01d827505022a644af8a5503261434374881305220cf43f281cf0d260a141d1857507c100ee06588a280732a54042858d083206dc29a400983d6226c00481f502dd002601f80891532080451d81fd152a0214004809b007e02245488a99010a002437483090502025429c80390075026e10f84f1049200861848533012a10b421a85a5083100265488a990a1a257c374803f06120934046865d02de07d43b481eb152a226c04d837706ea01846568c9905ca2a4430c84ad09fe0fcc32e816f044614743b48ce719fa1dd459b835909d207d403f808d049a0fbc010895f1d2a1ba401f8dc9152a381c44d83eb02aa386c05d8a550402127c51d82b504e62af4693811900ca06f40d9809100ce14b42a485470011026e1f5815507c6295424f828104ea0f344e5881305220b8c3f288b3041d022654c83090a0201041a98373075a0fc403f861280bb16a427b8079027609da01fca9900620c244af8089113605fc0f58201152a28ec53d82c3057a00fc00d801f0496065443c822f02aa14d413b82750142023c12282910b2e122c284403f953207ac54a82bd0586226c1008a7b007e257c54c8031011207ac54a889b040229ec16182bd02fe28ec1f8816f0dd2017440987d70fba203c01d854d050a151429a852d013603c202ec05d0a7200e447e87e480bb1ba416183f1057a0c242a68285037e14d4104865d0a960cf41d9862705d6145c4a98277013a0b6201fca91021a010413c807a80772a641848539007a017401d80a5085a10d420f803f0696140c27984fd0e7218ea052ca9906120072044c1f50b52067415e8a9480630034018406180c22a640d0830905a20134165889b03d608040b78a9514760af404481ab014a0a3400c865d0a8a0ecc0af813e814b029413f80891136080453d8a3b03d62a5406e8a5512be0c24029818d13e2127c0ee88790a9a04240c38271000600f40dd871b042a140c11440a58112226c1008a3b03d62a5406e8a5512be0c24029818d050a0eb40848187000614e401e80a703b206ec38d8215085a10d439c81c880c32a6411b81c301f2001c54a8309015208140eb88a512be0a3414080610312057c0f786e9038e1cfc2d78a550402079c0218a3b089e0ff42a24061838603e400380a9114a2a5413f82750216075c042828d00a608040448a3b07a604bc2a68061011a0f32030c053025e01340c68285045e111c05280611002288211bc1c301f202a40eb895f000e2a5404288a500a6063452a82010112127c51d854d025e0f4a0d5c28d0496111c2278b0083430b2428d81aa825f0c24011802102d627a2054c95f000e2a5418488a500a60634054828104f2295410080dd0026079c0448a3b0df612ec20f83410342029c4e240a9914a0214026828d031a02a414c815f03de15c43be81088153257c18488a5031a0f0452a820101ba004c044849f13e21bec054824d030e188a084c30900a60eb44a386a51166107a07cc309051a014c54883a7021a140402082790ed605141a9808706e60eb418183f100f60234120841f025e03e408441c3856a070a11ac1310c7508ce7038549156a090c01284b1038108c609181ca84571014722400980120c720c9c0090325070e00481c280df0024037422580120cd210cc0090945084e004847e841b00241b5400d80120032105c00909f5080600482b082df00240b7419d8012067206ec00901b907fe004839683fb00241e541fb80120e420e6c009039907e600483e483ef002417e41f3801228b20f8c00912b107ae00484d083cf00244fd41e58012174207fc009144903e607c80ff06c904d65458134836f06dc1e941e1889a112409340bd817a2a520e9ce1b034d074671189150ba622340d241cb864a046a0e0c5d3034903666738a9319fa147406c41b78e521202069cdc901a5053e0f681b681c32a44070814f0b5d06e654886e9053e2a6c0d683f1008613020dbca9113ea1ba40ff82cf00ea053e079814e836b250449e8140834f18340e24135873204d20d2cae90dba0c14062419b9b92019a069cdb501a500ee0248539007611e2087c38b021e14dc0624199870601242168368831f29840b9891480af126c02b82bf06dd061e1d6883e830710dc00e40658c3201920b9c60b15f1) (ReplayFast.packedGroup 6 0xffc2d4802e808f001465680170066339c5488c9900ca14a47228dc90269010e00b854d010616a405b802e80730b0403e8276801f006400a80170b1a021454886e906f6203c13984130582003c08940219d520014656801719ce002c17a8c9905ca2a4430c84ad0faa0054549851d19fa1dd459b83591c0a00840d2806508d2016409e81730ba500ce548861919ce349c08c8090805f006454886e9002e051c05a809f050900867028a99002a2a4c0028a910c32326400b8ce7195a030470d8d270232019404880210126388c722811f15c6005c5488015111e2a642258a93146e1ba449e8087153e022c03a82810dd6256c2048405001a214c0a585a914d100866e48548803300145488619002e339c65682f519320b9425687d50966031c0cb868f04ae00545498c19185233f4232846700160d642348d270a3a004403581cb153200640b980291c8a24542e98ea9034a005469380051522186467e801719ce1a3c6148c9904ae32b460c8a930a3a004454c80291c8a3724049860d0cc60e1a00cc1eb0029005e00a888f002e00543b480190d261a440fd4019802a009c54c80f5006a223c31188030612238c0f182c70991005e07d8a90802b2a4c54a8047007600bc0fa8a99008e00643748017152a00540148032802b00842d08597005e1de43bd81f51d52011c67e851d0072001400c8619002e095c614889b01f6013c0bd8ce7152a16340428a99002a030454c401587e2005402183210a4e13e4164814d0bde09d413f880c8087210c3bc877b11362a64026889b0dd2259c1098219146a26244c8848d0c76010c0988423027224aa026c4bb0df624ac026897d068e0d04021830910f9013644d86e90432038c51a8989132208d2019c0b10b1a03041db8431012e0a12010ca99008e008406083f0804300bc0fa8a99008e006444d80fb152a1634042803308ea11dc25080cf045a0082019ca95010a163400b80190072147444d800501f6339c614817b0c32095c0278cfd008e3aa4017801503ea2a642258cad19322c7430a818b09fe12dc253835908d2386c7038033152a02142c68017003200e428e889b000a03ec6738c2902f6186412b804f19fa011c754802f002a1de43bd8a99089632b464c8b1d031613fc25b84a706b211a470d8e0701e6050c23d8d2700b2046c60c8011060e074c711804d0682149c25d831711c101367038a951b6a098c1ae825f0cfa0adc722821b038100ce10e822d04a2037c6938a5908ce0164093803308960ea435c81ad0e6e12644c081670ca900ce3c58c191852095c0088033060e388a019cea91656174c0d2888d1c8a0edc0c8401583ea00146568c29031613fc25b861919322c74253835908d2095c7038a950502152c06b8d27002a306406f8e4508ce372409380590cc608ca017ca9908963aa40238005195a005c614818b09fe12dc00c86190072326458e84a7113603ec0bd83590a3a095c027846919fa339c70d8a950b1a0214703820d0552014402982031a4e013460c8033002201640b0878b060e388c59585d3005e069408a888d01ae3912029c89b041a0aa454c844b008e001465680171852062c27f84b70032186401c8c99163a129c07d817b06b2147412b804f08d233f46738e1b152a16340428e0700a60a042a58c1901be11942338059024e349c0088307038a388c019802e80a73aa428e80390032005c703804c80671fe43f88a531c5e38c41d4803307d227bc21181b8805f3aa454a8b2b0ba606944468e45082602c4017807680a3006428e8039002e2a542c680851c0e153c026c005195a30a40c584ff096e186464c8b1d094e226c07d817b06b2095c027846919fa339c70d86e91532349c00a862f1832119c01486930d22004402c8e450e0a072c18381d303ee388c48a89891322174c10b89830a4622340d240478032226c07d8a950b1a021454c850703ea112c0b7820d10861cc201dc423001100e654a8279010a1a2a00cca95152209e4042868a802f2a5454c868f101e005c548814906761d6454040178dd209cc34788d3002e203c54a858d010a2a64270838112a20c840f484f905920abc0be882902ea02040fa8756802f1a3c54a8a99006a104c548801705922a5200bc70d002e100c2028a99006a2a4437482730d1e234c0428a75078200342884017901e07d43ab400f816e2b6c0fa8a74800b00145494007884613f42c5827f069606c43114005800a07d40c68a99051a001c54a80850846003c0b2889b07ae0c2400b8019003600f40d78117008e00740cc86a311fa14e41bc80730dd210d40ea81db03b2085428184fd0b4a0a7431d401780a60f5c0b2818d010a013414681f5002e15142a6845d02220b7c19f80ab02aa10d41508597017e2cf4406400f800e2a542118060800f223c0028a99001e01341eb8007035e005e0b2828d03ea15140d480d5011e032413b400f953211741304005801e2a64002810d06122a44280818104162a5421183a7028a06bc142807f04f201043ff845d00f500160b28a99000a005c54c800502ca02cc349869100a2226c14681ff05520cfc2d48158802f004c0b7851f067e056402685a88027226c15440059532001c54a8085001e0014059868f0d460a0a002c00f024a2a640038a950846381c184860d031a147470d889b1b92001454c8007152a))) (q (q (ReplayFast.packedGroup 6 0x7d4108874d0029007670387ad1c460ce46e4860d152600cc571867d056e08cc0878e4506be0edc03e846d04d6065413b401b9136372414a80011b6a1da400780051522186400b8257152630a402781f500163a54656895f03e207ac51d8a951c0e00ec21187ad032a00fc71182b5006604a41e08ae30023043c722802480030014656825b0ed2339c17a82231526147467e800f1522326417284d30eea2cdc1ac8619002e095c614804f08d21ba43bc877b0016149c4fa801b1d52000434989a70172187c6e480551536107c0088a99127a20f4184828b10e9004670380670a46046c6e48a931d2a386c3c583390046388c019854880031de43bd84630e0a12ec34b802d09761a5c3bd87050ef2118c2938a99000228dc49e81f311be2064014893480031dec3bc852700161c1400b8a930656372425d869708c6006c0028cad04b61da467382f50446147467e800f1522326417284d30eea2cdc1ac861904ae30a4027846903ea3a5454c8e0700ce046c0008005195a096c3b48ce705ea088c549851d19fa003c5488c9905ca134c3ba8b3706b2186400b82571852013c2348dc91c0e019c08d801b1d52002c4fa86e91d2a10c420f8e1b1c8a1f6c60c88c300ea260c693803303da004433185490a46074c33f867d056e0094341801c80030084171883300022a444fa831b076e01f44e5851308be058c2f9849701c605dc51d854d029e14d43e08228804339144618e1b1b921da400780051522186400b825715261474614804f195a339c17a822319fa326417284d30eea2cdc0338c190a4215241218e230ef61de42938705065612ec34b801b1d52003c54886e91c8a24540108e2f1c62242446887db00e900b654a8a3703e6236c18640239d2a2cac530810f0dba22340628e4509b20edc54e4021911a069200fc67d1a4e198a00eca610449006e0078a910036002c41e81e51356247a00dca9512be27d43bd87790a4e1ba40fa889b074607c410c830f0d26187c51d8a35062a12fc0704017802e1dec3bc8b3f002e1dec3bc852707021dec3bc80170a4e002c0078a910346259c54c831b0d1e229c54a89b10d2e0b8c04386e904e62a4c0fa801b01d6035a00dc36506ce10bc20083fb00e2162c17d812b104d005e0058017152a0014656825b0ed2339c17a82231526147467e800f1522326417284d30eea2cdc1ac8db5089a38143058e1b02c23a5406981730672019400cca950c16386c70287ad1c462cac087811f00662b8a00bc769001e2a4454980170036008c12580850dd209cc2b881f50146003c54886e904e62a4c0fa8a99003200dc00e80e701de091200ec01d084602140078a910dd203f4576846a803b06a404781030202123c13b81568033108c04285fc802f108c0078a910dd209cc54c8309002e0ff41f88423010a034200bca990ed2003c54886e904e607d401e801588460214549857d07ae0a142a681bf0cba02340aa83cd07c60f0c1448291041d003e54c800f006a00541908380802b003c54c803509c2005454a8a9900820814211850103ea1da413c8a930b2601a42b183c30cb90056007868f153200d454987790ef61da40fa84e30612005410283cf00d100563bd800f0d1e2a6401a87791b92138c0c28769024200146568ce705ea088c549851d19fa002c74a8e0507561dd459b80d3027a230c0b98915021e024c3d68d2707b9003e3b48a9304f207d4007801503d6003a00aca950846164c004400f800a32b412d876919ce0bd41118a930a3a33f4614818b0eea2cdc1ac8a990242002c74a815301b22a547028469033604f4461800d15320c241eb8153152a28dc4478a930f2a010413c80350ef207d41f8800f086e2b0400a835b00fe04dc1d74015875a1c0c0558931126a03c437d823901b5003e1eb83f106122a4c00e85330a9a22740468333079a03dc0ab400d9d522a4c00d801f01aa2b3436c818f0095002e54c83091532005c0058a93001a0064017800f002a03043ca844b04f200d44478a3712d225ec4b386fb007211c423e82a108720b7c0108807126216a413b843714d202b40164039829209e44478171020e06d4403402f863e0b8200cc00d15262a64225801500321cc451b84aa80330054447801700162a4c00c8a99001a030413c81b5050a00bc3bc803900f202b442b40399532002c54987950c4a005402482670002055c37d83ae805f067400a40219532002c01a8015111e04b200cc14904f21ff408381f51219003e225805d02ba12941fa400d83d60052005c01503d6002c54c844b002e0054549851d19ce001465682f519320b945488619095a1f5467e8775166e13e406083090dd6256c70d80650066003430584671b922ad404c8173122a2cac722822b1c460ffc0a5819f1c0a163416484190085002e0108ea9000a32b400b8ce700160bd464c82e51522186425687d51526147467e8775166e0d6454c8065006611a42338e1b005e00543058e1b002e2a4c28e8ce7000a32b417a8c9905ca2a4430c84ad0faa33f43ba8b3700ca00cc233800b06b211a469380210b1a3aa400c8a991b9203041848ab50132018c0d385d3034a003c6148257083e007430680310a9a020c01c8e4502d2024a017cdb509f20b2421183090a52098c157806b0396069c2e981a50b1a2a4c54c80c10c1a1bac02382c10812) (ReplayFast.packedGroup 5 0x25a40e686fb061208344218461152628dc20f830d11f6197402b828f05be16a2004cce7000a0412001c6e9081d00063b48a930a3a00146568ce705ea088c67e800f1522326417284d30eea2cdc30c801704ae30a402780011b6a112412d835908d237243d5860d0462048c0058e95000636d46e487ab0c1a0e1c0198ae28007090c19c800115320014656800b1d2a07d43b4800f002e2a4430c825715261474614804f1b6a37243d58ce705ea088c67e8c9905ca134c3ba8b3708921834091825b06b211a4118801f084600c43bc800d08c61dec121800300de07ac004803f14760ad470381951c3600cc1e08e2315c610f400840038ed2003c0028a910c32005c12b8a930a3a30a402780011b6a37243d58cad19ce0bd41118cfd19320b942698775166e1124306812304862a640058e9503ea096c1ac84690462006c00f80310ef60034382877908c63aa470d8e23003a0014656800b1d2a1da400780171522186412b8a930a3a30a402780011b6a37243d58ce705ea088c67e8c9905ca134c3ba8b3708921834091825b06b211a4118801b003e1dec0068705146e182c25580230006005200ec01d147600840718014803f38143d682430672006200dca99005239143b4800f000a2a4430c801704ae2a4c28e8c29009e00046da8dc90f5632b467382f5044633f464c82e509a61dd459b84490c1a048c6938c1906ba0e1c12189150d02002c74a825b06b211a411888c3008a043a006c0010c1a1da4549851d000a32b467382f5044633f40078a9119320b942698775166e186400b82571852013c6da84491b921eac09181d311361da4549851d000a32b467382f5044633f40078a9119320b942698775166e186400b82571852013c0008db50892096c1ac84690c1a37243d5823115320c2434986e900163a5419c8019010a108c00683b7030614e408b892b0e7e23f4099400d95320014656800b001e005c3b48a910c32095c549851d1852013c00086930c1a339c17a822319fa326417284d30eea2cdc6da84491b921eac091825b06b211a41188e1b1d2a0ce400d8ea90032007c3058a37010a0f5c44d82950dd207d42a68015097a165c2d080250ed207d4549854d02aa108c0428309079e0efc1e3810b0f7a0bac32e886f04ee0a1400685711c8a09d4218884e804b087c019828115c6186c1c38e230045007e74a83391b920a5412b8c2915221ba430c8c990ed22a4c28e8cfd19ce07d470387ad1c460074010801f010a0a54717826b05560ed430d82eb04420a0412e401f9656043c1af8c19003d0086211800303ae008c1e18e2e802b1da406a8a9900020c240078a910dd2)) (q (ReplayFast.packedGroup 4 0x5bc0074003801a000c1038a910dd2021435180b3084600041f8828515da1fa440982ef1525000e0028cad004e339c17a800d010a108c3068a99061237240c280010006381c018822311360834421800b1d52003c1eb83f100122a6400583d70062000444d820d1086003c184800d1526108c124824f049a1f342a68533075a00f40cc8435000e1b52004c01108ba0af419385f91c3608144158e450e0e05840048d2700662b3c2338ae3013208ca008ca930b5208fc0b180f115da18ba007ca9302ba077c4e6400b800205ba001c00115320034005846d033a11841848003111e08344218a9300620f5c57885a90239002e0008027000a002c0ce846115320c240018a930a3a32b467382f5044633f4006860d1b9206146da8e951c8a095c00780010cd9003e614818b0eea2cdc3388d2700561eac091800f0612033407482eb04421d22007c1cb1522326401988c30c322b8c60c838704861a0448a8045021d00360078a951c0a00146568173001a034c0138ce705ea088c6938ace801f00140058a95153218347028dc91d2a386c305800d1b6a009c0c28ce702c20ce40088121122a043c6938427001d00460058e95152a182c7028e1b1b9206140b08339004e001465680090031003e0a880bc801b000454a81f915320f5c018888f033a) (ReplayFast.packedGroup 2 0xc006800115320c24211803107ae0214549889b055205bc00783f1000a0934003800d010a108c00080b3040e0bbc576850f1521001e317801105020b7c4e583370bf9001654c803100020034549816f11360aa400780850612000c04a86a300e5000e54c803100020f5c0018a930026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4080420088040000840800010000000000040800040a00004200000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4080420088040000840800010000000000040800040a00004200000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080420088040000840800010000000000040800040a00004200000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 58, 77, 79, 86, 103, 110, 156, 175, 182, 187, 206, 215, 219, 229, 234, 243, 250] 0x4080420088040000840800010000000000040800040a00004200000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 55 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j18.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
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
    exact (j8.mp hpred)
