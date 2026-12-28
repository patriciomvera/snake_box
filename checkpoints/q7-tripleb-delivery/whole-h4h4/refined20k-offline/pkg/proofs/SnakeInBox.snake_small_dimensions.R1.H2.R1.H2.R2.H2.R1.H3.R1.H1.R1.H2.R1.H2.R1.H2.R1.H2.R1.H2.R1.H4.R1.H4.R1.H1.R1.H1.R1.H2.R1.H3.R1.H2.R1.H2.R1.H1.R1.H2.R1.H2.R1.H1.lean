import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2bd)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xde17c2784b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2844f897) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b21642b849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16224447889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23646a859)) (.fork (leaf 0xf61d439863) (leaf 0x130830))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xde13c1780f)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec598ab)) (.fork (leaf 0xe615c29813) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15623c45883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43582d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c470881)) (.fork (leaf 0x1822844f821) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19231c62889)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc5a899)) (.fork (leaf 0x1a214427849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043c861) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x110a1f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a632c61883)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x123816))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe618c29833) (leaf 0x106605262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde19c17827)) (.fork (leaf 0x1622b4558a5) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xae14c23817) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x19a2b44680d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xde19c2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a23346588d)) (.fork (leaf 0x1021842c821) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17a2844e88d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021e42c839) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762d4598a3) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b635469853)) (.fork (leaf 0xe21a433829) (leaf 0x129822))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x2023045f8bd)) (.fork (leaf 0x1b617c2d84b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xee17c2c857) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2744688b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b235c63857)) (.fork (leaf 0xe21bc3584f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5702e)) (.fork (leaf 0x14e29451883) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe17c2781f) (leaf 0x12681c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x134838))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c456831) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc214426811) (leaf 0x11b806))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x15224444809) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf61ac3184b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c22844f89d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1742681d) (leaf 0x124818))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15a2ac4682d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d45689d)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3ac718ab)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021c437851) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x15222414809)) (.fork (leaf 0x10f1a5) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe61ac31823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1e639c718a3)) (.fork (leaf 0x10817b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ae35469853)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1b617c2e85b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a224446889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61d439863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xbe1642b853) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13a2444688b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1da1b43584d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x87)) (.fork (leaf 0x1422744c821) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d232462889)) (.fork (leaf 0xbe15c2781f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee1cc33857) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda14426845) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f22e45b899)) (.fork (leaf 0x1a21c42884f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14624c41803) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b235469895)) (.fork (leaf 0x1d61bc35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa25449815) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ae15c23817) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3ac658ab)) (.fork (leaf 0x10e18d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3346288d)) (.fork (leaf 0xd619c31823) (leaf 0x12789e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xa213c26811) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2022043f87d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d21a433849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a625c49883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62b45588b) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45d89d)) (.fork (leaf 0xb215c23817) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae34c63897)) (.fork (leaf 0xde1ac3382f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2102202402803004)) (.fork (leaf 0x1c62cc51883) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d63346588b)) (.fork (leaf 0x1021842e859) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1141df)) (.fork (leaf 0x1021e43a869) (leaf 0x110619430))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe616c2b853) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1922a444809) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba35462895)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc78881)) (.fork (leaf 0x14227c4c821) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca35462845)) (.fork (leaf 0xc217c2d84f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4778b1)) (.fork (leaf 0x115195) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1722d41c835)) (.fork (leaf 0x1da2b45288d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc21642b849) (leaf 0x120890))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11018f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23646a859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a233464851)) (.fork (leaf 0x107163) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d639471863)) (.fork (leaf 0xf61cc3585b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62ec59893) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x63e)) (leaf 0x17e2e45b897)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d639c71863)) (.fork (leaf 0x10317b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce19c31827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b21e42c857) (leaf 0x121812))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14224446889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1e61ec3a873) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe616c29843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1962ac45883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x85)) (.fork (leaf 0x1822844e899) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a232462889)) (.fork (leaf 0xbe16c2781f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1dc39857) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(finish h)⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1a21842884f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14622c41803) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b2354698c5)) (.fork (leaf 0x1d61ec3686b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023f4768bd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c634c61883)) (.fork (leaf 0xc21742d84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b45588d) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ae15c29817) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3b47586b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x19a32c4684d)) (.fork (leaf 0xe61ac33863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1422744681d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1ec3986b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da394628a5)) (.fork (leaf 0x1021fc3783f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e635469893)) (.fork (leaf 0xf21a433849) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b617c2d81b) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16625449883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61cc31853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ae17c2c857) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15a2744888d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21bc2782f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6604c)) (.fork (leaf 0x16629451883) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c668cb)) (.fork (leaf 0x10aa13) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e440879)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1f22e45a899)) (.fork (leaf 0x1a214426811) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce38c63867)) (.fork (leaf 0x15226444809) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235462895)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844f899) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0x10815d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2b45288d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de3ac658ab)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021c434831) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x102145) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2c43883906a0cc19031842) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62dc59893) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 33, 113] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16e2cc4b837)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021f43a86d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x10d1bf)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xce595242))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a228448889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61dc39863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xee15c1b817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xb215c29817) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2444688b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x4f01e)) (.fork (leaf 0x1c22844e891) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d234464889)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e638c59873)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1cc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x20238440861)) (.fork (leaf 0x1822c456831) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45b839)) (.fork (leaf 0xc214426849) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x18628c41803) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14227c4e891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45a89d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13e2444788b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c6a899)) (.fork (leaf 0x108a0f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b452825) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe619c31823) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2744681d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762dc598a3) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc214427849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043f861) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1e635c698c3)) (.fork (leaf 0x107169) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be27c4781f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a631461883)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61ec39853) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec5588b) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ae17c2b853) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1d239c64869)) (.fork (leaf 0x15a2744680d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c63897)) (.fork (leaf 0xde1ac2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1021842e821) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2844e895) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e434859) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2d459893) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1a616c2b853) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c638a7)) (.fork (leaf 0x15623445883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844f891) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xc217c2b81f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16e2644b893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21dc39867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x20230440841)) (.fork (leaf 0x1da2b44682d) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1b21842c857) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d638c5586b)) (.fork (leaf 0x12223c46889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235464859)) (.fork (leaf 0xee1d439863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e234466851)) (.fork (leaf 0x1ce1a433863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13683c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x16a2cc52835) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2bf)) (leaf 0x1722dc59837)) (.fork (leaf 0xbe13c2380f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d639c718a3)) (.fork (leaf 0x102a03) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1be2844f897) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21642b819) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a224447889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b23544c859)) (.fork (leaf 0xf61d439853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1a61cc2b853) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee39c63867)) (.fork (leaf 0x19623c45883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x5)) (.fork (leaf 0x1c22844f821) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a232463889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21dc2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xa213c2684b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 7 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc214427811) (leaf 0x11a804))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12622c41803) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61b435863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c632c61883)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123896))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2744a893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ae15c29847) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1de1bc3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x19a32c6288d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2023846e8a1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762d459893) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2dc4b837)) (.fork (leaf 0xa213c26849) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21c434867) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x2023045f8b1)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x12e25449883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61dc39863) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe1642b817) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5d03a)) (.fork (leaf 0x15629451883) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1be17c2781f) (leaf 0x12689c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c4f85f)) (.fork (leaf 0xee19c2b837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023c440871)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722d454839)) (.fork (leaf 0xe214426811) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c638a7)) (.fork (leaf 0x19224444809) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d61ec35863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c4e821) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x124898))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x114a27)) (.fork (leaf 0x1aa2744a815) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b899)) (.fork (leaf 0x1021c436851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x19222424809)) (.fork (leaf 0x1161a5) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62dc598a3) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee2dc59897)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021f43d86d) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2844f81f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1b61742d84b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16228448889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xb215c29847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15a2444688b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe21b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x4e01c)) (.fork (leaf 0x1822844e891) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b234464889)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xee1cc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622b454831) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [89, 75, 123] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1722dc4c839)) (.fork (leaf 0x1a214427811) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de3a473867)) (.fork (leaf 0x18624c41803) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba354698c5)) (.fork (leaf 0xf61bc3584b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x14227c4e899) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1aa334628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1da3ac6586b)) (.fork (leaf 0x10f18d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x10716f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1da3746684d)) (.fork (leaf 0xe619c31843) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62d459893) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1a21442784d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043f879) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635c69893)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17e27c4781f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19631461883)) (.fork (leaf 0x1b616c2981b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x105603262))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7a0d416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe15c29817) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x610a212422843084)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021842e851) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x116a2b)) (.fork (leaf 0x1021e43a859) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec598ab)) (.fork (leaf 0xb615c29813) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x11e23445883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3746a895)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844f891) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce324638c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2644b893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d439835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2f45688d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21642b819) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d638c6586b)) (.fork (leaf 0x11318f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61dc3a873) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c234466851)) (.fork (leaf 0x10a163) (leaf 0x128820))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc3583b) (leaf 0x115623444))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722d4598a5) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc53897)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e639c718c3)) (.fork (leaf 0x104a07) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b21642b819) (leaf 0x121892))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16224446889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1101d9)) (.fork (leaf 0xea1cc31853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1762cc5583b)) (.fork (leaf 0xe616c29813) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac2682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7)) (.fork (leaf 0x1c22844e899) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b232462889)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba14426845) (leaf 0xde1ac2784b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822e45b899)) (.fork (leaf 0xe214427811) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x18622c41803) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1d61b43584b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc21742d81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc29833) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1da2c4568ab) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ae17c2b817) (leaf 0x11f80e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba3346284d)) (.fork (leaf 0xd619c31843) (leaf 0x12781e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da394568a5)) (.fork (leaf 0x1762d459833) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16e29c4b837)) (.fork (leaf 0xe21442784d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21e434867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1b616c2984b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16625c49883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc31833) (leaf 0x131832))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45582b) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee1642b847) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2744888d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be35c698c7)) (.fork (leaf 0xde1ac3384f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x79072)) (.fork (leaf 0x1662ac51883) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b63346588b)) (.fork (leaf 0x1021842f859) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722844c889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x106a0b) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023f44087d)) (.fork (leaf 0x10e1b1) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xb615c29843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x19226444809) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023fc7e881)) (.fork (leaf 0x1c22844f899) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354668c5)) (.fork (leaf 0xc217c2d857) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d439835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf61cc1d833)) (.fork (leaf 0x17a2b45282d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x120810))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3ac6586b)) (.fork (leaf 0x10d18f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23646a899)) (.fork (leaf 0x1021c428831) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x109145) (leaf 0xba1340e80d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x101163) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee2dc59837)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021f43683d) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b635469893)) (.fork (leaf 0xe21a433849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1141bf)) (.fork (leaf 0x1b61742d81b) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a22c448889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61dc39853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ae1642b853) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2744688b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be3646b857)) (.fork (leaf 0x1da1b42682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5602c)) (.fork (leaf 0x14227448821) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e634c59873)) (.fork (leaf 0x1422644b889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc33857) (leaf 0x10e615428))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xee1cc33863)) (.fork (leaf 0x1622b448831) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe214426849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13224444809) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea35469895)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12b826))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023fc778df)) (.fork (leaf 0x1822844f89d) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0xc21742681d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2b45588d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45689d)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13e23c4580f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c43786d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1322240c809)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac31843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2744681d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762dc59893) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe214427849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043c871) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e635c69893)) (.fork (leaf 0xf61bc3686b) (leaf 0x12a824))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x10ea1b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a631c61883)) (.fork (leaf 0x1b616c2581b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39833) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xee15c29847) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2744680d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d636c6584b)) (.fork (leaf 0x1021842c851) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021e434839) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe615c29843) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de39c63867)) (.fork (leaf 0x19623445883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f460881)) (.fork (leaf 0x14227c48821) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae2644b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21dc39857) (leaf 0x10c611266))) (.fork (.fork (leaf 0xda13425845) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf21642b849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d632c5586b)) (.fork (leaf 0x14224447889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1101a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a233448851)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ba36c668cb)) (.fork (leaf 0x17a2d452895) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ba168c92305a10c767e585d51f990c6e5a988810fe2213a18ccb9f044d0c5e5018a0102d90c566c38d9c862737441668dd2827704ec5a64311822a04b40b6430f8ac2102a093c7630eb5046608c81270e490c367d6818b1f5d0c2e09e8b4c826f2d345c3813686133b1476c43079e72062479d43039f9e0c0a182c55d08110bbe1778fd886070bbc7eb430194aa294c5b142ff96122c045b142fd8b662ecc2d442fb9612221459a42f98f2a2a1a17bc76702e10bd62ae840a85e7095c2d742f196a2157415542ef9fa6063c7ea42ed8ff21fdc0b642eb8fea1fcc0b642db8f2a2a1a115c22b16a10b4e6e882d31ba50b46490816c856b1fc45ab42b3831e178a158c5ad16ad0abe1d483a302d50ab65778ad2855708945a842a592d20a92154c9ab13462d8a153c445088e05aa152c96d02e10a8e0a0814302dd0a2e2e680a7056d0a265dc8800850f17342d44285916a295c50d42839206241c0b6427f8b5209f6220843f02d509ee26284d304f324044cd4273882610640b742719fea40120e5c1cb1c7109ae0e58e3684d3072c71a4267839638ca132c1cb1c6106960d28d4884bf06946a3425d834a351212dc1a51a8509460d28d40835b06b469d424f835a34e2124c1ad1a6d091e0d68d34848b06b469941b18362347211fc1b11a3508ee0d88d18845b06c468b421d8362345210bc00b1a1907260e48cba842b072465c420b839232da104c1c9196906be0d78c9a836b06d46454207836a32220dbc1b718f906ae0db8c7a834f31b40d381ab18bd08160d38c5a83e72d143b741f1969219ca0f6cb490ce107a65a2866283cf2d3405484c90265077621d816a83b70e2c20241d78e761cf45b141d582ea1a9c487869a83a704dc5a641cf9c9a0e3472741cb9c5a000471741bd84422d420d9c05f16a106c668881771a2506b66978d31034306845a841a99a3e2e7469041a59a7a05ec69f41a399fa33ec5cb8cd2801732fc00581c5039233dc0d18cab1976332c00581c9035e33dc0d18cf919be33846698cc71972072c65441a399d2339c6508b8b1945002e0e781d3039232f40e28caf037a327c0da8c91036606940d481ad0362068c005900320023082005c00b185d068e0d18c3c836306c462341ad835a31520d4c1a918c906960d28c74836706cc64141d3997e333a0e7c1c9038a06bc6718ce519a632fc6658cbb195a072e64d8c93170a32520d3c1a7189205cc62541a7834e31320e4ccb102f232ca0e2c1af037a32720d7c1c5039206bc0d581a718de31c46348c5d18be316462680f7189507260db8c7e838b06d464641bd837a06dc0d98c80837b06d464741b798ee000c63c41b5990a05d464341b3834a06bc63941a58352069463141a9835a06a462941ad836206b462241b1836206cc8008fff183d06ce0058c2c8363068c61d41af834a06ac63041a58352069462841a9835a06a462141ad835a06bc7ff8ffd183906be0058c2a835b068c61c41ab834a069c62741a58352069462041a9835206ac7fe8ffb183506ae0058c288353068c61b41a7834a30fc0d381a91ff23fdc60b41a9801630920d3c1a3186506960d281a71ff63fe460c41a78016309a0d2cc3503472d1c618400b9686308a004c00917b2002a0cbc00917ae002a0c7c00917aa002a0c5c00917a6002a0c4c009179a002a003c009177a002a002c00516e6001a0bdc00516e2001a0bcc00516de001a001c00516da001a000c00116d6000a0bbc00116d2000a0bac00116ce000a0b9c00116ca000a0b8cb49168a2d7a0b7cb4716862d720b6cb4516922d6a0b5cb43168e2d620b4c00b168200220b3cb3300150596598800a82b72cb400541579656002a0a9cb27001505464f1800a829f277c005414d9192001a0a5c897001504fe44a800a82632244005412f8f0e001a096c755000504ae3a9800282531b5400341278da6001a092c6d1000d048e367800682331b3400341178d2e000a08ac69500050436346800682171a2c00341098d06001a083c681000d040e33f800681ff19f400340fd8c8a000a07dc643000503e6320800281ef18ec00140f1800e18d400240eb800e18c400240e9800618ac00040e7800618a400040e58006189c00040e38006188c00040e18c26002206fc60f00110376305800881b3178400440d58bba0022069c5730011033e2b880088197137c00440c789b6002205fc39f000902f61cd800481770e6400240b9872e001205bc395000902d61c9800481670e4400240b1871e0012057c367000102b61b28000812f0d84000409586be0002049c1b50009022e0d98004810b06c40024083835e0012040c1ad000901fe0d5800480fb06a40024079834e001203bc17b000101d60bc800080e705dc000407182e20002037c16b000101b605f800480d702f4002406981760012033c0b90009019605b800480c702d4002405181660012027c0b1000901360578004809702b40024047810a0002022c081000100d603c8004806701dc002403180ea0012017c073000900ae0368004805301ac002402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3a941e6ce8f0713073c73d425d9c92097212dce4704b509267228248870f390412341cf84ca0e1c1c48e3f039e39421c4c3891cbd0e1e1c38e6c839738340e5422d9c1208b2110ce0704410e3e701820884cb136c132838f1c020f3470a438f871e388a26dcdeb09b3375426bcdbf09ab36ac269cd9b09a336141bacd7104a308746ae42459a02081210ec37d06ea09441228d2319fe08721bac3751a9d0df66758271998233520d5cc590355085662b81aa839309c40e482151fd507260e48ff284e309c41be82151fd10df60e48ff0861b0c347d5837d1f410c361868fb487230e447d4837d1f3d0e461868fb286ef0ddc7d3837d1f390dde1868fb084d709ac1c18f3684d70c1c7a2426984d20e0c79a4269860e3d0a133c26707063cc2133c3071e7d097612e8267039e3962133c3891ccd09761c38e7484b7096c12e81cf1cad09761c48e6484b70e1c73942498492096c0e78e5484b70e247314249870e39c2123c2470492073c729424987123982123c3871cdd072e0e58247079a3872123c38f1c5508b6135822d079a386a116c38f1c5108861348221079a3862110c38f1c4d08261338209079a385a104c38f1c49081e103825d036e349c124420786ea354a102c20504b6091c1168d24840b0dd46a841ab841208841bb8207035608141c841e19e3a26bc78d41df83be2d540f0808b068509fe5ab85cd04fd05f60bb81d1033205f2267c1750d421a6a266c1750d521a6a0cbc1971651021e0ba808d010d0db6000836c897b21245a9436982ea0da2093c177024d05460ba815086a70d4c5ab433f83260cfa17dc1750d35002600482fa896f0d5c445444396ae110c143413d8fc60752018cb4d006200a409e44b588ea2e2423744b383f62e6c0fe4137826e04ea08cc119169912b64268b52818305e406044a78b622d5a24fc0071131127600088a68317062c55d4499831e2c7224bc005119d124e0cb8610891b213c5a9446590962d4a231c1790db50dbe000836e88bf05dc0be41898312138a22ec175010d0f961f28b5488af05cc0164227844e2d421f1c3e316a90e8600283a0837305ec0dc4455831615e2111c22316a101ee001807a88a705dc3ad435d800e0d721f6c3ed16a90fae1f58b5487cf0f9c5aa4451832e2ca2227cad916ad11360048b34888f2b445ab444595b62d5a21acad716ad10ce5698b56826b04d45a6413382662d32218c5ab16ad10be3928b4c885705d434d44298e522d32213c721169910963938b4c883f1c8c5a6441d909a2d4a1dec84916a508ee00486168417143c28a8b60836f08ec1058d051a0e33f467d81a30292339c6768cd7197e06da105c3bd041632fc0db8cd9198208241108377040e06ac1c8820518ae2de462c43bd8416334c66b8cbf036d0d7e1da83bd02d5036e5ab8b0d0fe20d7a06bc0db01ae05aa201cb5103a206640de43fb96a2064c117822a827304e45a643f3880a10241bf803302dd0e461c88c6a86f30de47e443ef86f23f1a105c20b19e50dde1bb8c968443088465243e9955a2a1a1f0c0a9069e0ada1efcfa315623e921eecea108363a8a1edcdd1104a374a1eccef112de3bca1ebc357099e1c7c09a43d596aa0f9405b83e687a3237c1db8996879b384c1ab8e108793377c6f08dd11ba637145dd8dbc878f0fa45aa43c582222e3c08743c3935e2d541d383e487772d541d7c3ed16ee0fa21d5c5d301420ada114c22916a10e7e154899a873b25ac4b38b6287370b1415f43998aba070429e43978f221e640b6435796a60e5c1ab8b50872f221c5a643958d961c8217ec2fd16ad0e4e0c38322842f061c19581f8838b1e6c3ce816c836305cc32341af921e242c0b641ad9d4210ac75141a9933230144ca41a5935e2d541578342801706a41c981a5035a06d469681b1001632fc0d78cc7042e068c66d400b842e068c0e28cdf19ea002c687439386ea355a0d4cd6b1ad20e4c0d48d5a872706d4694824f04be08fe1ba8d54836b08fc1c9820b19ea06d40e28ce08727342c1058cf119ce33a46848cfd173233ea105c1b519ba32fc0dbc1a7198506d60d381af1991069e1058393072a06d40db8391034d0e561bb8c9887270884653439196a231a40308c66871f387c0038e208713396c0028e5c870f39a446f8e6a87073cac2658f2c86fb2d547cc854f1f350de67e283551f8508567f281971fcd07267f680091fdd07160d78ccd039208840e28caa835f08541bc8377035d0de61108ca886ef324c0488c9486eb352c5a9879f1a990dce1648297011d08965a8823300a60aaa110cca10156328a03ecb51044201f4112436d870a0ed41b7436b96ae24341a94369922a1a9434d4367943a2fec50f4365857e0adc050816f05aa0b3c5b0436380fe0d86050816e86bf2d5c5688c0715b1077621b81dc86b716bc5ab40b588d602d4238435993ea27dc0b6435595da16ec5ab425584a609540b5435395d227b456d434d8a7e150c5b0434b83820d260c2822f03fd054e16381850535054612a8086829705440a5815316c50d1e27884ef02d50d16265840e82472d3439181230e410d0e13983e6867f0b1c15f407f856e0af403f833b859205ba19ccf7914b63dea199c97d130605c2192c003049a033c03d4323852a2e0c14c42dd9ba20b746e9432196a20c142ae82f1080a0884059831f80fa)) (q (ReplayFast.packedGroup 6 0x85410e41b5842a06d226fc1ab042a189c26f44d9842a06ac26c44d3842a06ac26942098356085431382091d790e0e0d5821507051a2e0d5821509aa37b21bac21503560dd2128c21503560942122c215035609120d1c2150356068a268c215035613446e3450980161422283c00b0a0d15d61ef8574861b0f7c18644ff87be13fa1c8c3df072113de1ef84f68abf194c2af455b8ca6156a134c1e104d109ae0f08f1904d51a263298f508d0f194c7a9419d833a117a342c19f057d1a0e1898dde8d032a345498b628cff132c4e7867d871611aa0c4c66303122d8233dc913122a05b233cc47b017205ba320c9ad0c81120e6e882e91ba511ee23d848316c119de5aa8419007e0faa179cb570b9a0bca33accfd0e6633ea339cb530fe22d4c18d888117da2122338c9ed0bc6287a334c3391f05199e4f984448ccb26bc255899c8cc7105420b8b60870309cc1c0840e8cc3024449f464b8cda192c0d8465f811e0b2414d465d9d1a3abc758865b87ba3a5473b8e808cb33aac75683dd1cee0e3a32bc2ef09fa0c0c328465589961012282c8af1431002e10a8505001635b411b400b840e002a329cf47140a3d2210acd1f030e34820d5cb55042a01240d546519fc60722327c6c50855155e2ab853c861f0e2c187464d961a27fc56e46498996273c23a464799fa052467d405b80b600da322c9f315b900de01b84568c8710bc08184268c831ac449f42fb8d8a0bea044c09b0111188639b873516c510867608ed71dd21882120c42102dd026604c8088840b3db47bf41a79b0209046c141a3834e068c102463f9d5618f67408e94846f360411b8d828c773bc42438ef28c733d747b64637969a02a409946359b5236c2319c38d08e90cce77883331de504a64a38129127d05560aa835c8c6337444198dd28c5f0a8c08946218a8213ac2a28f130ab609a4310462d8ed2296450b462b8d6a1ac4088462999fa33ec0acc15902be05ba22ecee91dfd0226044845c8c4f38ec45c8e3c8c4b01742dd4623837205ba1cbc397150518862b18f530c3a3d8430fcf711f0518762ba84f705de13f411f830304bd186e6d88dc48c331a9c215412f943204bc51046178ba6067c1f04615819a03440b5461396aa151c02183e48c230aec5cf82bc85fb0f542ca81fa82c72d5c2e682fc82c3058c0b08b608c1f2ba45ab835504ae0d6a306c3bd17da1232305c32f0919181e16381930581181605580a9084d180e26080c9094517fe3dd87b506cd17f63c9878f02d9066e0c1819b08bd10ee06685b282a310ec06681508bf7060c0dd845e8bef0b242fac0a1057517ce3c78126829b287c0a68a188bdb27bc4f8816c8bd7216c3ca88528bd317342ea844684ab05ac12a817c8bc7295c52c81708bc31aec26745df86ae12322eec2330bb7010425942c1857e2e34160431996a20c6415545d98f2a2a5c54545d7875a03442bb45cf867a0d445b045bd90fa215c25645bb806e03440df84568b6b09bc136816a8b670cac04681108b630d5c1de45af90fa215424645ad83860ef219bc337091916ae0cc845e8b5307dc5d281f88b2b08bc119816e82a3029c04681508b270cac0c181f88b1f2d5c57489f3086515e60bf816e8aef00e40ec84568adb23744ca456b935e2d542a3804307cd13ae7808ee51d923b421bbcf7d06ed099e7a68f2104cd13a677b8f0a89cf3b3477344e39d9a3b82270cea71d79137e0e78e90871f39f47484387871e0e1a26ecdd71bd9136e6eb8df289b313446e044d79b5a37021e6cdad1b8d0dd61ba8d9c843b08746bc43899abe35e21c1c21d1ae509966af8d72848f099412384eb1e9d09961c18f5a848f091c13384e91e45091e12384e71e19091e12384e31df1091e12384e11dc5091e12384df1d9d091e10484dd1d7d082610483cd1d5108260e783891d25073e0e78209048e099472141cf839e39fa104c4d70412136c70244d789aa13646f744d589a6135c6ec44d389a213546e144d189a2134c6d744d186ea13446cf437584a20dd46c44251843a09446ba421d848a08746b0402d801e00340b9805b055e00b2281cab30cf513e6590898686fb2c8433c43798ada15aa138c56d09f1069e0d38502840b069c676820506fa340a122c1a7048a09c4677430d861a0de227dc4fb06f113fe18684fe8aeb13ec27f45739eee3e222b8cf751f1115be7bb8f868ac73dd47c3455f9eaa3d9a2adcf551ec9151678b826a8a833bbc78245319dda3c12295ceef1e05149e7768f028a3f3b1476d451d9d3a3aca28dce9f1d69146612e8e88839737e40e545159bf6072a288cdcf1bc5143e6e68de28a17373c6f245099b4a36e2283cda71b75002e0058d948a0b002c6c9450399da09120d3c503034e3312281ccc119b107267ee81c884bf3f6c0e4424f9fba3f8211fcfdb1fc106d60da8d7c840f06d46bd400b836a002c6bf41b7840e358a0dac503047e097c12781b7036a34aa281c2071acd14061038d6483933f7c0e442ef9fa20bba1bccfc106f113fe7df837887df3ef41f744fd9f760fba186cf97061913ee7ca830c87233e4c1c844f79f220e421bbcf8f06ed13d67c68376870713ac7a5426b9e5209aa134cf2704d10c1e792830707063cca183c3071e8113ae27484eb1e3e0e0c79744eb860e3cf2274cf0909cf3bd4271cedf09c33b2c26fcebb09bb) (q (ReplayFast.packedGroup 6 0x2862252c4a50f150856240897d042920061108ddb1be11e7e045816e845b01a40b742218f4e08820e5c7a70a16372c0e58ddf0a3237d428e822d06121b4c2938e990e8e3abc2b18ec30f3e13ea1c3c7a7070d1ff63d3822c8a2b1e9c28a47f38f4e072a26fc7a709bd08263d382088c5f1a4431747eb95de24fa10ac21502dd1fa62a78b5486f70dec1b745739ed209747b8857309f60ce47c147e784fa0ac23efc19f0a191f5e4e781a88fab11d4028846a855b2d5c48682ac8fa7217442947d193ee1d3a052c2630882029404346519da23bac2a087470ac615d41778651060613f427b8f831ee21b7c3ab87cf9dfe13ac3e6c3d91db918d66ef83c907b618d23e5c9af095624344cb47c78626376a249c5b90925152649b8935143109062a48b54835b3a8475181ad04811f1657486a08f87215c4328b628f831ee41c947bf935e184a3dec08f0235049e4fe812685eb09cc17a47bb84320ada3dcc2cb058a2d82185c09d06151ed62078b7f0815081618384f51eba08123d9c56100be10123d8c4b10dc51ebe3bd84528c9b1f7c32647ab8ace148454347a985820b1c1b147a79bfe0cbc6fe41b5836a35bc6bb47a59d72244475b47a3942e303450c473f86fe11d405e840c8e731ce439f8170839b073402d47a1846a08c45b0473b93e60bb456e40c18d4a10aa033c06300ce1cec060479f9daa3e0c3cccee91ee23bfc3ab86de8f2f356c1c48d8b1b1a08dc6b68264849b06bc1264793910210ba3c8c3070f1f3bec77e83d91dba138a3c6c1b3037919be33784088f1712a45b047899efe0e42313c90d0c4d1e1e2f18a208f0b24644e789948f0737441728dd285d7236c46e82ea8c4f2ba4313478191020ef21cbca97072d144657a84988a1714442858dd11ba637245dd8dbc8eff237454146878022005c0ee8385097e11aa313cb5708662fdc222455f99ce32fc0d1455b86022d8c57a8a1a8a8b15142af426b84d6157a124c26b0ab508861108248840f081c6c741b5836a36422afc6870abd09763438f6284b7096c313825d1d151df612d8e868da7096c74242699e2a09a22b3c56716a10c8636983208ea303ac3a844e981d213a230cc0e70c311dd625f84cb0ed91d2e074874a8ccf199c5ab405b818a016a2d7c5af16a51dce3f186a70855066e0dd819a8b7b16f45a9457796ae2ba44f68ad287630ec42bb474580b21d121d7c3af16a918363068b528edf1f8c35d869f08550e2628083888edb26b44cd47498fba1d223b0c8dd11b605b23afcaef08691d6e0678b608eb32ba45ab47579e2609a222bc05d08ad1d562a684928ea727cc57484448ea3178c3b48a1a8e9f1d94229474d93fe2d5a3a5c0e5120622fc27447498d4e1bca13cc4c5094504ee4d6827882732d3409c8b7d02751d1e2a2855a8e43166c39085831736019c031808f0e611d1606281bf006d01860308b508e7b26b44cd430b969a04e45bf830a8e77012c02782968d133bec183c6891e1e0c1a39bc8810e5e0ef239ac3a716a9090e6c082431b05019e033806d052d018e0318069052d1cc6010801906760284060472f8fde1fb40b6472d8042007c31446699eae3d747b985730aea0bbc328830309fa19a427b472b922226b44cb472991022d32393caf908a11c965a9832f0e4710745fa846489d30d6424ec8af0939099e27482668e43023c2cd858305920a5238bc8db038910c65ab84311792129a38ac79b14062a02385c20116f607fa384c6f502da236c4ca461985061862381c0bd02dd1c06149806505311bee6e28dda8c3b334c30e44219ee21082320caef0c811be65758a2086770b1c19d46f780860cac08746f5922e246c0b646f392361b2421546f188162efc20446ef96160d4a374c90d049b26b44cb402f805e00cc087424b849609345b046e5818603140b546e3895e2d82370cf131ee209a436fc6871ec1071e0e386ce8dbb15740de413382662e3c09a46db830e285a36cc471177e11ba36bc37f02dd18ce45f86328d9b039407186cd16a50c1602f83048dab26bc4cb46d396a2015c2ae8409006a0bc2368cae913da1afa367c5470d651b3642d85fd08c91b0e1a2899a8b331f945778adc80df16642cf806e8d7f286c5f38a208d731fc45868adc8d6f260c2f186b5800612040b7406f80de07445a8406f830601bc22f46b3808607e2357cb55074e0d0a1d7c0b9017a0eba356c8bf09391aae5758adc8d530afc5c382ba844f2d441138b7d045115b64ca856d11b60bb2069c0cb01a62d82037cb5100de05f2351c34f03791a864f68b0b15b91a76246835704551a6e42d886103f51a660c08697831a117a34ac1d3009a04ca089c11100c6044a349c4c9015211aa348c1f9010207ea347cb4d083e2f8c21246538526020c14b4147828a051c5b040bf817e05ba30ec1a3048a191c6734489935e132c244899e88433e0c27b84fc87bf2d440ca822f044d08560bd817083c30f7c0f086531d623b0c7558420836f08546b78b511ab608dc0db8d771b1513ee1ef861c848f0f7c27d41ab83c2194c10a81ab0c4e091c7b5454583c21512133c65303c2099a1bbc3df06ed13d61ef84f4860f07841834501842a14021c3c627070d073e10a86270356073c74b42498c4e092226ac215035613546f9425b8c4e096a28cc6270a31081e10a82068d1b08540db421d8356) (ReplayFast.packedGroup 6 0x9c65a9856716aa27ac5438a89001e2d445c0804306561c5c0ba88c70b1a060c38585cd1129087e130859b0b2d03765aa80430b2612cc1f283c704fa12c425783f508260fdc0634089819a0222063c59511221e82007c25716aa0ea45a98b51170216ec46388970e8a2d340b980e10086003c3f484b307ca084c10782310b2a26bc25880c705ce265c16088db14d21cda007cb5507ba3a3473c8b5313d62d446f38d5b0d1a06d4283886d07521d142af879710d636dc28587f30a3214745c085bb118e2d347838011001e05cc19c8f57046e0384021832b1ed23b742b38f8b150e2a2438b88db1ade099418a8db3079237d43fe86d31d323abc434851f0b9a22541008187030a0d9c52c86710a4e1d1c2b1842103f60374300821f0c1209c4279421f94b606142e6831316aa2e0444b80e11f16226c2e6855517022d5410f833d0dc616dc16582b105661d6c23d82bb04e61164206489b91361d6c17683630bc2000c2f1489b9f720ac444d829110de36a4464863e88433b742ce8ec91f723b542ba8ee905de3bfc127875703921b7c210830291930f34400458d912e05ac13e836f070a163420687d50b2a09cc0c282008dc72d5433186e2918f132c1fb899b135e0fb2371c6e307d91f763ee864e84973bc477987c5090a11f412542fb8fde0bea462c32f0535094e12988c383320f822b9c7571df615ca14ac29517360a5a460c7e906cd22fe18a8db2916f028430848b381561842458c611016a0cea456c26b0ae70c1c2b948ab862a135a10acef11de618ec10a489b9ed23d5c19c889a915313d4453c3ef060508564c18214914b3a5477288a39d5621bc76842a1853e0a8423546598cb221ba44ac21311292286206883d08d9225e1bf8413081922565c08233041e08bc44b82c3014209cc44a816e913f0614139489b9dba3b5c44d436188ea11c41bf8360913b37c411043a182de09cc1d040bf88ea1f5405f47a7870a11aa0f1cb5503c606143d383c691373ba42a084eb0e8e1d5c2b186df1ee23e0c44cc4f70cad225e164833b04e622561bf840c87f7104c20a85cd0f721f542ca8273032606141fd81b901aa173a1f6c3ed16a9165e131859702d60dbe1c2836e813711ec04d847281ab16fc06a8474894b2d541d284a50cc60faa249c5bf0b6e0d6a196c32d0925224e31f886e87db0fb45bd83ea912316fc3ea461f8ac61b7c27dc61f09f51dde7698ee51d921e3a3aec32903f50ec63bd874e8273027c09c405980b203141d8475b93d62242335c75d0eee114a1bec37d0cd519363ad816a80732bbc326402d807200b2448cae90d711b1e054813286630cc4258849289c305b426fc6c70ee5082626f820909c217061ee8e76894f17042db84a6911b0e3c270488b96aa12ac1f2466786562d5c3598ae90cce13a44578a2d109d03d60998b4c81e703d407983e486ef181c1b141ab83560c0c1bb83ee91131d843744603887212ac301428788720a1a060c7ef0181221e5828b6291072d4c3ca846490ff15745a8487993d6176231fce8d16aa39e41ee863e81831b2406046b58ac61b7c35a47c58c7605bc240cef109023bca3c4c9050f8919667468e831d2a1962226c9d508991da677287571df61b7c18386b59ee23d747c18f6d0f12195a338cef11de618ec35a833285f71a9417d40eb81d603c43b48670905f22d441748778baa17341a942e59ba20b946e948758ec221ce4e789a090e305e4139483782f205c23d3c27307ea1f523adc27d06d913f627e8302818f0f941e380c70eb51e9648089cf0ed9194619784648c3b32fc30e431d863a19422b9c31d0ae5072e3d2831d039519a618e866883c31e9418e81e089f70c7427d41ab8f4a32fc41b87a7035513863d284e0839f20dc65f87a7039d135665f883709a9147e3d2851e86131e94184421d997e087226fccbf106e137a26cccbf106e1362269ccbf106e134a1c1ccbf07051a2e65f88370d150dd665f883706e9094665f8250834732fc0d14315906e0c52268c837197e1342284c8370a11002e41b800b1b4a36ea177c31d05dd0c0e18e830290df1e94760486d906e368a435c8371b4121a63d28ec290cf1e841ae4861935a265a42ccb550956184a104c8370f4a32fc74682088caf0c7427f865690a320dc65f8da909a60c4c26d408b830a1c2c0458298909f061c50d8c0f0db5213654b87951505212e3f481fa8d672d543f48a970d65211e5ab890d0b1d21164e487c29087136c110483f97860f8a041c083058117ae44087d90bd520f603580330e0520ee263823a8127024c0428200832306440bf845e8ebf2d5c486875e8a0f20dc6d185068793372c1e442e996ae27fc22742e585d20b940b7483983862d4241bcd9704b23662341cdbd1b921a0a41ac0410d5d20ce4c9898b128d20c636f8f70905f295c510482d89ba0e1a2a8c3a70cc62d842a8840e905711cc5c684748beb17342fa4827870a101216bcdd105ae374a412cda9062636c437d48238b2a061410148218b9a0f8240fc55d074e101240dc55d076e1012122ccbf048a18723e3cdb31b8a1f1a40cc1af132d205e3698e98902b05ac409c0a708d520463f087e302d90b8613982e10cc519d649e8c051281091612281a30cea33a2405c1870d9d20261bf84c7081d201e048894088a71e6c229480594962ff4526478b830e)))) (q (q (ReplayFast.packedGroup 6 0x50c119805300f50e1e26e838688370c1c2738efa87ef3b447758eff09ce15ca1e3c70708c50d4e67e8cfb0cce18a2169c2a303a50a961978464818327ac00780c116ae2c2c1a942219102190a0e5c1bb0b2506de0df81bb02d5033e345838681832d5402181b70956072c5a987e9074a0fb433b873116a2003c5aa832b0ace2a241fb841b074a12ac02185550aca2a1c4c888390e2e033c46e88db0e5e03043648155099a0f145a688810c86178c11082a4819f095c06785cd112a184438580a1113d08863bc8804836f2d4c5aa8043078e237c46388dd11b63c1c39883dd16a215542b28b811d1a356c34681b50a0e21b40db886b1b6e142c73c8f69001e3e2c19c88a1113636a47dc8db11eae0f2428a85190a3a0b4c7468b5507ba39e46ad868d036a141c43681b710d636dc2858b5300860f1c4508da91b620f2428a85190a3a2d447ab832b0672237446d8f071ade08dc7b4800f07b2159c7c580c119a6187406383cd09e637dc3fe86d31d323abc434851f0442159c0078b53078e030446d88dd0e5e220436589cf133626bc0e5888b0fd207140aa86f3099a24ec49c83c511322882110cb4d19d2191c42882210c7e21bc76b852b0e8e158c3e38f710dbe1d5c77f8eeb1d923b42169cdbd05a620946fb87fd0da63a6475788690a3e22f43d2861d018e135c26d82210c7e3b244378ed5063922f65a6834f05b922b60c281f68e971d2c0e248998c86178a060c0c111310f1e2b383c691432d540218b511702237c46388a1169a0d3c16e48a196a6003c26f89cf0e2e266c4d7888a91331c5c54388dd11b6030439787610f5e1dec50988048f8f0ce444d8f831f7222623a0cddb1085125e3a087c6819f033c19d42a5854a178c24b817091370bb43c4489182e2001419d44d589aa0882447c69504e5140e281888e9117159c54087dd11be0f9243ac5cd06ed187e7b48f570672187a27dc56309f5212618a83cc89bb136418984dc902b1d5c4564813935a21d2181c6df1eba3dc47b68f831efe13dc18147dd8fd227ac3d547db91b61d2a24bc8bd116a125a0ffc1ff16ea07f23cbc1b710d51e063cb886a8ebb3ab4437475b91020fea138c38d04e11d1674085688e831b1c6ed43e387c611d21f7c27307d9078e67e8cfb03c618a2181c30d09ea0bbc1f7824f0606072239bc9eb14311cc65aa8043096215340e54729830e287a381c7d90f011b8e118847a8dab33f467d87410e860bfa0f3c1e716991b1e1ed8dbc8bb7176c1c346bd95fe1082333c0050e7110861008187143104ce0998b4c85bb1b1c5a642d385a60b74371413381520d3c09943c79512265c3f48420807700ec1e3460991022122300c2310eb9176e45584dc87631f6c1d845bf9cf22d5474683dd1119165e2df82b08b1b2d446b7823709a5031e6ad8b511ade08dc06345699d2a083a2afc3bd01921ca2279c3131bb512167788ef308fb11f42428b60899f00f4100439b867a0e6a254cdf50ff9092e12585db0f8910b67bc8a5b1ef510864d781ca87f71f6442e848c865b179c254832c87eb2d54021888a87e307141ac8a8687c71f5401a87028743362c43541cb83960f921bcca85181e2a0214ec7e913e62a1a138c1dd1029003e007856116a1087e220881284271a9c3ee420f9d5621ba0f3c34f03cd003e0078b530ace2d5c4ff820f10722a0446d88dd05da211a107cb5713fe15dc3fc87f70ec22a24540879d0cce07120f1c17b0e71072e1f883e282ab1af426740ef83ae178a070c88b0daa0f9206ec7b90c21033e21687b8818f099418a409b867a0d7201bc04f00da1b62007c56713d600dc41c809b006e20e40078b5513d6010c1958567150e1fa419883c707ee2d442b2821b174a06ec0df81f704fa06140f182730b7e0b840aa8662806f003c5aa89eb00862d4c2b38b510aca155401b88df07e20ea454487e90b2612cc19883e304fa0abc109820f046212bc131828b16c21d6c249403796aa2d442b2803701ba15340678439095612fc06383ec819f2d4c2b38b5513d62d442b2803701ba1fa45438a890e2e05d4195854d0aaa2e0402188c7112e033c5aa854d065608c40f585950dc6023c2db82e704ae0a72067c201030609f40b58385018e103201bc00f16aa2d442aa8b810aca010c2dd8037118e225c06787e909660cc41f280f304621654077847b0e61033e5aa83dd1d1a3da45a9800f16a22e046f38d5b0d1a06d443687450abe1e5c4358db70b7600dc4638897169a3c1c2aa8565046e27ac021832b0ace2a2454387171ade099418a8db304ae173444a820103f6061c0c2854d06ce296433880cf07ea10541e782730f72023c050861111420bec08740cf86262d5419c8f57008639e476e8d5b0d1a06d42838f8b07da12bc07787b91d9201ec0e5816f1f7202843ad8610818f15545c0856507ea0fea04dc8df1501003e5aa89eb00860cac2b380e1001e20e45408a8711be1fa444583e5078e12c406783f70c0218241bc8569174a06ec0df81f704fa17340f1400f81c22d544f580430656159c5a88555001e087c46f83fd07e2100454487e90692164c25985dd07c609f41578231096212bc5b0809b018e035423f83a0843f003c10f80e116a2003c06e87e904e22e040708b5500860cac21c84ab097e179c1f6889707ea10540638201030a060c13980890b19) (q (ReplayFast.packedGroup 6 0x27244e8858311320cec3ca8a9713d6107442d886510ae0c041b386bf06aa0e4a0cbcb55074e065c14582f51102136c4878c050fce243c48585fd083a22e44e489d10aa11f9e3b0899885eb24045aa855d04ae1f9c401428b85160e9c5aa428b832e0a2c17a81a9121e136c3b0428b8252065c5aa891102c60a2c34c42f5921e242c26d88810bfa10744e889c911721542145c5b70b9a095c2ae8899100621d402e80b9017602c405b8371051605ac12a819905e91a6612b85cd0561065e0cb85350d31203654b8a1881df294c52a80ee8893112422584048d331a6440681a91102136c30687ef0ec1203634c8b550352065c5e884f104ae281445c855d0b9a2a5c46e880300ba1f9c1a3827d02ea183c23b87088b8b171441d442780c2017c213480391321bc405b88748fcf1734278805700ba21d41a3827d01721cde05386d88d33095c45c855d139227442c18b55113221d444084db0c1a1fbc3ca85510839065e39a8795032d0bd614082c0832f1a640cb81a90be61fb43f78760832f065c5aa87370046008405882f48e6f1cdc2ae88988e6f095c43a45cb8b96067c15b46858b961a1237dc02101620bd236dc85b1022119234cc699110227444e488b90be610743f687ef0aa11a662ae81970996104412b887511322d520cbc795032d160e05880b706891546432885706022a5c4f5876115161afc5568af30f85150e6d886fb1139121e13e872103a21a640b7419780ba04a40cb834c8733151c1cc43318a860cc21a6c25711721de413f817d152e061c39b41978b9a017c030812916aa0d342f285ef04ae017c02b8061025222e42ae84cb139e27244e8819706aa16dc2c188bd110217cc392841d0fb2200c407880d10ca215c214830106ba121c2a8818102f91546265805d00ae22e419d848703260b0c053816b012a103c20b866302c208e20cbc4cb0bca17bc12b805d00ae1574158819702fa06640c085510be61f64390816f04e602c41a245518aba0d8c160839b016202dc16588a10aa10d3636d834c88ef1d8c50c434d84ae017402b860706c602e405d8371016202dc1a685b70b060a2c0b58255033209d4160434d84ae181c02e855d0562065c0cc805706c60adc05880b708b6103a145c5e50bde095c2ae828b014e08343088477058a12ec3dc834d08a91b6e44085f3101a109a1aec023114908e611c835c890f0d840b784870cbe251c24c86db15420aa21cac8810729065e2e687e68253065c3ca8128832f2d341a7805f05b904a609485bd032d233e5a6807d05a5104605880b708210c2e5a681410615233605880b7080d232e05880b70f69232604f8272918f01640b542dd969a132416e48a189762264450840e86073b743bb84eb060e09a4181445194a629544cd89c913a20c043e18450917b0cfc45e48c391320d8a45ec363114b02e41b048a181620cea44dc9c9073d065e45c81970da1226602b882b88321bc20cbca5314aa2a5c574882b1392274418087c30552065a415c90d03520e7c53b800883cf2d3402f85cd03ce02a434380d68bb307440b54451954a1142094cb5509560edc2fc8129015a168c2788615097e128a094c43911722ba44f98a9714321d8c0c38ae9117227cc35f8b5509560edc2fc8279169a243412b817d11361e542de89f315d222e424a8615000202545298a55113220ac45087f905da1d842ec864b155e04a42f148a194aa294c4f98ae90f2a2b742328a2516121f0c43c89791065226e25f84a282530aa4094489993e6273c44d88dd0bb2268455782a88baf01742eb4895897e128a445c7e510b6119221ac435182a10ca43fcaff0eca1d3c358885d03420a2415f486f90ba1192436cb5713da036a435cddb0c4d0f8e3f489eb15110a4611783e284eb09d414082b084ef0a4413b82b08763068c1228ce90762334a2cbc5b70b2d21a65278beb149521660e2832d02d90fde2df83f690a31d5c1ec8efe8c8f3abc28f43db905a0f6c3234825845e1c2a402c32b0d9d0ece1d9836e80772d541d4803a8ad33a341ee8568849f3a0445241c9849e07223fec85d10a51b1e362842689ab210c36384d48fe73bec13447c7830605f213cc0c904f11eae3be8e988f2700f4259405b80b602940b5468b95d21a2a3c8c651052517b60b685ed0eca28623bcc35515d210c2379c87f0de51d6e2e6826d11851ab645786ac84bf2d541d68858847f08fc12f4751814a01641a3421f8b9a087a39cccfd0e7233ea3a2c1a304c91cc675786288e531d147684703808612ac08846f3818215845a846c989ce1e42345c9ed0d7113ce02a807a879b36a46d883cd09e519ae19582910d9d199e7758efe8c8f36a4269831310590b864e7899a85bf0b8416f86628a33280c3f0866a84b71fcc12d42ef8fe61462127c2ef049d08fe177823e8a3f21a428f463f90d23b5a314c8691da9081e103886c836b06d443646279bee1ff230ecd8d10d506960bc81a5025118663818b528c13096423245f38c122d4a249c49316ad0fee1fd8b52894f129c5ab45738f262d32078c0f10ea113a607284e88a2b038c30c45078c4e2d5a1d8c75b16a5084e4878212865b27c41d840c58a9a0cb2016c0c50059029606180a489bb1fa43d544db8fda27c43bd85f283e301840f841ed80c207b20f9c18703e5135e36f8668833b1ca40ce44cd807a) (ReplayFast.packedGroup 6 0x2ba42c482ed06761f94457839310190bde04f823909de13c43068b550df6036c0d4855d1132173412b83310a46237446d853f07760bb420a841310ea0cec2e78611092602ac230845b0aa1063626584f10b9a095c0c68346851b157444c85cd04ae1bc420b8415082621d419d85cf0c22124c130c46108b6207a11ccb550731076626585cd04ae19340c6c27d014e22c204fcb5501b606345a680590ea2029432681d104c208e42f78b4d09921d4402c805f0662157444c8305112e076404f87f10fb2121c2cb423983a22d34264805f0aba1e5429e830506421c94306841d0fe2218c21883cf011e0a3434b827283b3105c5a684c900be198c0a38327068208e446480f4831b22042e9860d0fda1d840c6834d0bf207641a682f683b307644cb42f79392274444085d3121617f420e886510ae0c0430687ed035e192c54b89eb06e621e42e882f70bfe22d44968aad02e206c43e186c110520f1a1a6c881031a18342fc85d30fda1d840d4418d89b606342e98760831b2d540c684ef09e21bec3398449031a2814339890f121617f426d81af0c9627244e88881083a219442b830105ee17fc0d887070e1e2a5c1a688790ba222d44968aad02e20dbc3e14449932e0762221c33b089107664e489d111021e5454b834d17f607621b7c82908c506365aa82570ce6063426d8779152e1e5422185d30ec2265c0ecc9c913a226ac440841d10ae0c042e984db13d621e41a68aad115e24c43e1816d160e126432588290559063626d87790aba2a5c3ca89c913a2132c44080db087212ac4c884a306de174c20e80cd0c2a219442b81d9060227ac1a683670bfe22bc0c3816d08be192c0d8818d055a21c433746738ce606a426d85d30ec1110e48684428ce72d5425f84390956175c2518673019a0d1c0b1453f8a7e105c1dd46fb897e10e423b43318bca0cc2377c4cb098a06a2368c4ab054e09e216fc41308320b7a356c28502e1174e44085d28c47064c0b744238676108c3dc409f8c1a0d5c04f41cd839a05aa2e9c7ef0c1917463b38a5906cd16f6448839285c70d442e242df85c60b7a2a8c427103d145e1bf840e89c30d3c20143d393de1ab21e7c3cf07a60f1217bc925124e1afa156c5e3143e20bc17b40db81b60e9c5aa40dd96ae1f9415640db81b6281445c80dd16ae2ba435f890d06d610d451287f70ff211463b088788823174441d40db81ba2d5c2ae890d01b62d3402f84c901520d3c2088135060a00cc19d828b90da15dc43b82590c2108465ab87e515de10d2077c41f024603ba0bec33b0c2202ac050816f0c0e0d5c2568845084d036e06e80db11721e545ab890d0da22ba452a8a5306d62c242de82a908a1019e19d806702dd036e45c80dd16ae1b4452d84e115d2154412c80db02a2174c43b828b02fa061c28b417d82fa0842145c0dd16ae2d542eb815115d212fc2ae88b90a2e061c14582548ba703744868b568543174c3774211897e015c02e81dd02d622f4458835d012a2e7c15082110142188a377c38b0fbd17660a885d702d5154606e8b57121a15da06dcb5713fe036a0aec33b02ba1ee211ec23d02dd14de02b84088a4b2d5c2b6858e8a2f2a5c4f98a188a27145c2898b6089c32d5c48286ee89af1d4c5ab432186ae027e04f8320859f0b3c33144778c2a12ac25144558fca1e22173c9cf08ca06a43f0876085070a0c270409f813e03d20ecc1d90bb10b8e17382e302dd11260c982c2833709840cd4311846e0e8206ec0dd05bb2d3402f834f05b908e616f82390cc50a2e04a8404810f098c04341298ec2268205bc0b1016e102a033c08f00cd03765aa812909e2037405686150bf20edc25585d7054e12fc251419794320c4449f412981ba17e4094843902c503760cb835701ba0a2c22489c913a222e41a64449832e037414584db035e23740d4428b9216243c2fe891106ae22e412b834f06a22e7c19e85cd0bee0a2c4e489d1083a219442b8455140a2f44307844888ab242c48785fd083a215c4328129122222e434c8355060227ac35f428b9202244414589010b9a095c6028911117228145e8860f0d7e11540b981af152e11da22ac347014e184436c82c701721adc0b7893d000604642f1428b96aa0e9c2e68257025215740b186990bca16dc33188990de20184302861105161b62224c3010d7d0a2e05c833a81bb03740cb835711720a2c4e489d1069b1e5426d860d083a1fbc2a8428b81ba065c1ab81a911ba236c397860c81bb03745aa8bd10662065c1ab812906a20cf414585cd04ae2f441d3855d0b06226419d8611014e0d1c02e86550de2118424986628517095c5e88331133606a43ca85370a46237446d841d0db60cbc14540dd96aa03741988197074e04a42ae825706a20cf42538663069a017437840dd832e0d5c45c860d01ba1fb43f78449139227441b94449832e0d5c30680dd03521fb43f7876086e71e542a8841c85eb3b4c7ab87771dca0c1c78087570492135a145c9af074e15ac17a86630b6e0dca06ec197067a2e7c12b85e50bde2d541d38357025215742e685f7051606a444c87950a4a237446d86db08920e9c1ab855d004602ec05880b70df6103c03082110976181422a80dc88930cec0b786110156109c37886630b6e1a641918449010a0aca17ac3a700860f5441186ae85170e9c1ab88b90aba))) (q (ReplayFast.packedGroup 6 0x2f4446f890d15d200ec5a987f90fee1d8201dcb510382021453f8a7b14d6177425e86510be60d5c04587c702e61e2c45c803b08260b7c139807f00960a5201dcb550a8e15ac01d899b05c207620b9c0850d9d014e0298acf132e26bc1d3822d06360cec190808f02de0614191405396aa151c1d38b51038208b45a88b53062a05cc19d88750c220d5c050805302dd0c6e5aa85470032006c41a422d96aa104c1bf83450351089e0c3812b0f2107f63c9816e839b089c0fe40b396a224340e680b316a61f942fc8aef0459073605985f9158e073446f8994839b2b1c0e680b30b3a16442fc85e50bde07045a987e5132a266c5aa89af0a8e010c1f38a7f082e222c152860105fa028423d86d8845b2b7453d8994839b2d4c3f280ca81672d4c3f280cb0165053e1af81cc81672d54059859d0b22167c2f285ef05ba15741d380430a8e132c0e08b53045a053c44c832f10b61a6c34886010b2a08d423d8360848309041a6422d817202c4324414f8aba07045a987e5091a0c6c017835706ba053c0b78225806e22da0a7c22f029d059e4868640816702cc39a87be81672434059414f832608a2098c1c510dd02ce2fc899b01662d344cb83d109962d4c3f285910b3e17942f7814f06ae1c4c4408b510382157418a8b550c2614fc0e884af06ca29fc0ea81a10261053e5a987e50bf2265c53f84bc82631f443b040b38bf2266c4cb8b530fca02cc38f8a7f097902ce059800708b21b92059c5f907a2266c2658b510382157402f80b3069e233a07ec19306c9032e575809792321a8204acb5310aa21ec24640538c1a182c1a4402f96a207042ae8314800f16142cf85f90bca17bc486836d1172025404b8b5506e22ba4003802f127e02445a88053121a266c2ae834480a70b7c14a402f8a8e26b44d7856b07960cac017808f0d5e06141638298805f0cac32982950dee00bc116400796aa0db445c804306e2025c04a859d0b22167c2f285ef01fa26ac4d1856b02622d440e08b5116a61f94574890d0f1205cc4f68a5315ba0bfc00388550b5e177c5a684b5066202a4065883d0c2201b406c816f16c2014c19282248263010c5748547090d03f65a987e506da2ba404a88b90bf22434000859d0b2224fc4a386a701fa17e4486836d15d222e44a3893f13fa1d942a48a6b132d03f60b6899b132e03f4265814f129e11941de84750262217c3ff816713022d8c52989ed1435121e5a987e513e6213c29d86bf0df207e4536832f08c90db62ce836c88c70cac19d8067030a0c8a22fc0a5118d11665a8855d00be1382228c567036610140b0cbc3080d051e0b081470d1d11266098a8286db13bc1b644378ec22062188c50116a235bc6bb8310884736c43418dcb0c690f3e1c587d4879b09142808d77074236cc268849705ed0f1e2a38b5487673e0c1b9c4f70cad0dbe5ab890d08650dae5188f68869b08cc01e84208683134c26a4139969a050409c40cf9b7a033a11ec7d90b59069e6c08d8316a2069c11e433183260f82113c0790102089a190c2590fca0a5218ac23300ae0c62182c9ab0e4d0bde12285011aee0e841328315079a36a426983131085021604283a716a90a2e30381d1118509d62df84e284c3240443940b381660c1212ac409016702cc2024181871a10120bec6ef01e903ce02e816a810b021416e40db85da10ca042c08503022814079850716ae2ba4486843301b62d542ae889904b205f412a84130a460eea12ac33b02de0284145417d8c0e0d5c12a40f3830228140428b5715d22d5406d84ab0a0e0dac48680dd0baa10cc12c817d06fe0e142ec807300e219dc19d87a905160d5c230853301b612fc25187950a4612b407988c482fb02140c08a0516aa12ac28380db0cee2d540428b5706d62c2458085d515d2243421982590fee1fe425f855d0f2a11440be881a830302145ab8b550aba09840c0890d10da226413a837f06760a2c050816f0c0e0d5c12a4275810a06045aa855d04c22d5c48685770fee1fe444c836b16022c2443b886d0f2a149422884cb02fa195212acb57121a15dc3fc87f706d62c0458487950a4a114425689c9155a1f0a0becaad03a205f20c0cb55010a09845ab80db0aba12fc25585d704ea054433b828d0bb209540cc8181121a21dc2fb81d102dd0a3621b83b284eb2d5c3f8884684c30964423423986561c0a0e8c4130a2d063654b89eb0ba105ce486868a813f0c24293408582e62f442f7809f0b9a095c5aa80db0aba2264042835710ea104c1bf86f1081e017425d8239014e116c32681d1033216ac160806f04e902162ae8b55113205cc5e885ef0bf2027c16e85cd04ae036c306828d139e021402e81d903a206642d585f7030209cc0c6816e810b132c2ae88990b9a095c19886f10caa225c20b8415084621d430885cf0142098422c85b704e61a6415987e5010a0c8a146c55d1132173412b833103520a3403086050c220b7c19d837f081e12ec3dc853e851b157444c85cd04ae0cc43788417082a104c21188750c22173c2db82610d321fe43fb87608473095c19886110f7214fa0c6c37f068905ce5aa8239013e173412b833101b6157444c817306ae171443a841306fe1bc4207805d09760d1c05386110f7214fa0b9c55d16aa226404f8239140a0b7412b83310c1a0bdc26589cf031a05cc02e828d112e) (q (ReplayFast.packedGroup 6 0x111a2a4c1c513d62a5c3b5884d150e1dfc50f8761145220443e8423f9d1a1df474c851b0cba0c243148ee90a821d1c2b18eff0eae1b7c7b88f8309ee0c3411f88a709ea3dfc7b68f5d060e3bec2a48ee48baf213c35f8a210fd216a22e3c7e90a8e2a1a2cec83f0b3909fe13f81990bf50e0613985610a6e0e0211dc5c70aca08ea1f7cb55030a0fba2e9c7e9152e17722d2c68107d116763f4831f07c9165e2b3840e8b273a340d6851c8b2328845f48a1c8a933a042a4458f933230244cb45698ed61f222afc4d90626210a196c79b0659155e15b82bf009e1652028cb51045201442ca444d96222214557844c86430c843a7436d86da2d5a2a8c5670f1915262b48ed087971e8438542f7846e0bda1cdc6c503890b061d283ca8107159c1cd82c08103064c0414079810201e4114424d8ec2093229fc87d10a512f61ab84bc89ab139426a41238ace1bc2086c123083e04340b8453d8332208229dc0a10db10ec65a987950875031e1d880c687673dc42b783b28a6727cc12b8259121a2ba42194525921a15da291c0c9132908a65a88229170208aa03acb530f2a145c46d88dd00e9137e5a987d909bd0c8e12b83228a2f1e5419845079402236c54445039d1a39e440b44e1969a1b2c4e78881085d137e5a987950be50db64f9836c832b0e6c0ca816e89ab151c1d3855686db2bac1b644d196aa151c02183d4896f28ac7b44381870205ba25ac04d0c2112b61ab8348893b095c43a449b8fca21742ef44978b9a0d82249c69f0d7610aa103c8b907c907a61038d81036a1a346ad8bad1b0501265aa804903d1121e3f0887e822b1c5c08a435d86ba2d4211ec88104790d061a082f6844f04b4113447b874a1b42224c3a50df50f36480881286eb0dd41e640b386ea02ca18ac31516a100ee01d8b4c85431584150443b91162d4a21ac5d316a50f8e34c8b56872b0e545a643d190de2d4a1ccc3a707310ee62a383e2853b151c14e436d96ae113c605843286930d245a9418189960602164c72316a50a5e1dc862483b3241c26f41978046007c0d3414d96a61f9442e8464824f0e945aa41178086164a08ac79d038a1e6c0d7849c81df0d5c44082b681b7072c21d816a801327445578008815f17542e6875e80ef17544f68adc80e72d4c3ca86da80e301c4039807713e62a5c5a982f9010a2d4203bc49b0942058a039c07700e2126c250807302c501de5a680c880eb1b6c5a9407394ea01dc4c9807303b20bac3b0877b024d01ce03988db11ba0bb45a9407396a629d453b8993092a237c2d8858f16aa095c08a8b5080e32d5446d88dd0936264c250849511be28140388b530f2a0bb41e88b5100e6033406883470aed01ce54b8a870ace01cc2d28589029901ce176858e80e32d4c5ab8a0516aa236c46e8991092a237c3ca8b510db6095c038879511ba236c1e88b51140a2d5424a88df06ae2a5c0cb40718c1a1074197886501a203341a38a97150e159c557807101922d340bb812d0c2a036c057840500c203ba038c761022e109c2028409015e10642098417082a185419d807500e201cc14c81bd0b6e16e42e7419796ae095c2e6828b010a04662b38a8681b728141b3407796a201dc12c899304ae163a03bc07706da036c306835700ee2d4c24d89930942237c46e88db0f2a0f440b18b55092a04564ff8795152e2a1c2f485670515036e03b8b530936128446e88db05da058a03bc0db00ee2d4c08a87e10ec1036e5a9807710b6220a03bca0516a6126c4c984a100ee096446e88db04ae036c22385d50c1d01de03b819716a6024424a88df11ba236c5aa8119052e2d4c3ca8a050592159c2ae8a97150d0b2608c88dd11b62d4c3ca83d116aa126c250849511be053214bcb5705da220c1978653052e185416480af079709cc1bd414d85e6074444c887505da16c208cc8dd11b62d4c3ca83d116aa061c50289911326125446f83550502036c2be8a970c22053404280ab150e159c14580a906ae063408c864302e1065e03b849b1316264c25088df11ba236c21a8b530f2a0f44502835501b615f4048848f07960a6c308832f0142065a21acb5311b623740488293065e220c17682f287a32d4c397855e81b7036c5ab43cb96aa12542478615015a02bc33b837b08260cea0cbca9716aa2d4c3ca8883083a1c8c0cb835711720cfc13983ec80ef281403b85670a522d4c3ca8a97150d01de039807100ee01d40bb8b530122125446f87610f2a2d5408a8465077a0cbc1ab829b0052074419d439b845200a43cf437b881a2e0420742ad952e0ab21b7c43516ad0db625088df07322d5215cc37106f507b625b850303d90146036805105710b1e163822f03710d9612b839a86bb0c6411480570c4500a6114802903790d2620e8bf107790cc62248a84864b2e941114321834206f218fc04316a90c6e2b0805f02c21eca155c9f3109908b6574836e802f2d3426481348023005c008827d0b9a11aa03ec4cb068a2e04206403180fa0aac018816e83b31fd4327417396aa232c20983ba81670f3444e408b8ac60c0a037c8b90ce9014e77e830680971f94355403b869e0c2a01ac035063d001e037803b000e012c5aa803b00b22d42025c0a502d500ee5a6803b0aba2d4201dcb530bf22d5405985850b22167c0298b530bf22d542a380b30b0a16442cf85e50bde) (ReplayFast.packedGroup 6 0xe6403687190a4a13bc36c813b089103de2f7841081af02bc0f380d70fca2d5c3ec87e30fc2096442e81d30e0a1c643b0864b135a03dc35541e7815e1f84307871905b9074e5a6853d03cd05960b581b70332155c115413f832609ca06bc9eb015e1f6442087e30fc2035c07d80f7150205941e6813e81af02bc3f187e1079a02bc40880010fb209543f28b5706ae018406b413f90ba074c0f6813f0c95074e4d681f0829305240e94255815e1f843f18761135a163a107c20f0c7d00ae5a6856704460954204819300551d9e3d5862886fb3a041be475b917e1d9a3a7c8bf109114266d885088d2f33a438d8ce68c6f070c2324609870e0c0a239c19f0ac206f206bcb4d09821d6c06b86368073243401c437d8d2e1d3a099cde70e3d04c65ab867b042102be42e835702661c6438681d5015e04c438b87610c12121a098c9ad1342242c098413380c22d342648132829321740a441f1820603fc239404983e20df4024431b8716132418d476d89ba1bc21b1c68115110cfe2ea833f06c511fe4f6847e8d2b243456e402b8d2a00aa2edcdbd0626176a0a4c1490c9518a6398865b0c51150e18985428ecf371438fc3131001139e6d4871e8767139c3638f0104d209241d9475f87b23b7477244b580d212d2248c8df099612444ca475d8ac22d42245c8df135e122c4cb407b8466015c03d4649836e2d42313ce810c4d11ce42e864888db11b45e484728eab05b40e287ae857b09cc15e86628bbb07042a385dc8ea73b743bb43cf8b920f3a3a8c3dd16a91d3e31485c39d1a3a5227dc59506b90af605085c305b20af20f0c74703c213ec76e88510dbd1d0e35387ea8e7b05440b54727882a12ec207461d83a205ba122c2450c3a35bc1324725865e1a6c3f486bc837b06f45a84723905a069c455471f90920c4c4004703874208da12ec25d0cd11bf645582368c9f0e9432746b98ace1574543447f95d2243435c44798b2a11e423f87a08cfb172433e46fb8952170237cc3890d051b9613288aa8dbb17e40d446d39b7a0c4c284cdc510d5068e0d1861d1ade1d12019c8bf0065137e28484de864327c4190421d86220872314ceb10c5118fe758863e8a3f3ac428f469f9d5e18fa28dc77d0a351a5e3be8e9a8d0b1b4c28d46278da63a6a2afcddd0c4d07a60f48db4836b06d46da4389836a36da122c2450711140612285008347068c1c442e783b20b9a014c02916a10dd61ba855e80f301e45a8434186ea0d02174c5cd05d1190634b8b508c631a145a642e38aca0b8a116c22d16ad182e25586408a4b10e430542f993e60be2287c52516ad142e3188b5285630ac45ab43fb8d8a1fbc21543d392060f4a177c5950631096e0058e78818f35bc0f487970dba379c12d84a907f6031c17741db874a076a26fc50b0d3e096a1fdcdb70d050c460d1850085df36dc6d983c88017379c17786e500161b74287850b1b6a36a41888b5311020fec669824509be1e02188cce903460c42372cd6f03d119766de83130cb9143e6de800b0626143a36ec00b1b6e142a36dc7f711111b464f6844e85d31754174402b805605ba269c32f08c906261c385be819f134c067415d82ba06222a8c1870f450f6e67e874319f5088e0d9856716a2088c5d28550819f0f6c06746cb95220fa2363c4e70f1d1b063a78765145e287a32cc3570c1908861108b4c8c631e5421d432596a215840cf8631069e017c19241379172097a019c23716a100ae0158033026d0e3e3ae8e8d071d0c0e32c85bf060519de1a885c48ce312c419a87548c632d4402f85610ced0b5e2b081da840b3b7427587570dbe3dc41818f830b7e13dc416830d0c620b5c0e48671114e3bec10246bf811a08e20c5ca5303151aee5a9872f0be5054e19581528d632d5c06e8c150ebd06f619281bc8b833a3428d851d0b821b4a1d9c6df07651abe0ef81f68647061419141db897e076a355c1af13411a8e45c893e8d4305043de43ad96aa010c2a384ab075a0f521dac385076a101234fc42309511a6625f828a86b7049c30142b186b62f44158469783821b72347c8df024e1ba2249c923092501e603c882480833bc4779863b0f8a1adc00180408d1722640b745c58aca1712114c0a1009e0af2013c22916a100960138024833713b40cd451b8a363a3474c450d82d609f43d34011899202a41c2801084cb091413240bf817e14321e5c0c507951a1602f84c501e919de5a8819f0d4511d60d786f2817302c405c84748ceb2d34363816c8c9b0084011864c8ce7244421c899685c717c4171466f96a62204246465d9b92377a238c58f1336246c3b0404f809e01b42384025804a101232bc34707311946157837a8c9f12fc0e8464d897e0b02325c9ad0c931ac437e40418c76120410a859500821c2c0fd81871181121e3cd89eb065a121a320c9af121a266a31ac90f05f50bde6b78b511ab60bda312c90d0e79188e26484508c1f06a44d688dd035e266a212c5cd0849182e488876c8bff178c43445fd84260cb43b042db952e0b6a17cca9705f117ee574890d0ada19122f4c4c716c1172e45c85d6884b2d3420f8425015603ba2cec8df074e0de229fc8550a7d113e2ea85cd089d08a60c9822f04510a1e1438b56832b0c7c3f4859d16a900a60cf80290d0a172c02781948bb3010411981fa888f067c2e582b70baa))))) (q (q (q (ReplayFast.packedGroup 6 0xb743cd879d05a227fc0258aeb0fca002404a8b55066e010c0af876f0ee61c3c0d4899b14d203ac41785af02e2039c084810701f1057e0e28115115e28b42eb415b84660c542ec800f0fd222e435e41039ba60b346e840ff804600840d640e98032006c0d640e795de1a5458082a881672d5c3f2836c80cb01945ab87e513e608b2032c25700c9025638c870d035204f43b0408b87aa1652016c1bf005901ce42f8a9306090196030809505ba19b40328f8b0382157403981d90fb60ab2039c0651f16025416e8b55073213c4277855d074e0704336806100e61124156890b11b613a40c081a880cb02540838b5505ba39e47468cd30a02360c6b78d7707420e2407f824d1ab60bc445f83c9016603dc40b87511b7a371409988930d3e3a0474a825b0a3a191c6f3810319fa018403283d903b2240406583ff0a560d241ab8697070e16fc7698eeb08e63da47dc833916aa0a1c78380e680cb0254084810716aa0b7407c8e791d1a334c2808d831ade35dc1d0838901fe09346ad82f1117e0f2405980f7102e1d446de8dc50266224c34f8e811d2a096c28e86471bce27ac0818cfd00c23b7403285cd1dd23da42a087cf00e603a467383870b7e1d4c134826b011612ac21c83a5112a03340b087e51f72187a045cb5504b63a3428e864713d60ce478380e71f721f9448680090b3216bc0458b010e320e7a07ccaad151a062a074c71b01d21c5c1a440e98e3a03a40d440739cf2025416e8e8d19a614040838d831ade35dc1d0838901fe2d541268d5b05e222fc1e480b301ee205c3a88dbd1b8a04cc449869f04b614743238edd1dd215040328f690b9a0ce400187e3027a01cc055870d087212fc1d286870c22052419b80b508ee00dc2ca816f02fe1c2a059c1070cda040c57f87d904aa0cb41098881016617f419b88af01f217f433680b307a6220408380ff049a1f6410989eb008612fc21c83a50b9a03ea07cc9eb008610dc0d489a31356274418085d681d30e9430140e79eae0782071c6a7027a0a24459409585ba27ac19c83f71dba08dc7648b5504b639e4669850100c23a341ee851d061201947b480951b7a379c6b78d7707421be425488170e623ba42a080e91d922d541ee8e791d1a0fdc04a8de719a6140411b8d6f1aee0e8437c84a9102e1cc412d851d06123b7477485410b9a36f40328f6913d60ce403084ab08720a5c1d284bf06b61cfc2518ce7019a195c7c580751ab6099409488931da213ac77280f90b9a27ac0218aff00c2039c07187e3121e04f42f080ab0e1a178c3088149066e00dc2ca85d701e20c6207cc1610fca3ee47ab82490766187c2df8269070e3bec67e8cfb02be0852074cf0700e603a43f287e11f721d840d484cb0e3a1c1c38c8ce719fa056c1a483831ab604540948387071a224c2df881f09d61ddc7c5881481d30ce46de8edd16aa0f7473c8e8d1bce334c28082371ade35dc1d086f90952205c3988ee904b61474184854100e63c1c4f5808b06ae1a5c382871919fa06a41c1876102521d94229851903da0ccc7c58f57047d02ce1098858811716bc4f5804315fe0cdc1a4848d01f21e6c38b81c510be10dc0d488af1346274418085d680e73c1c6b78de71dba08dc66980e90fc604f403986ff0e1e1c443868d5b19fa06a4673834901660e1c53f88930b7e3e2c275875704d63d5c0454161897e0e9439f8297008603ec1ab8165045200041c282c1038a101404084d309ba16a207dc149069212340e28115115e0e34392829106f503c645c8474812b27ac0218aff00c21f6410988810bfa0cdc07881a91392274433785f3012a217c0e28301115e175a078c7d90bd608f410989eb00862bfc1d284bf0cde17cc44b81c5022a22bc45d87250b2a03c441b406596aa010c03085c90ac20e2c0ed81610352237c07d88db061e20442fe819f037a0d5c2d88149066e1e6c1ef81af04e6266c25a85f5135e019408741618996058432a43f783b20ffc22a8fb913d6273c48083d9046e3b245aa825b1cf2334c28080611d1a0f7428e830907ee07641ff8561033e100c1a443f787ee1f642f943f79b7a379c1a48d6f06ae1a5c3828d770e0633f437c8383095204a4449837d1da214ac7758eff050e3c1c0d482e70eae1d845f8885b04d61d942298d5b03da0e1c7c583f6850f17342558297074a0a1c21c84bf112a225c06681650cae0e1405680750de61012201c35703790ffe38b874a85b32d5416c839885e3334c6b78264849b2a5c12642ef80b2195a03aca9700e90b660e085350a52134417742ad902207140b685b10641095642a887b103a127a126c85b0f2a15a2115ced10ac61da2039c6cd00e507c60308567037907b603081a10c81079e1c685fe83a735dc381414983860d2209dc2d90c2104a66de875a815f22e42c8404993d60ab200bc1d3027626b407c801710ba01840578795035e0124325848d0fc604a42658707169a0d3c0648148809303fc02441d3802e0d22065c7e50195056e3ca83488277005c057885d091a0d243f180f9049903de45f86d281af0abc006801304fa2d4446f826f014e049c3088995006e132c23580b507fa0ffc17740af8fc21e6c3fe406d82b6221a00bcb5501ae02bc3f28b570fb209641ab80610aba0e9c20181c1004e0bc411885cd0de203dc13982bd014212d42f28611002e) (ReplayFast.packedGroup 6 0x1a442ec81fb092e05bc11a86e281cf11e41b040e385ba084c3ec800916ae19bc2f980950b5e0cbc42f8717038a038c21c8b55008606a44e8867313460c5c57f88af0602175a071c2dd04261f642f981c50f3602540d787170cde217c19785af062e2d5402180e305ba2d540218213012a0c5c3ec888100122d5c2e684bf024e03ea071c997132a268c4e88aff115e0c042eb40dd899612fc0d440db89d6034477440d99dba14c47748ec906f903462e1863e812b1e7430c406f846e356c037408189da0642037c12904ae1d1430b8ce680731f843cd83d0801f0c5426e85d880132d54037814d00720024037849b0f2a1e6c3ce81310cf6003a03dc27300f605ba007c3a50fca2bbc17481671172095c007869880df2d543f286b100de00e43f282dd0c6e216c2d68aef05d2002414b84bf0376059401b804309560e940e1808109a627fc02581930fca2bbc4ff86950072025412b818103b603ba04ac9ff15022a0c51285cb0329012e1d284bf00960b040c0837f09ba1a2a037cb5500de02043f284d30086002414b8165097e00e44ff87e515de0ba406e890d0762009c0ad804b04521b5c16040818fca12f2037c79b0f3a04c43f2800905c619ec14b816500722bbc174812701021e6c3ce81310fca00241718795052e059425f8aef13fe1a5401c82e906ae0cf419b8b550086057c0ba813d0d4e02ac05a86d90a1a1a1c13680950c22152c2a680d9094a11f403740958956010c25985950226034406d4081804e2d54255804301020cd4194804b057a02541f6898b0e2e22e43a1409596aa009c25f8229057a0b041f3837f03de0ee42b3835c8103009c3cd879d0cf604c43ca800902ca12fc3f28aef13fe1a5401c82e902b6057c24b8175027a02ac05a850d03320142025c4bf0b6a09b41c28037058101061bf864c80130b744ff87e515de0ba406e80090c4a126c12b804113fe0374486800904ae059c45c849b0eea1f943478b5515de00e41748795001e0a2a020c7d30e260da42438888801327fc16e804109961f9457786951612012c4ff80dd05ba010426581a904ae1324673890d16aa3b2474683dd04b614741848cd30a023c1c01c8dbd0fca2bbc11b8f8b1dba1e5438b8a691ab61e5c6b7813d0e8a0e2434180ab01ee140c3988ee90a6202043f28aef13fe0b7402084cb03521c5c2498a69121a266c264869516022c2400483570bbe107c0a580eb105e04340b8810b01f102062238f691eae03ac41783390e8e1ce42b183750606041a025c04b012a2a341f44041837a3b2474682dd16aa0f7412d851d0612334c280804313fe037478387e515de1a5458480391b7a0ba411b8f8b1dba35bc6bb83a107121a0c079804103862e940dd8637037e134c025885b10be379c13e818b1ab612a401b825704ca140c094873111263ba427585310eae09ac7ab833902121b7c2b780e30326020415b81db03ed038e5aa8043046e0e041398f6906f60c0c1bf838702de0674673404181e606f47648e8d05ba2d541ee825b0a3a0c2466989ff01ba1f94577803905d2009c02080f319a6140411b8d6f1aee0e841c480390d063b2474682dd121a2d541ee825b0a3a0c244ff80dd1e0e36f43f28aef05d23e2c76e87951ab6099445f80f71b8a140c3988ee90a623d5c19c874701c6095c38b8a6902ea04f4075882f01561ce422382b71ed206642b1850d005a339c6f381330c11038e16e87e501ce16ba020c4d30096062c46d82570082067c1d5838080833da4020885b0ed6038c2a441db81561fa40ea86c10ec106760a1807a80830ce47ab8501046e35bc6bb83a107121a0c5aa83dd1e0e36f44ff8f8b1dba356c02082650a4e22fc07b87471b8a140c3988ee91dfe1d5c36f856f1ee23e0c27b830d0392229c27a8f7f1eda3d741838efb1dca3b4444981328317243457789ff0d2a2c240c5899681e7334c28082371ade35dc1d0838900721a0c0de8ec91d1a0b745aa83dd04b61474184804313fe03747838dbd0fca2bbc34a82e91f163b741ab834f0cb216c419b85ad19ce379c2d78d5b0952099428181290e62224c7748ed10a6213ac772875704d63d5c0af83390dbe04f42b780ab01ce29a4075882f0e7213641028f6906d60e2c23585a3087e169c0ce80f281cf243457789ff0d2a2c0458489971346039c3408aad151106f616e890d0fca237c4cb89a311be2bbc4ff869516022c242d780e7155a0d8a0c5ca81155a039a079c38b0ac2101410f80f282cb10e421e821082c3220433a408b811612ca09fc18506561c2a00bc84b0841002600b80090f2a10ea004c00916a90196055850c806f028401b850d04de1842004c32b00c200240b083a50b76010c25587e500722bbc0b281bb03ba12fc03286b113fe113c030859f0b6208a40c0829d0eda04fc0f841658fca1ac4004806113fe05841d287e515de113c25f889700ca0b5c01c8043087224342cf85b102b608a40b241818b5202041a1416182c21e740e1879b0012010c4ff80610fca00e457781310cf6113c21c80650b3e12fc0ad83a5112e08940b2c7e502de16540c983190d3a1c9445c80c082c30024030856103b5041e6f38386812b2434073899a80132434004404b8fca14fa004c2dd020e0d244ff804b16022bac00487e50e3221f404a839f151a1b02084cb0113fe0f6c2d286d4820f)) (q (ReplayFast.packedGroup 6 0x151c0218aff120207640d4899b11b6237453583c300cb22e42f64059939e1e6c53f879d0dea2652028cd6f1b7a08dc1c386c7111a03fc074849c809722e43d1403983b200e41e6402982de16540e6402584620ca42104009804a142c5aa8009074e1574012847f15d61f9436880430a8e070428780070cee0e642c485a3062a19c4014832f0d3608d4025860b0996074407540298a660e9c0e085470086180423285df14fe009c3e580288097070434886010c260bf433c853a80530af41f34025804a0214004402596ae00240e0802516aa1354004802516ae13945aa85590382010c2a3860100a217bc2f2804b0a720e2c150872713d6082c28980591222166c0148357069229fc53680af01c101665ab84e500dd012e00481c10102202c0254051804a2d540048b5709ca17240e08b4d00b20142025c7d90be6084c57f804b14da14140e240518a8e2d5c402811704fa09da025ca7d0be500965aa825b06723d5c16e8f691ab61a3400481c1046e3ee45ab8de707ba02541cc84ef09e2020c2248d6f0f2e1be4783802f09523a342e08e79102e191c0128a7f00a20d24669835704ca009c09488931d02036402587470eae1ad40328306804b2d545ab82dd012a00241cc84f10382020c33b85cd074e157402185470c02037403c86730b42161c13e89af0ad619c402e8457004a198c16c8461027501e60e08078812b2d5c5aa83dd00120e9c2ae81c104b60ce47ab82dd1ed2356c34682371f72379c2fc8bd10bde17947838e8d113235bc3cb851d01061be42548e79102e191c04a8a7f00a20d24669835704ca009c09488931d02036402587470eae1ad40328306812b3a346f38d5b0d1a1e5c37c84a91cf2205c6b783a71e0e0f740e080430a8e180411b8fb916ae3b7404a872b0ce63b24669856b0e62099420b8ee9025212142988eff11261d1c1154095838201ba041caff0fb2084c1968095010217cc0b686cf14da22bc2a840818fb2220419b40798cd60bca037c66b07c5014646d88dd14fe20441e8400980ea0022027c2cf04e5012e76e80da806f0e2c7b4400f8466039a004cedd018e379c6ad868d01c61e5c37c84a900122d5c01b85c11d920c2421c850316aa0f743988ee90a623c1c7c58fb91ade3d5c3a38339001e18ec77f87570dbe19a42b7830706e63bec7c18ee51ee23b447b4806f1125003e7c5800916ae3ee40718de705ba35bc3cb8037088210e47838ec9087e06dc4888edd1ab61a3437c84a90a062d541ee87311dd2031c2e083090a622bfc03c80431b7a08dc139800f099613243ba84911336339c66989af0e8a0f9c1f581290fd222e4449862d05ea0d4c0c4400f9f1600245ab8fb901c6379c6b78797006e110421c8f071d9210fc0db8d5b0d1a1be4254850316aa0f7439880c70b820c2419c80791eae08dc007826d0a7a339c3a2812911260c740cd8f68806f379c6ad868d01c61e5c37c84a9018e35bc0048b57046e3ee47c58edd00963c1c74685c1006e132406e8ce711be236c46e874510222d5473c812907ba205c4498e810c8e034406c8ee909d61d5c13583391eae1b7c334856f060e0dcc7c18f711ed2158444c8065004601e40e185b1093900de0638de71ab61a3407187970df212a402585c11e0e00245ab85cd1f723e2c19c804f037e06ec0a4803706ae3d5c028801b00461272028c1bb16aa09cc0408b5504e60f7434686f909523a3473c88170c8e35bc11b816f00ae13342398ce71ed21d1409488931d020344764831c809f012c5aa83dd018e379c6ad868d01c61e5c37c84a90b823a3473c88170c8e0ce4783800916ae17347dc8f8b1eae014403c800f04ae013a032cedd0f8a3bec7728ec91da1003e5aa89eb00122d5c139806506920d5c007808186fe087c328400f96aa09cc02189eb02de165403d835d001e159c3ee81010b3a0f9a03ccb55045e04fa032c0e300122d5c2e6879b0f3a06bc06b804304e60dec1c6837f022a05bc03d806502b603b422b40518d1a1be42548e8d1cf2205c6b785cd046e3b740cc826d0a7a339c3a2812911263a0406c80d10e8e3ba427587570dbe15bc1b98f831ee23da42b0838b09da020418a80be8097038c0048b570b9a12fc1718127052e2d5402184ab00a2070c0dd8149006e01941ab8041009609643f0876106620de43f4856707ce060444c8417082a09cc19a80fc80972d5407189eb00a2070c020814906ae00245ab85cd097e0a5c0dd80370956010c269804b00361272028cb5513d60a5c25f80e300122d5c2e6807904b21f843f1804f0ec2028403c87e30fc21d840048b570b9a038c25f8259009e2d5457f81990106066402189eb024e0b8c25f85cd038a0454457838d0c66010423582c106f61654028829f02fe005c19e81b903fe037c06a80d281070d241bc83570082020a050c0a106920de41ab80410ace13ea03ccb550956010c4f58297097e038c0048b570b9a03cc5aa84ab008627ac14b84bf01c600245ab85cd04da013c03c800916ae173407184bf04da013c0cc817705ba2d5402189eb0f3a06bc07b813d015602d40778595066e1c2c0ad857881ef06645aa804313d6049c25f80e300122d5c2e681c5022a18cc02080fb06ae0142079c03700ca01e4050c1c5022a0004138407989a616c403c804a80cb05d4032813c809f0284027861081d7) (q (ReplayFast.packedGroup 6 0x2d420b0c7e905560c7c45641398fd22a5c18f813882bf2d5473c83dd001614720adc1a30a11053619587e9063e16a20a5c2450c3600246d4414981921a820a1cb610f42152c259413f8002035209ec839150504e65aa83e704e6061434886af0535012e5448489009500ee418803a81df03cc32d80ee807700ec31c8103027104ee01c86670e8e1d5c2b1883100b2040409cc0310391020e76e8082801300245a8412f96aa05ec13983ed07ce22e43f4812e81b32644198409d8c420272037cedd08ba01bc31d84811dca069c06c413592020b8207bc9f705b503ae0a180ea818f3b747648f070ece18f407a80c70e8e03da063cedd1d92117403780c7042903ae01f841909e5020e764837d0c7a3b24037808281531d1407540758cce1d7c03a407f8706039a02ac0a9099201540e8807e82632d4c31a81c50be5015602a882a816b1cbc05a816c8253008c00d8257069e17340548442821b223c20440eb8e9e1c7a074c0ff01d20b92065c8b907dd02fe1d282570195014e7468edd1cf20c4c6de8801049e3b743448053017e09d2040c08100f203aa027c2730326013c15f40f78ac61d5c07b410b9eae0ce404080f7906203ae02c81010062072204ccf570672026206cc0d9114502b607587cd01ed01b6418808100da040405640fb950e2a1446e831681f3154c20b840e813318e47bf8571013203ec07c81c882073dfc081408b9dca01d43ab842d1062020401d81010115033e1a080cf1d06073a084cb510622074a083cf85061902667c2809882073e141c8403b9f0600ea080cf83013103f67af8f6c81f73e2c45440599f160162036cf8b00d903e67c5824680e7191c03940f78a3e01ca07ac30900e503ce323852681df147c29340ed8c8e14aa075c51f0a55037e1c78ed2801f08bc00740338066037a015c72f005500a60148b5281cf1bf45a8403380a200ca071c0511ade0e0c0198b51109208da070c7f90db501460288b5081b72d446b780da81bf139c11b40db846e1b9206bc19301ad0366094863c81af061416340d582c22d32069c019004217dc5cf837681a30b7c14a40cb8b9a1a62063cee501d2228a061c7310c5203fc07482e5100102fe6d4863b0902040c39140b5835e0552059c31310d502be5a684c1027102b603281c8801300245a940a38d8a190a050c4671db902760eb817081333e2c27b404f85aa013a04ac761072d022e01881c881073b943a888a280a308dc02840799eba01e2040c6df0add01e636f8f7280eb3bac78040739dd214c2037cee91e0101b67db857480cb3edc27e40599f7215d201dcfb909fd00c67dc84fc80570c5c3aa402786a208ea004c009004e00ec57f8b55095600ac226803115262a34534819511720d2443e839d106500c6004802b03b200c401d89eb11b623741ff876110220fc43b287d114520d9a015c009004e00c401d8b55008612ac57f88df169a03241a7802b0c6224044c588db11ba02ac408851507fe0fc415281950c561a8a028c21d074100ee0048031004e27ac0288aff00e600ec064848f169a0764226826116aa0ffc4d1804300b100ee01889eb109a00241e9802716aa12ac02183a500ca0ee438a837903861e74141803b01150196013803116aa0e9402184ab00e62bfc028800913d62abc01581d904c20ffc4d1805995060d240ca887d11720aa41ce83010ab601b428885d70ff6134a015cb4d069e131402f802a80a327ac5468aad1511012e3f483e680730c242954031804e00c400485f9016500c60048031004e0a5c1db8b5504be12ac2a38043015a02cc1f384f1068e16d415386150132128c1fc82d880630e645aa402991021832013c009004e1e6c3ce82dd139e0764384402780122d5401888df11b6237401c8b4d00862bfc48081d905c226bc013841307aa0fb42a78064804f009c0188e8d1cf22d5400583dd0a3a00a446d88dd102200e45a680090f4a07641ac82830eca02cc2d88ec906122bfc0658fb919a60f6411b8ce7062235bc6bb870307121a0c7c58f071bce01d42548d5b102e1d1439881290a56224c7688eeb1dfe1d5c2a2825d060e014414281e28073009c01889eb16aa010c1a788db11ba204400482a505ba24043d2828305c21f444d781a1078a088c16d85c7051e16a2018c0090072009c1bc83310ace00245aa834f0366088c0c9834f063e163c4d7819503521bbc4e780f5119a00c201ccb4d139e06a2018c09d006100a60048029065a002401c87490ec100e60048039004e0de40048b5500be06a437784ad139e114423480f480732d344e781a880630a8c03d40298e920ffa013c06f00be00240658b5716aa151c02181c10aba0d3c0188aff010a009c53f805907fe1f8c0ea80ab02f9009e013832f17e21a6c34886cf0642061c01c804a804f002403782e7010a0d3c5aa8547008607041d3855d005e009c1a7805f08ca05cc3f087e300520a8c3b0809d0dde04d2025c00912020d3c02f8b550a8e010c1d3855d069205cc2ca82a3013a0c2c09a83d70a4609ec535804b078500e64e781d90ec21b72018c06f0012032c5ab8b550a8e010c0e083a70aba0bbc0ba80c3120202141ff803100720b9c1708173065e01e2018c00900de032c5ab8b5505de028c061803b069e017c5aa854703820e9c2ae8173006101e64d7862e80df00245aa8b4d139e) (ReplayFast.packedGroup 6 0x3845ab4079800e0ac203bc007086101be2b68b5680ab001c0b140478ff22d5a022c90d16ad00d64f98b56805f1fdc5ab402d8a0219740da80091b51009e5ab87f9122a0dba012c0250fee1fe40b2876105550096003850e80230d5c1bb8b50801f0d5c4408b4d098a032402f82d2800f2d4400389f3121a2ba45aa800f16a600443b180250ec21fe4441885710ca18341ab8a970f2a046417c88dd11b61cec0ab802d16021b2c17f82dd017e00ba012c00713e62d54008800f152e2a0c3d6400f921a001c57489f3004e2b7400480350de622e42b3832b0022061c12b865f0baa010c04b8b0116a205342d485650aaa2a2435c854d008e20e41498201004a162c0c0800e806b011446f800900860cac008818700ee2ba40138007012e004401a8a15008a237c48689f315ba002458682570baa356c7648839150e2d4451d84bd1ed202fc02a8f0700dd01de0fc82010a9a152c5a8832b030e095c32f85950462104c1bf81d110121c9c0c087c0806b011446f890d15d227cc0138add00120cac008818704ae175404b8077121a001c57489f3004e2b745808097008a00241958011030e095c32f80430cc2011c01a8a310bae2d4201acf6913163c1c4d78ae9004e001c04b88df121a27cc56e8009065600440c38b0d04ae197c2ea80431ab63b243f486b303ee0f541f381df006a1aa4037407785260a6c2c585890b7216dc162807700860ae40e8817d0a96085c1d787370c9101de19d889916a1011e46f8661135e04bc4d18807012228844178a2514b62a1c095876103e610ac3b8812509f2261435b80d716a1011600389f30022061c0228839150605345a84045800e243457489f3004e2b7473c800b00120cac0088187161a095c32f83131b52356c34681b50cba36f40218ec91eae1acc1008a8916a235bc3cb8237045e08cc2ca861b035a10b4435868514762ab404b8f691d1a3b7440b837f05ba193c3e286230e623c1c374818b0072117467387470eae334c36a85631062033c6f34027800e2d4c008812d0ff21d840c38ae913e62d44021832b029a2a0c54481c5022a22bc51385d680230044486817116a500465a8800716aa2d4c01381271e0e39e47648de7001236a446f82ab1ab61a340da865d09520c4c6de890d10c2334c122861b10020df41ee8e8d0c7a228c03a87571eae002c3428627015a1d1c11b8043002212446b7826500a601e404c8f6903360c941578b4d0b6601143c280470cf9009e5a880770fd227cc1b380f901ea00445748a1911720fb45aa854d008600241958257083203f41398413067615fc2c285b7011e12d40138495023503e652d80d716a103d600889f315d201dc3f48a1911720fb45aa854b0a9a2d4c0048b5101fa15fc2db85850656095c20c841504e6104c19d85cf01e901de57489f316aa010c00883e5117228641f383d500120cac5a98257083203f420a8417067615fc2c285b90b6e03e44f98ae900222d5402183e707ca01dc45c8a1b092a040c004801116aa010c1f380fd0b6e16e42c2857f07aa106419d832b04ae009c5a8410384e6296c06b8b5081f303e40c2814d16a103e61398b510b9e03d6013833f099617ea013c417082a173c01384b510ce198a03bcae913e62d54021801107ca22e450d8a1907ce002448680fd0b16161403b8b5315d2237446d8a6905da03d44d6893f0dd6119207ac0430656044c1398a5b01ae2d4203bc89500860cac430811304e6296c06b8b5080a72d541ee8e8d1cf20c4c400863d114636a42ed80530b7e0f6420d402d961a0bac34a401196aa12ac4d7890d16a600443fc87f70ec2265a008c009000e24345a9817113e62ba45aa84ab1e0e3b2456e80770206356c0088ae916aa12ac4d7890d1336132c2458b5302e201dc0048257096212bc5a8838b0ac20dec07c828b01fa16dc2e740119ed22c2c0378011014a2d44016825302d501be7ab8b5507ba379c6d4868d036a19742548e791d1a205c398800b0d0a3b7407a87471b7a339c0d18d6f0c361d14029806f0dc20262081c007121a2d4c57489f315ba2a5c17c8a2506cd00be0b4889a800f2d44017800916a6021419581c10e6a157412b800716aa20142a38399030a162403380fd09a20eec2c1860a81fb095c20c8413026d033e0678ec911463b94344820909c6099c07e8f7f0206041c0e481ab1cf1062e4d5899682ff018406a403d807a2d4a09bc33b06560c8c033403d96a2054401e8b570bf206740b18297068d044608d8733022100f601e8185031500f60d0890d007a0d540d9887701a604dc4f683ad02de02142ca832b0382069a01ec90d02a204dc574818b030e06140c181b3075a2ba44f68a1b14b20f1c48680090656019c001803d02fd06ce12c825706dd069e12081a5865607041a581fc834324340b8419d852e07740c1818a8323006400f802100cd062e5aa8043075a002419585470382080c2ca865f04ae14cc5ab417195d22c340b8414d952e05320c4c23716a106062dc85b702f905fe0d286ac82fb12ec2f4417b96ae111421982590baa2c3406941718fe219120b6cce70212186c18881b508462d34435855f0f060d4c03f40e986fa03a4398407f99ce01fa074c0e90e81045e4f5884d06621fa408b404986aa01220b3c5e30ba216f41b3415b862636f46d48311036a19740ad4165810a)))) (q (q (ReplayFast.packedGroup 6 0x3d437b400780120cac139802d011e10642098043169a1e9407a8135000e2d34004832b005a023c02187a501ea04d402786f709c2095c033857d0969001e37b804f000e138412b80670af612d2003cb4d00860cac00380f5026a013c2704093830a209203fcdbd0a8500c63a3803080f3106429b40778b1e26bc025406f8a0e0712036c8390f2a0802018c7990061012e5a689cf09c2013c2384047952e21340fa878b11be081a022c18513d605341b38a5b01ad00160028b50805f1d040c488aa800b00146ad837f004a1734025804716aa104c746815f1cf2236c46e802f09023b2407f800904ae0b7403e837b00823d5c25d84c9098e3c1c2168ce7008a13246738b5500823c1c0128f57046e0b746ad8e8d02be120407f806100da03543cd86ba80db068c73c8e8d00120c4c6d48dbd02b6186c40b873100da35bc3a2406d80721d1c6de8e791d1a00246d488ab0e8218f44518076808b102c18785670aaa3da40368045004a27ac264872f110216b403787e907e2243c36283fb02aa266c321893b12721e1a037c4c709762d540218413075e0eec1f38601017612c40a1818105650116308815b01420112036cb5500860b2c16287b90f6215341f3400586fe012c0238b5508263a340af8e7911b6237401784811d9203fc002802500120c4c6d4879500da3d5c2168a9713d6046432786c3068a074437887b51e0e26b40308b4d19ce334c18881b500de119c0508605013e35bc4408747021236f432e861b031a21ac39c807f00f101be01280091b520dfc5aa8413152e1e5408c87b519ce0c440da89ad19a62d3437880611356193c7838345150e3d5c746815f1cf2120407f80050626024c54b879502322d440128b5500de0dfc20987b519ce2d3437880610c9e3c1c1a28f571d1a057c73c848101fe001400483131b52090c04b84db01a9025e6de818d1ade1ce40b6807f0706038c40b874101d218f401c88a30e8e01da049cb51031a1b2c5578d6f0e7204240718383084621ac40b873100721d1c0498b4d04ae28ec515819f06ce10941c9809d059a2bcc24c89311441024e7b480c70132228c3ab863d08ba1d0476e80e7072a36f203cc7410c7a020c45187571dca1a24040407780ea1d5c0408de700a501be2dc85b708261bc4030880906fe1c9c0e883450b9a095c0c087b9064e2d4430881470b9e026c10682c280db0dfc01285cd0096011c746815f1cf2236c46e84811d92243c4888993120206bc7838edd0d26027c673802509023a3407f800906263d5c2168a9701ee0d643b1874706ce12dc01888310eae117439888171b520c440da802b1ade36f432e81090a11012e0238b55082600bc012825714f629ac0258911120217341bf807906aa01b40428b5080db2d542a38043075e0eec23788b906e2029c50c8649042d012e012804716aa29ac53d8413005e095c025808516a1012e01e85470ad60eec4cd88b90b0614a4296852f100a1de43c54047805e00940238b550826012c5aa8413122224042e680dd03a202e429083ba809700f42b58996808f00bc023806d0eba159c5aa837908261e545a880c11702010c05889eb00961032036c02f008e0094037879506562d4441c8b550826010c03b854b0a9a024c004825701620dc42c180b700da06a44d0805d092a130c25c89ad0d7e1ee40b58183053216dc1e5409387da26bc255899680df0dfc036848916aa01bc1ea804280ef2d5420983bb07aa160c332406f8fd20cc2036c40f08262d52023c023004a243c488890b120207142e6837f01ba0d841bc80bd0b2d00be46f8735005e0ff4200856716aa0e940d488df004a27ac43c8a890fd20c7c5a881cb05ba0abc4e7821e805f2d5446f84811d923a3407f802500120c4c6d48413074a0e9c78381a909962d446b7806505ba273c76e837f080e087c02f82af19ce0424211802f1ab608dc0cd87451eae1d3c7b4886b1cf2057c022c817013e1cc43a3845d0eae0262017ca970a2d009e16e8b50804b00d401e8035008e0d543a68b5509560e9402280250aee009c01787610656010c5a8804102f61654037816f01ae032409e8092808f00d45aa84ab074a0024022857704b200bc02380430ec22d44020806d08c501be5aa806d8832015c1f38123077100d65aa802d9e0e2d440228847056a00d43ac817b09ae3d5c03782dd139e002404b8cd3005a3a340af8e79005e011c3b08997135e0c4c6de83dd1b5200946ad814b10d6140c03b80db0e8218f410780ad0e8e00946ad8339006a036c3a080830eae01b47b48a43147604541bc407780860cac0e083a70a8e0bf202ac32b0306071a027c1590dce043a003c0cf04ae01dc2e680550cee16e4069804f01f20ea400340f98b72173412b80f90b72173412b845b097618443dc82810aaa1bc402e827d03321eec2d540f986f6112c230837f0c220cec16288990aaa1ec40ae404f882a105c2e7804e81eb26bc255813480531cbc01440e1865608cc267409b858a026a043c0cd010d014e004805280232204008400784ae001c13f403380662d42067c257000e129a02cc42309be1bea018c56300b2040401881c880cb35bc0048da903d100c60328007006100960128b56819305845ab403b800e00ea063c007027502fe00380c680b3001c02c408b800e022a040c00701010266003810a812f) (q (ReplayFast.packedGroup 6 0x35bc2168193032e008c78382571b7a36a42e681290022339c20e8de7021212a404d8f570c36205c31e8ec9041e02b4451874700ea1d5c04080530e8a356c3db8044801f009412b801909560e944f58b51006600dc2098273082e105419d8193004e00d40078a970a2e1b2c16d80d900e22abc2e6843905c604a444a801105760d942f3841d01562d84432842f0c86063c310801e801f002412b80c108c60d54007403780662d441d2802504ae00642e684bf02a20b74020801102de0cec0c982bb015600dc3ca832b018d00de20e832f018e2a5c05080d9084d00d63ca832b1072024a019c3a508322d4402b89eb097e048c20682db070a02f40c181bb01c100ae0048da90d1a06d432e85cd014a029c6f38b4d19ce19fc4e781a31ed23b7425488170e6200843a3804680530064002816e804300e43e68072803f27ac0048a970092059a00cc02516aa0084021832b095605245a6801911ba236c0158b51002e00a404b401996a22d5401082370656010c7648097097e10e47468b551cf2002c1ee851d1bce00246d484ab0292339c18881b50c76007c00c80af1dba0f3c04f8f6913d635bc42681091ab6108c3a28f5709521d3c0998817018618f405d88a304923b943f98098804300242418da916aa39e4005863b003e0064783803513d6009c74683dd0a3a019c6738311036a008409a8edd006601340138037006a236c46e804b0d750136339884d079e356c7b481a308462d446b782370e8a3d5c3a7886b102e03cc3a380990eae02ec76487308097025c5a84047811601fc3944033806a00cc013803701ba237446d88810e5e0ef2019c09716a100860048da900ce339c18881b516aa39e400583dd1d1a14744f5832b006a3c1c04780430e5a18ec010801f135e26b4027810f19a601a46f3825700a2018c14d84231eae0d5476484a9008e140c6ad873104a203b401987470c7a228c025803509c2025c5a8404b80ea1d5c19c80c8806f00246d4806719ce0c440da8b551cf2002c01383dd1d1a14744f5832b006a023c24180430042007c3ca879b0f3a356c3cb8b511ade3d5c3a28423046e025c3a7886b0a0601dc01a8b51012e22046738e8d1e0e023c3968021003e18d43628cd305ee18f410780b90e8e032c4d7804f021e012c764842f009a01ac76e88a3099611b401b808a819700d4783801f003204d405d87570672032203bc4370e2e04544d789ad01ba01dc1c6810f009a01ac23640c99dba18ec04086891dca3b24451406796aa39e4005802707ba3a3428e832b006a023c021806706722d4404b80cb0f2a1e6c3ce80c9035e0bec21b40cb804e2d445aa832b006a025c047804300ce17cc06787ed0fde032a067cb55006a009c5a88097067239e400583dd1d1a14744f585f30d760b243f687ef11ba02540d480c90e3a1bb40d840cb81ca10da043c2a7010e05aa057c08f01ea008400f84e1009e0982015c02500120cac1aa82570321005e5a88b5506723a340af83dd004a39e400780170e5a120c04b802b0e2e02bc31a8cd30192339c6f38b5100122d547ab8f071d1a39e40328da90f2e108c6ad8d6f04ca08dc3a780b3102e0f740af82f70c7a02e43a3820f0b1a0ce4012882d0b7e037c03a875701023b24364402b96a2005c46e88db00560b72064cb5100ca00246d487970846356c6b78cd304ca08dc3a780b30c763c1c7ab8e8d06363da47648133013902be5a882dc805700945a880970d75005e00788dd11b6237c004833913d6356c0128d6f005602245a68ce70e8a005c057801d000902be057808d02a6028e5a88065001236a43cb8423046e1d3c0598b551eae3a340af80431cf209cc0b7800300ae028c44c401791be23745a88b5513d61e6c41c8017003a001200bc32b0126010c2ca816f002e03c444c40af96a201940048da90f2e108c11b874f01662d547ab8e8d02be010c73c80af0006015c44c8419014502be0218009065605bc0c286bb0b52031c24e854b08c60cf40c040a3861e13747b483e701ea04cc05f408996a22d544f580430656009402f80a50992225c2ca80eb02de024c0c281c3036e16a41c284510b8d00ae12b8024801f009412b8b51004a2d544f588df0192010425580430656032c00f8179001e00ac45c85d70bc602bc068402b804a10e406580890012237c19583f5005607ac32f402b96aa12ac5a88009032a237c1fa83ed008200944f580c90196007c007808f02f20a5c021832b0056002406284bf038606dc0f287dd070a0a3414d8701080a0b7c2c082190b8900ae3858017030e060c457836702d6178c14680cf08f623744c88b4d014600aa057c8db11ba12843978113026202ba068c43911be09e446d88dd13222d3435d839b0c85033e06285f10b020342065cb5516a201042ca89eb0956237c021802501920cac16e888111be236c46e872f0d7616b403680cb002d032604b8257097e2d54255815100860cac02080c704e60b040b783e707d60e143f488b9036e0d32063c0930c0e06dc10c821b104d03065a8832b012606140e1814d066102f614b873c81773b743e2845c8173083c05640a18662237c09189eb150d027631e88a30ece031a04dcb51001236a46b7807f07c2339c084403182de06b424080f3041e00c204bc2570b9a034a016c08f028200b40134067935e26b41e2402d8f4a) (ReplayFast.packedGroup 5 0xfb2000c00d00060064157801700060abc0c2814d00022374198400180060cac04981b70002002c35d8b4d0032022200bc017003a001200fc01904e60034378401b80c2017402f813f02d5005e44c816e802b12ac4d7899a8027132c03c861c8023232c05b858302fd00360018567001a0abc2ce81770f2a1e7423a8b5107820efc0e5400d96a2004c2b380250ac23da44f582db1d9200542b389eb05b6010c009800b003200340828011008600643cd80350c1e09cc03d837f00f900461bc86b911b623740a6872f030e06143d7827300f611d430780b100f900364f585670032004400686a50a0e0714543401599a600247ab80651b521e5c2118d5b1d1a057c73c8d6f046e3c1c1ee82650e9e02cc40b873100421d1c04c875700ea228c31e81328023159c005801913d6003416d8507150e1e6c3ce81c5035e0042009c5670016006425583a516a215844f582db001a141c5438a89002607144c980910021004e4f582db074a0064009850713d62a1c3cd800b0f3a02d43978a89132207145a8803500860cac255801902621b1411c83c5092a08840f382c0802702245a6401187f602245a6400d80861fa40a6889f07cd000e0128009003205d4131808d000612ac1d2832b027200342b3806f01f5003600b800309560094004808d00860334195811b018a00540068013010e098c00580110956010c08d80ab074a00644408121022212fc2b984291322018406083f280230e945a684c5023a047c008810d0b6e194a00bc175001e002a008c3a5098a11ec0a284090be2198a007ca9709b61d8428b4003804a003c5a6800311b6242c27481a9071a132c4e7821e800700940078ce7169a05d400887610352132c4e78de700060e2c10f40038ec206a44e78edd004a00246d48311036a3d5c7838e8d00323da419c89eb16a235bc73c815f012a08dc0848d5b0182108c3a284a90e9e1c7c40b863d017e000c018401182ea071400580250012023413184db16a227ac3f687af030e089c0a68355002e0cc2007c0a50049002e5a8800f1e0e0f740128009062636f46d4801900220ce44f58d6f00ca39e432e800b0052000c01f80570036339c0848e8d0b26186c435801f0f2a0cac6ad8f57046620e43a2806d0ba60c6401781870ac20d9c7b48a591d920ccc04e401f803239e40058011001e006c5a685931d1a339c0148057007e00744f582731e0e0f74012801f11be0ea41d18331109a06a43f485d31ab6072c0db8f5704fa3b24015401f9ade27ac19c801902460b6c6ad87450145006e0088029003209cc26640118036009c1ee8e790016003c01a8e8d0a3a009400480650cba))) (q (ReplayFast.packedGroup 4 0xf7431e80830eae3d5c26f851b1dba17945a881c10bde0cac0498547049603cc3a383a70aba07440068721079e004a00ac0050012002c5aa804316a600045a881c10a8e085c00885e50bde0cac049824b0c02237c0018da900ca379c3cb84df084612a428d8bd11dba3d5c7838e8d0aba0f743d58a7b14d603cc73c83670e8e18f4041875700260e2c39385130541004e0028f571e0e3da419c856300761a247728ec91145002e5a98001010a2d42001c00b16a600046f38b51001236a467380850005002e5a88b5300021164005401196aa379c0048da916a62d4400080850656070476e83990bba024c02a84d5074e13bc3e28f6900b6339c0018ec906723d5c0028f0716a62d4400080850f2e01940048da900b23a3421184a90f5603bc3a3856307ba18a422e875700761a2477288a30c7a39e2007cb550a8e02140068b55074e05ca006c5950349002e2ae80a500be13241af814f070a1012001cd6f0212356c001400596a600f4000400396a235bc11b80a880032d545a882dd0002002c007843480030034001800b003200043cd879d006a004441c8043065600640c1806d01c200142ca4011855e004c00d801e8003010c195800d0016006400081770376072c0c180930fd203844f5811704e605bc3bf88df11b600440d78013002a) (q (ReplayFast.packedGroup 2 0x145a98b51000202140e0800312022d34170856b0656024c003400996a62d4400280010aba000c0048005000613243eb8b4c80131f5c5a6805f076a2d540028b530002000c3eb8b4d16a2021402a845e8007005406e80051e0e000c7468e7916a600040088de7001236a4032800b0f2e108c25487ab16aa) (ReplayFast.packedGroup 0 0x5a9802516aa002446f800716a22d4c00280010aba000c016800e800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a0082050000000400004000000000000100090800004a0200020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a0082050000000400004000000000000100090800004a0200020000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a0082050000000400004000000000000100090800004a0200020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 45, 53, 55, 58, 79, 84, 87, 100, 154, 174, 204, 206, 213, 219, 229, 231, 235, 250] 0x40008a0082050000000400004000000000000100090800004a0200020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j7.mp hpred)
