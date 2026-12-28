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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10be52a8a5316c510a65848b0116c5109e2d98bb30b5110961858bb1060d108e58488851669107e5238c15149510763ca8a8688071d9c0ee43ef84ae16ba1f0cb510aba0e4a1efc2570b690f767e982171fa90f6e3908b4c87af1fe43fb81c687ab1fd43f981c687a31e5454343cd93fe2a22115c22b16a10f2e43c839685a737441698dd2878b24840e343c38bfa2d5c4ff8a8687771fc45ab43b7842e178a1d7c34b06210eae2d68b56873f0ea41d181b6873b2bbc569439b8636097c186439983d21d843c8875a872f0944188439586222edc1854393844a2d421c8cad916ad0de64b48378871f26ac4d18b628707111422381b686f325b40ee43778282050c0e643738b9a029c15b436d977220021b5c5cd0b510da645a8a5714350d9e4818907038d0d962d48363888210fc0db436185822e8c15e435f882610640e6435b9fea4012148c2911c710d661488e3686af0a4471a4355852238ca1a9c2911c61087e10f8d488683087c6a3433f843e351219bc21f1a850cd610f8d4084f309e469d433384f234e2193c2791a6d0c7e13c8d34863b09e4699427f84fe347218bc27f1a350c5613f8d1885e709fc68b42ef84fe3452175c00b1a190a061408cba85b70a0465c42d7850232da16ac2811969059e0b38c9a84f709ec64542cf84f6322213ec27d18f9092613e8c7a847f31b411f824918bd0ae611f8c5a856b2d143b742b196860dca157cb4d0152132409942ad887606da155c55707161012154c73b0e7a2d8a152c1e70d4e243c34d4137826e2d32151ce4d071a393a148ce2d000238ba145c22116a10a2602f8b50850f282c50681c684ff34440f48d1284f334bc69881a183422d4213bcd1f173a3482127cd4b1a9a090e0eb8b50843f34f40f78d3e843b33f467d8b9719a5002e65f800b04ea0a0467b821d195632ec665800b0502059c67b821d19f2337c6708cd3198e32e41438ca8843b33a46738ca11716328a005c28905160a0465e8275195e09fc64f827b192209e410f8243049e09dc10e800b20064004610400b801630ba10ec21d187909de13b8c46849f093c62a42438486319210fc21f18e909e613c8c82851732fc6674289850209d40b38ce319ca334c65f8ccb197632b4143cc9b19262e1464a423f847e31240f28c4a847f08fc6264281996207b4659427582ce09fc64e416785020a1c13a8249047e31bc6388c6918ba317c62c8c4d02ce312a143c27d18fd0a0613d8c8c84ff09fc13e8279190109fe13d8c8e84fb31dc0018c7884f732140f38c8684f3087c13a8c72843f090c10f8c628487093c1218c52849f09dc1278c4484ef09dc13c90011ffe307a13cc00b185909de10e8c3a84eb087c1248c60843f090c10f8c508487093c1218c42849f093c13a8fff1ffa307213ac00b1855093e10e8c388493087c11f8c4e843f090c10f8c408487090c1248ffd1ff6306a124c00b1851090e10e8c36847f087c61f823f04863fe47fb8c168487002c612423f843a30ca10fc21f047e3fec7fc8c18847f002c613421f986a08765a38c3080172d0c611400980122f64005421980122f5c005421780122f54005420b80122f4c00541f380122f34005400780122ef40054005800a2dcc00341ef800a2dc400341ed800a2dbc0034003800a2db4003400180022dac00141e980022da400141e780022d9c00141e580022d9400141dd96922d145af41cd968e2d0c5ae41c7968a2d245ad41b796862d1c5ac41b580162d0400441b380162cfc00441b180162cf400441af965e002a0d6cb2b001506ae4f1800a8353228400141a7913a000a0d2c8970015068e3c38006831f1e04003418d8eaa000a0c5c7530005062636b800682f71b5400341798da6001a0bbc6d1000d05d6367800682e71b3400341718d32000a0b7c681000d05b633f800682d7191400141698c86000a0b3c63b0005059600386390009054e00386370009054600386350009053e00386330009053600386310009052e001862d0001051e001862b000104ee0018629000104c60018627000104be0018625000104ae0018623000104a600486210015049e004861f00150496309800882471834004410b8bc20022083c5df0011040e2ee800881ff176c00440ed8aee0022073c4e10011039626b800881c70e7c00240db8736001206bc399000903161cb8004817f0e5400240bd8726001205dc391000902e61c78004816f0db400040b586d60002059c367000102c61b28000815f0d8c00040ad86be000204cc35b0011025e1ac8008812b06dc0024093836a0012042c1b30009020e0d88004810306bc002407f835a001203ec1ab000901e60d4800480ef069c002407582f60002039c177000101c60ba800080df05c4000406d82d60002035c0bf000901a605e800480cf02ec002406581720012031c0b70009016e05a800480b302cc002405181620012027c0af00090136056800480970214000404781020002022c079000900d603b8004806701d4002403180da0012017c06b000900ae03480048053019c002402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x366c307cd85066b35c418ec24f1ab90bbe6808248849f143c1278335063a348c67f82ee849f093c6a7450f99d60d6e6608cd4844b316411242db98ae0892140c35b05020b6c7f5428185023fca1adc35b0a1e0b6c7f4450f85023fc2105c20b1f56143c7d0420b84163ed228dc51b1f52143c7cf451b84163eca284c5091f4e143c7ce450984163ec21acc3590a223cda1acc4351e890d5e1ab85111e690d5e21a8f4286ab0d542888f3086ab10d479f433f867e0d541518e5886ab1454733433f8a2639d219bc337067e0a8c72b433f8a2a399219bc5131ce50c9e19383370546395219bc5151cc50c9e2898e70863f0c7c19382a31ca50c9e28a8e60863f144c737429185220c7c2a98e1c863f145c71542f386b20bcc2a98e1a85e7145c71442d586ae0b542a98e1885ab145c71342cf86aa0b3c2a98e16859f145c71242b985720cfc13e8d27064d0ae61278d528493092419b831f05e63492124c24f1aa1089616a82250a120b3c12482b90a3512ce78e89af1e35077e0ef8b5503c20214259436596ae17241b241d196ae17341b2417d83d207440cc817c8c1b079c350869a8c17079c354869a84330864594408783ce023404345038ac62a1a051c1e70186028c043450183ce14020f2c1e50a05182645c8ae91281111e0f48446899b079c26644d589aa2d5a256c1930959181e0f481cf033605f2211c1e70d3500260048422878717fc1e1444396ae110c1b5460586360e5a300c7e3054917de032804d08dd17d6027806908dd17be23a8b8908dd0c261848ba9061907f60fd8b9b03f905e60bc8b4c818307b406045b18b622d5a2d4c5a916ad17ae00388988bc700044534217842e2c722f0c005119d177e10c861086df00041b741f383e627a22eec1e902f9176e0f7878c8bb3079c04343e587ca2d52016c1e500590f8e1f18b54874300141d041b983de06e2111c22316a101ee001807a8baf07a43ad435d800e0d721f6c3ed16a90fae1f58b5487cf0f9c5aa45d184322ca22e7cad916ad16f60048b348b772b445ab45b395b62d5a2d7cad716ad16b65698b56826b04d45a6413382662d322d5c5ab16ad16863928b4c8b37079c34d45978e522d322c7c7211699160e3938b4c862b1c8c5a642d78012185a13ec31505ae34146838cfd19f608740a48ce719da335c65f827c85af160c16b8cbf04fa336466082d5044a142416782490a360ae462b8b7918b1160e16b8cd319ae32fc13e43bd868a0c4a1dac3b5077a06da271cb57161a1fc4271457b96a2064c117822a827304e45a64579880a10241bf80350399146e28d8c6a8a17142c7e445778a163f1a16bc2d719e514262848c96844b08946524575955a2a1a2b9cb55008201141f3457181520d3c15b456f9f462ac47d2456d9d42106c751456b9ba220946e945699de225bc779455b96aa0f9405f83e68aa7384c1a48e108aa3377c6f08dd11ba637145dd8dbc87d30fa45aa454582222e3c0874541935e2d541d383e48a7f2d5429dc3ed16ee0fa229cc5d301420ada29bc0dd0bfa0c4a114c22916a114c61c7899a822b04645bb81148a57174c15b45278aba070429e451f8f221e640e3451d8d961c82213c42716ad10ae0c3829485d7061c19581f884ff1e6c3ce81c684f307943234277921e242c0e342759d4210ac751421f933230144ca4167935e2d541cf84b2801709dc28e821f04f209ec696827f001632fc0b38cc705d6087466d400b85d6087413a8cdf19ea002c687451d849e355a13bcd6b1ad2147413b8d5a8a3b09ec694833306820c5e1278d5484f70c5c28e82d719ea09ec13a8ce08a3b342c16b8cf119ce33a46848cfd173233ea16bc27b19ba32fc13ec23f198509ee11f8167199108fe16b851d0a3e09ec13e851b047d147e2848c988a3b0894653451b96a231a40308c668a2f387c0038e208a2b396c0028e5c8a2739a446f8e6a8a233cac2658f2c8a1f2d547cc854f1f35142e7e284db1f850b6e7f282191fcd0a067f680091fdd09d60b38ccd0502089413a8caa82cf0b6c285850902cd142e1128ca88a13324c0488c94832b06541178228844b32840558ca284432d4411080790449141e5ab890d09a9140e32786468a032454352869a89fb06840558817056d13ee50e8bfb143d13e62e9819709eb129c272c0a10399065e0cb84ac89c72d5c5688c0715b10ab621b82ac89c316bc5ab44df88d602f423844dd93ea27dc0e344db95da16ec5ab44d98e5a077226bc25304aa06da26acae913da2b6a269c53f0a862d82268c1c1099f061411781fe899b095404344c18196033c0db44bd89e213bc0db44b78996103a083c0050216041c1d044b5969a1c8c0ba872089670d7c1f344ad858e0afa253c2b7057a01f4252c2c9039912867bc8a5b1ef5125e4be898303b9124e1af840c892327e45404295852a2e0c14c448f869612360de839487bf17341ef42dd9ba20b746e940bb96a210cc2ae83e1080a088405d807903990f1649183c488d33f2c2ea8fcc88c7248c4cb4227973e089a22fca031402071a22ecd871b3911666e882cd1ba5115e5a8822b17420e4a227c5610815111e3b1875a82f305cc0bc872484173eb41058fae888b2ed418443cb90c60d0c1e5413d827a2d3221ecec51db110d679c81f31e7510c67e784308867157420443dd87ba3f62218c3dd1fad)) (q (ReplayFast.packedGroup 6 0x3a143288e99087a3abc32b8ec30cbe3b543308ee90cc63bfc3348f1307ba0d5c38f8f5308623d8431a8f711f0618c21f7cb570b9a0fba228c45108a60ada3abccfd0e6633ea3aac1870ed60a6a3a9c9ed0d26287a3a8c6710c7a071a3a7c1d50e9b0d0c187430d868a031c186474b844a0b6c6b783348e9327cc2d94747935e12ac4ce4745882a105c5b0438186be0e0420746b391721acc49f473d812224fa39dc08f05920a6a39bcb510686067c114426b8fca09ac398c34306211cb67468eaf1d621ca62b68e951cee3a02393c3dd0c6a10c438f472581a60c6c2fe83088e47132c202463d95d222bc50c400b85b618f40058d6d0df9002e15c800a8e433d1c5028f4885b7347c0c38d20844b2d5416d804904491c7e7f182808e371b142cd47198aae14f201bc1c9006d123e063848e889f0e2c22747178bee17d408c471581561b2c2374711961a27fc56e470f8996273c23a414999fa052467d470d81a6265a385c1c708be1dec1cc470993e62b7201bc037005905b62d0816d0b1d1c1e358893e8e0b2f844a344238d8a108a212c1d506961092381c38706dd022604d80888db73b0476b8ee90db51b86365881a884310840e6424986861b82120cd810482360a11fcd6f0c1d087611f821d04911c0675586ff9d023a5237ecd81046e360a37dcef1090e3bca37ccf5d1ed91bde6d48db0892f3bc424b8ef282e705dc0b989428deb056c0e6417b928e05ec49f426782aa0d72132c26504ce06da379c25b04ba06da36dc65d0c76197c789866106ae1b6a375c81d0dd51bbe1bb813e82bf33f467d815982b2057c0e646ed8bae071a375c82316c51ba67748efe811302242ec46e39c7622e471e46e183aa0c1a343c05d0d0d1b7e0dc81cc8dbb147c54146db8cc63d4c36a86d99ec21b5e7b88f828dab19a431883dd0c6a0c5c2188340891f0c8424746d3869a2d82368cdb11b89068e50c81a314411b3e363859a8d9b17342d446c3934e26d421746bf96aa151c35dc04307c90aee15d8b9f05791a5e13486968d73156c33c81fa884f2d5c2e684268d6f058c0b08b608d6b2ba45ab84db04ae1382357c2c703261a2a356c0ab0152163a355c3430625135e0db84d70d451aa60c1819b0bb910ee21d80cd09991a8e0c181bb0bb91a8616480a105751a7e3c784468d3b27bc4f881c68d37216c34cc79510a51a5e06986768d2b06dc26b817c8d27295c52c81dc8d231aec306468f84661a3602081fc8d170afc5c682c0844f2d44113839286a31e5454b8a8a81a30eb406881d8867b0cf41a88b608d1302ac363846e8d0f00dc06881bf00591a161c4836e8d0709bc13681b68d030cac04681108cff06642ee467d89da13ac0db467b83ee2e940fc4679845e08cc0e6467786860c840de8312899b029c04684cc8ceb0cac0c181f88ce72d5c57489f30b59076601c81d9005919c64fd89fd038d19be46e89948cd726bc5aa854700860f9a31dcf011dca3b2476845099efa1422316cf591edd0d567a68f2106a918ae77b8f0a8c533b3477346279d9a3b82312cea71d79188e1518e908c4339f474845179cfa3a5a289c5170a25187e6eb8dec8c3b375c6f946198a16370230bcdad1b8118566d68dc6866b0cd46ce424f849e35e2309cd5f1af118461278d728c1f357c6b945118a22183c3168f4e8a2314447ad460f8c1e0d543158f228c1f0d4c3148f0c86a70c7c3138ef8863f0c7c3128ee2863f0c7c3118ece863f0b3c3108ebe859f0b3c30f8ea8859f0a8c30e8e9285470a8c167831f06a6390a151c2a31cfd0b3e30782cf0c323812307c6030c2e37ba301c50f0c2a3762287c50b0c26370a285c50b0c2236ba285c3350c1e367a19ac31d066a362218ec24f063a35d2127c2ef049e35821bacb21130d0d6e3018374847f08fc31d4249847e33b4124850f1a050bbe11f82ef06b633ba105c20b0a1518ce319850a8c6f082c31b46698c6618da333cf751f1119967bb8f868cc73dd47c346619eaa3d9232fcf1706b119767778f048cb73bb478246599dde3c0a32bceed1e0519567628eda8ca73b1c76c46519d3a3aca327ce9f1d65193674f8eb48c970cfc74445158a2a3a22148cdf9052119266fd82908c3737ec30d46479b9e378a322cdcd1bc5190e6e78de48c8336946dc463f9b4e36ea005c00b1b2918f60058d928c7733b4177423f8c7608fc662463b99823362140cfdd05010d067ed828086673f747f043179fb63f8213dc27b1af90ae613d8d7a801709ec0058d7e84fb0ae46b1427b8c760c5c1a0833304fa09ec695463b8572359a31cc2b91ac90a067ef828087bb3f441ee450b9f82142a31bcfbf0a1515de7de85768c6b3eec2bb420b9f2e082a319cf950415146e7c9851a8c633e4428d45099f1e1422317cf8d0a1114463168f4a86b33ca41ac43579e4e0d5a21acf25086a14447994435886a3d02316c62b0c5a3c7c2888f2e8c5b10d479e462b9e1218a677a86279dbe189676586239d761886752861f9d1e18761518e7a867f392419f45159c960cfa19bce47066d0c9e72283268a27390418f42a386a6144c28a8e3f0546394228ac5151cbd144e2898e6c85233834148461b9c1e0a42179ce0b05e5154e70482f285ab381c16a45179c060b3a1a9c61906a6145c70085531c29145e28b8e228c3337ac30bcdd50c2b36fc309cdab0c23) (q (ReplayFast.packedGroup 6 0x2ba43c648d990ae21945b1442b919a10aa46bc821022923561a282bd00fa0ada469c5570a1923461eb878c919f0d1415b47d786321f5a466c2cb058a2d82465c09d0271232646e8882918f06841cc48c5881e2dfc20548c38fd21fac0e348c189621d1245fcb4d018d22ee25887c0916f1dec2eb47df8fbe1c42459c0f501e60faa458c5670a422a1a456c2c9011e20c2455c68b058e13d2454cb5713e61cc2453cdff065e37f213dc27b1ade35da376ceb912223ada338c6710dd9229650b8c0d14311ce639c873f03b9228e0178029805208021bec37d06dd228602f84c50809227e11a823116c122764f983d715b9226e352859a91332084032804d0181225e5448bef150122567748f711dfe0d5c3db44459ab6184c6c58d8d0dfa35b4307430b81a60c84222830a8f8709dc3e1489392221f0a355c2510d55224644085a08d33220434c488f886a3bec77e85691dba189a446c2990fae02141af488b85120a2a0f2c13103c9222626c87808e63243439848878d262882441c919139e26520f2c51f03c921fe6e882e51ba51eee1af87ba90f3236c46e83d48e632ba439846dd952e1b72323caf5042d190e32386431ba2374c6e48bbb1b7921de46e8a8290eb0c6c439c25f06251db60088017055a0e1425f846a8e632d5c2d68bf70b6519860ea873086b3339c65f821c864f0d6433042d585aa0c9a15cc2b91b1d09ee13d8d90867f1db47b14337866e1b8c19f8e8a90e30cdc74340e1866e3a1206fc0df01c1159e2b38b508e0700543814815828e2052437c5ff0636034c0ea86aa90db1f943ca885b10a520ce25f84cb10c11b3e48086a70d9d1f9e0a388328e931d245ab472f90fa1cbc18a46978bfa1a5a366c7e516ae1f9c366486b8fc61a9c2cd46a983761aa21d8cb5715d227b456941d987620762097c14b025d14ee29d8b5490cf246c3674037819e00da158c8b90561184e31c861290c326b44cd482b8fba20aa428c8dd11b6071a427caef0b5d21363f285ac90972ba45ab43579e260d5a424c1d310830174016483b8a9a177a381c67d0e0520e64f98ae90b65038607081b6906f1d942eb483593fe2d5a419c131120622fc40a483184be20be18d8296822f045c5c8810e90571a9c3e6470b898a128a097c13b025e1f6c385482981aa03640db465f8cbe1982030c06116a104f64d6899a82732d3409c8b7f027901360268051052d04560478114904f237446d881c904b1d1425b476f9df610d63b78f0f0869208e1d38b5480cb019403582969043016c0338296903f2204429481d8fde1fb40e347d181561f4240cc021003e057a2e8caf90ba1205626e8813915e178a315c62b06a9204646d827e901f2d5c2d58bc90b611ed65a881d50f6920361008b7b03fd202e3e781c711b62652401ccbf043a339c06341c9838a07240db47ff8ed62a5c50c47fb81b607323ebc29300c60a623eacdc51bb51c8666987208db31db436c4195832a2d4230dcaef0c35129616384a48fa7010c195810e8fa30b2406047cf922e246c0e347cd92361b242cd4307861e2e4418347cb88162efc20447c9961613523e3c1b7098200b23e2c90d0f8726b44cb424d864207ea125c24b049a2d823e0c4af16c115ce2ad857303991efe4d7899a8f77132c25b840906fe015c0e647b99e263dc41ab87b78eda3d823dac55d051504360868109052504ce0998b8f02691ec60c38a168f5f2c3c56e47ab88e22efc237443380be10ca1f0c9af132d02ee5a880bb16a2015c2ae8409008a0f823d4cae913da1e820b9c1730c191e9e2a387908f4b12dc4cd47a194362f9c510479f8fe22c3456e479793061a4c3c9c003090207323c8c04303f114ee06280db0a7502ee02f80ba8f1f265433788db07ad1e364f68b0b15b904de09b804f02651e2e26f81cc8f132d54021854b07c91e1e58685ba8f0b044402d811286d72d5c134836a8e571324054846a89b31cac26c478383f201fc0fd4781969a0c545f185828eff0a4c04082968efb038c0e64721843a0bbc0a48ce68e0b2d541f18bc507d512264d784cb0912267a36dc1ef03b915be3828940896715bc25987211d623b0c75586da84fb0b6c6b78b511ab61bf413e8d771b151b562b786d48c6715bc319451189661c8416d82250dc614447b5465f8966197a1aac72109660d52284c56f0a1118be2b7862e886b12cc21a463985b618e2289c6e30a250a8e16d86e3044a0a8c74b43278dc60c9a301c2db044a180c6f943378dc60cda325c6e30c950ae616d82b88eeb0b6c13e424f844a0b6c127427b85b609ea311c22505b61b8c311461985b6089430c450f85b60894287431f844a1b8c16d831e859f089416d86e3059e3af2308c22505b618423b9c22505b6180c6f6433585b6089419a431d85b6089418e42ef85b60894177421d85b6089410e450b85b608942858dc68c83002c320463f801618fa334c56f0cd1082e2b7820a8c6f15bc31b451b8ade146a318c56f0c611986390866086af12cc1ab435989663c641ac476f8e423d423b6c7211ea506760ce85dc8ec30d14302475f839e074c0db475d861e2e54188475b88b2377a3acca8d15262d8a383c47b018a073230dc9ad0e0d120e6e882e91ba511ee23d848316c114565aa8419007e0faa179c6e309661c842b78dbd08b2185c6ed861d1bee0bcc30d83370a2a) (ReplayFast.packedGroup 6 0x1032269ca970f2a2a0a226c8fd03f5112e0c1860716a10d861b085a9135e24444cb4449889a2d52071c0cf01960bec1788301140a19f42738b5701c6033c065867d16ae112449187f90ce5112605880b50002033c065867d16ae139c502827f089223741eb838888932a0c5aa88fd11ce1aea071c4c103d201bc22480e316ae0bc418080f315d2134c491892104fe1b742258a8289a716b44238a8311fa2a5c0fc40e391d22d5422680e31505113647e8a970f21112e47e81f888932d5c46e88db078a0f5c339438996ae2434339419192a632fc308845d0df9039e03580e68247187416a40eb91fa2a0a019cb5715d62132015c02b16ae2ba40158b5701a62d545a880331222158417d82f7060227cc39887490ce6048c42387f70ff21e3c39b8067010a21443dd83a714762a02019c0d3005600cc0638b4d16ae24341c586730ba61c3c3c740e3908e1e74041c3c50b5900ae18082f7005600cc07780eb018e2d3406980cf01960bec18282f10b9219f41b080e306c219f42e4802b16a2066c4928187032224441c585610a1a020c574844883232d440cd85c9032216d2071c4c106c616d426d85c906c60e243878001121a087c5aa866f11be1a1445c837101c622740e6807914621ea2224c9ff16aa1e7c29c835f039a035c28c83e311fa287a1b0c67d0b922d442d88365033624940c8c18709b617245aa838b0ac2143452d89eb143e286c47e88b907ca042e5e183e281cf132c4e7846c81c72ba44f9804f00ce0af43f888a90f5e0d8c3d5409996aa07341af837107d5025654b8a868103020434540338322038c07780eb019e032c17b83010f2a0254502867d09ce2a5c2818b5700d200ac019844a812b11241b081910ba60e2c04c844d00fa0254286409986021124182836101320e9c5aa40998a7a0e2c0c880990216039c20784c709a62d5222bc8810fb21a6a019c08500fa08a2015c02b0066115a224c9eb01c61e540c880990216174c17d82f7060a2a5c2818a8311be0e2c5aa844913d6038c3ca8a971506236c543887707ae24345748a3b15b911265ab85a90b6211242dc82d71295113603480350ff506462e980e300d203bc07580e9018e2d3406780cb05f60bdc18282f109d22d4409181910cfa22a20c8c12311022a5c3ca8755032227ac2264559898e0b5a226c5031506237c1c5844c8323064434d44e981c62a5c3ca82f1060a0bdc17d80c701d2174c3aa806901de03ac5a684e706c213a446f8a7b0716113442d819110a62d44440812289d3031c07184e705e20c1417b82fb019e03a42e98755169a2d4409184e907162a5c539855911022a5c436882f09b628ac50f45598b620d9426d819b143e296c46944e993d60d42226cb55053620bc26d8a19143e22e41f5835f14b601dc28643618ab22d420c8c7d90d9a11341b04123833e1a2a071c5d300d203bc07580cf01960bec17b830505e20c0409180e3140a19f427384e9032200ac01984568323064422540e386020bc418282f705f6032c06780eb01de048c03480bd01c601e40e644e981de03ac47e81f90f0607ec2b9806f016a1302273c4e909ce1302225c1cd018a036c486867307d6211c46f8a8283232d442b0819480f32ba44868079030a080203cc08500f21a2c0adc7f10e21038e015803308ad024e0498083040102f607180bd018a036c5aa870507d60f8c46f854f16a2158c0cd839e824701a40738b570cfa16a42d883650892112c07f819116aa256c0ad803303f6048c2a58b610abe0b5a4adc1cd01c6031406d870507d60f8c46f854f0ac6066c5a845638a1a27ac2b18a88832306440bf85dc909f2d5c486884e92b3124c5aa463f92a6368c31f45519b961542174cb5713fe173a172c2e905ca07324abc1c316a1254e6cb82591b311d6e6de8dc90eb525463db8f708ffb1ff44a0494f94ae28824a6c61f0a25252e3a2840e9293295c3d0494588e62e3423a494381a606f4190826a928336a422c8db10fa924fe1a281cb0642031c2fd8312927b0cac39d4937997e2d346748149063924ce2e6857085df32fc177872091cb36cc6e288e4926309dc4cb48cf8152233a497c0e11d3124b6053846a92571f843f181c685c30d7c17087448eaf24f4602894085df0bbc10e875719d124a61bf84c7081d1aae0ea86aa924f02444a049258cfa181a2ebc79b0bad247e5258bfd149924760c38a188db712044be86da922f0b546ed8df0922702140e6490980e60ada1cbc319072d23fe47f85ba920709443ae42d5914e0b52289c8a70a25154e45385528c93229c3244291914e0a42311c8a70c450b3e45382ce91ff2fcc2d946db8db6073247ec54f16a90dee1bd836e91f701e403b81fe91f317ec12448f789961c3c02c87fa8f5f24643d748f5833e1432479c047009611aa02cc47500b211aa36cc3190d55194e7408e9b11e6193476186531daa195c774865f1dfe198c1ab86d90da923ce74d872c873b2d5c486839c91e32d5c48c85ba91df217442948ed93ee20da052c26308820294043471f9da23bac32e865f0cc619a41ee871f086218d43188f831ee21edc1ab8eff0c7623ae2b48edc8def377c2a8856b0ded23a626d8aeb0525239e4d784ab121a265a124c74f17220922472c4591bb5238e2dc85de8a9315245aa4421948a303452342759d423a8c13a842091c3)))) (q (q (ReplayFast.packedGroup 6 0xb9c12b829c899f08040c18363036e0e14081840c806f2d445c08036820715545c0856507ea040a181c8df150100b6249802d0605022e5aa80430cea07f41f283e906c612c425783f508260fdc33c86d7113d00b62498b5113d62d54021832b04be17f42f483050b1a23f42678675005a0d8c04588df07e20f841f1408b805a04945aa83e907ea0fdc045835e8b1b17f42f4825f0aaa2e040928b5500860cac2b38a871512204446f81e712a60cf401b858d0306213410782310cf21a8c3e0808f0b020b9c14e402d96aa0ea4016458d867a06dc1b18791070a163420680590cf20d7c0c282008927124c0de8b508927124c12f830706862d423e0cb550e8a1f02249cb5513d6010c2fe8567129e2d445c081bd04be00dc249859506c6060c33f449396a22e040de8b550bfa097c19585cd06860e544a981ff109a06140c184c1070a0164249495389960fdc4cd89af0e9d253e46f83f11512265c47e89af07c51f063e0874e8fbb1f7438d4761818e1d82125cef11de6188c242847d0495252e3f784228ae306642b8494791fa13ea490c45d1b6523a605582ba91c70aec26f84a491c3117430b46db9de23bcc37d86da90133da47ab84a11011234e31788a78aee10c2451ce831d291b6e4c186da91273a54772886d9d560a862258ed0853f0a7c150846a90d71db406f484d863206f440641ff842607fa19ec37f082610320ffcb810466083c117833d058602841af81ff039920be0c2835e8f271edc7dc879290133b7476b87b0900f3b943b744e588ea11c41bf84e48fbf2ba456e47bd9be20b523ddc1cd06be0e823bec47500b21df21fdc38508d5078e5aa81e3030a0fec1f447b19dd2197431d865f06ae198c3d7c7b70f273dc47c185d98c62038a19ec2c9094a0d7c0ffc37f0819026e5ab88c30739022e02c858d0b7e1e443a281ff030606dc045809b0bb1040e20984150b9a233402c867906be064c0c2857b0372040c19e474f8e9e2d523c8c38506dd040e2df810308e91dce2df85b709c10cb619688e28ea71904225474f87da2dec1f540318062073236bc5bf00b1158e33187b70dae158a3a5c32903f51d263bd88368e4327ac39046f582aa1bd2393caef0fbd1c86574879e8e3f10e425580d3094504ce05481328e330cc425888e28e2316dc14b455f838e143e363886a82b7143c0ad855f0e0b15b473b47018c42157a376c7db0fba071a371cb5509560f9236ac32b16ae11245748749102a22bc5168082863f04cc5a64225844a0c7c76e85690c55144635784f48a13144421885090aed1b3642887c48d331fc434c46358fde18d235dc55d16a11a1621c889286a327ac1a8465583d22142329c4df094d19067468b551cf215b438046358d92226a312c2510e9d188e37d81cd09033bc42408ef28c33241447045bd93aa16f2308cef11de61bec3c9849688471a94211414d829a05443b487528c1322d44a746078baa173426a42e59ba20b946e945dd830617721fdc35f07ea0162167cef108fa3bca01dc2cf038d00b65aa803b005a0fec1f446039012201c52245b58c6a10c2234c901139e21821aaccbf0e410d4e37684690ca50b6e234871e844b1bb465f8953114e0d54371822505b60d4c78542f38dda11a417944b38dda11a4259456f92a632fc3a5456388d21b52288c6ed197e254c45385108abf1bb431242a392a632fc45382a28aaf32fc4a986028a331bb432a443d8dda10f2127ccbf049d143e65f89530c45143665f89530c31142e65f89530a1d0c7e3768953197e229c18f4503997e184227cccbf12a61dca19accbf12a60cd218eccbf0639087665f821c88bb254c22e44e992a632fc28544e792a61902005c953001636946dd43dd88d20f72218c4690861112e3768ec087a7254c6d1436592a636821b0c6ed1d850c9602487bd03f107fe192823103fd0b3e22f877b14890aae4d68996851b2d5425586be82b7254c3768cbf1d1a0b3a071c4690c6e1c9a03cc953197e36a428784590c3900c60c2880d010a0a62015c30105f6038c015803100f21772018c30105e200ac224830505f6033c071803102b6243446d88dd07ae27cc5748add0712237c26083630e0622e45188a208337010c087402b86020bc418282fb01a6032c067802b01c600c40ad890d11b623741eb89f315d22b742e9838916aa237c1c58187030613041b1870311720dc450c88fd152e010c3c1824d033625541468a97135e26b4281810e851b266c2658059039a00bc4ac419b917218244a3856f012226bc087415b86ca01e40c185dc8107061c04140bd917214fa041ca1b181e1ec203cc19b16a100c6071838b01a6033c06582fb060a0c0403c8557010601e42ab838b01a60bec17b8ae900622d541d3821f121a12dc209815b09f1020e5ab85c9043e2d544118719096e0f4c1b0403180f2034c2ab838b16aa0e9c10f84cb096e00c415540798ba60bec067830501c60c0417880d30196031c5a6802b08960d944f984d3110613041c5808305f6033c18280e306020bc417b80d30196031c5a6802b08960d944f984d311060e2c1b185b5043e1f145aa84cb0e1e0e7c02188e700b202f4087807906be073414684e6810713a407a80f315d2140c54188470f3a1e6c041450391fa1e0c1268b55073e0f942b980af0bed13a65aa804311ce1f1408744e79146) (q (ReplayFast.packedGroup 6 0x12a647e88b088971cbc5a643f78fda27c43bd869e856b061c15a43f591ce0672029c03d028608cc029807a86df10d43148efa839309a40e4435584c6023414940a3811a028a17eccfd19f61f6c0af42db84ae33f467d81630d6e233438842d5962a1dec37042d394b21ddc48f407993d600b403c8b5716161352154c1bb0ce909f677f83570f5d07fe0de86d8837f06fc0dd81b683c713e4289407996aa010c03c84ab05520dbc47e83a50e9e14544968b51005a2d54195856715120fdc20d83a50956010c2aa8565150e26444ab881103c6237446d881d0c6a1b2410d860b0a8a2d34440816d0d2609f417e41e384ae078c2e681ff05762034050882e84fb1de448f407986de2d5402184a911be254c46e88db1e0e24b42b68b510aaa15945c08e8d1ab61dd413d863f07a609f41b28db70c8639e47b4802d1f161284434857b1b523ee46d88f570aa21924325865105a63a345aa856d1cf2356c3ba827b0c7e0f4c13e83651b6e190c1b78043095221a46d48db10aa21924325865116a23d5c19584a111ba236c7838d6f0dfa3da401685690ace3e2c31a8cd306aa1b5430a868d1bee154c0708e991d5e0d8428c80790ace00b41b784a90c6a236c46e881d11021b2c4e7899b135e0aa41fa88fd04fe086c3e6860b127624e42a2882b144101e65a68ce9029201e416a864108963b5c32c865f0cc617647b887b706ae3bfc7758ec91da10b4e6de82d3128237dc2a980e11d323abc1b0851912c211a41aa86d50c2e187416a86411d92112c76a82da92c32d341a78132920706140fb482b82da1a4a31ac635105512a62b384a890d32d540218b511702237c4a98869169a0d3c099486986de00b428789cf1022266c4d783f4905720444158a8690b321a442c842e915b170444f482b91ba236c31a881d10a222dc3bd8a13123d1766250857b1f063ee42ec47c7856e014415f46199bb6048a2f7c5ef11c9078e0f184a485fb0de434982fd03b915ee1eb86188aaf155c16a4137826e0d7a1b7c36f16a206f41a1831912050fd62b38a8112ba237c1f2436f805a259c5aa804306422d441a181bd005a09a42478395060e2d3406780cb08d2273c4cd821f135e237c1f5851512a60dbc1fa8b8116aa104c4b189af105621442bd81e906be023c3e9804f00d217344b0436f87ea2e041348043064206f42e681ff101a06140c1835f0f8e0d8c456858106dd259e5ab8b0b0a0d258e2e6851092c30d8c23b45639ed23d5c250856292bf117430a47af9ed212843318f570f5d257647e89eb11611f9e46d87e68bc30e8c3c842fd917a22d42f042f985f20bf415b495b815616824acc27d06c9111622283648e3f3ab422543bd8bfa1c7a0e4c1c90779255674086bc8bdf1fec6ed4045808a11d2150c641054115de1af874e87b717bc23a871509960f6a218c20b0c5e0f742bb833308620a024a7c9eb143124b65aa80430962153415448e7830e287a44dc13b0f8520261a583128e8333f467d87410e8610a23fec89b038d00c60188b4c8ff715ac6de461f8c3e144a3eecaff05b91f6e002873885bb08040c38a18826704cc5a642d385a60b743e044a99512265c47e84a88e9708c43a5471f897e0e9438f461f91c2187a3a4c7db0e911c8673c8b551d1a15b438046e38b7e0eaa36bcb511ade1bf428546d59ab6040e5a88d6f0dfa040a35ece95041d058e67e816319f51a3622c8dda8b3f167c2c2829288fb3bc4779847d090a2d822f6c03d04010e5e1a183968bcf37d42a9458d84961a3431144cf9ef2296c7bd44a9935e0aa2196c5e709520cb2249c27f09ba2a1a022c059008a1fea216cd8b06c90aa615483e487e32a146078a80805b00b42b08b5087c30e7c13343c3830606721acc44112590c0e05082c2855f1a9c3ee426786c61c0c0db420f9d56112a0b5cb5715de1fac2d6412580860932018c34f055d00b601680310ace2d5c4ff812512ae2a0446d88dd07ae0e22092cb5713fe0ec43fc87f710a22a24540879d0daa09fa018c25100622d440de8343060d00c6092802d16ae27fc195856716aa010c10784bf074a034c2f684ab04a21b8c3c4874f0a2a23f41fa841508262a241e1895702d60c44303833916c2126446d894500b2026c07f8030841f2d54021802d16ae159c5a881bd04ce23741e688fd11ce083c154c3f107c5099e5ab8f0716aa15b473c8de91d1a27fc7db8d5b0eea09ec1e9863f1f1622a41d88dbd08b21d8432283590522111432583650ca236dc3ad8df50aa6038474c8eaf06c21464404844b0c820b546f889410ffa026c46d86d50c79086e35e860c84270aa4349420f8dc60f841f241e3885a2332045c77504f60f4c6db875b0aa220746d9808b0207183c22e408b843a0d542118ce8806f014403587aa805b159c4f5803712ae0c0c01b8957005a2d544f580430656159c54388fd0e320fa41fb8b510aca086c5d281bb037e07dc1b1818503c60d7c2df82e104ce1d1201bc02d16aa27ac02184930ace2d442b28555006e237c1f883a9151223f433a81fd0e320f8c1b1839f0426083c11884af04c60dcc5b087210ee500de5aa8b510aca00dc045854d099e10e425584bf02061d3a267c4930ace2d544f58b510aca00dc04588fd150e2a2440881e7065615342aa8b810086254c19e84cf16aa1534195823103d619e43e0808f0b6e) (ReplayFast.packedGroup 6 0x16b401a8b550aba23dc12c81810476104c291853e847712940e680a109e50606357834281a30cec0688b550aba238c5ab890d11ee181c468823b0996100c41240d196aa0cec4718b57006a157425f84ab01a223d421d8515076625cc34a81990302243430386a1080607321d9c437076523d65ab87f10711238e12c83888e630cac3984899814e24fa201c413080510ce54b89eb08651c0e48687028bcb10f432b433b8bf6179427784f1067517965aa85268a8717942a148758996131410f430b89560e0c18542df8826106416f47a986d2077236fc19303991b4e44f822888671d9c52c84fa86770754260834310e90b8e19d86d2826b24ec09a42df85c60b7a201c37f081d0e761d38b54826b1a4c50f8609080500d601a83a716a902be5ab87e5073900d601a8a05117202bc5ab8ae90f42243428388e7144a1fdc3fc80bf90a20d4201ac0af16ae157448680bf169a017c26480a9069e24b409a8433006a1294279c8d10762181c12c82ba84232d5c3f28aef11cd02fe36f805f00c215745aa80af16ae13cc10888f70fe2096448688b90f52141c3038b09104a294c52a80b9017e1f543d28531135621f425ac315096a084a412c4a5057602840e686af06851b7e2ae8b55015e13cc47b89550f9612945ab87f104b2243430382bb01420d7c357834289e702bc5ab890d0761138e25288990399084645c80af16ae1ea452d87c915d225c412c84e3087613cc30386df0422061c0ae421182fa084236fc0af16ae2d54068843b15d212fc2ae88b902ba061c4b5869489e702bc4868b56853f174c47a4211897e015c02e82ad036e209447184f3015a2e7c14f821101421b7a47ac38b11e925ce21d80d1036d25c60578b57121a0ec2271cb5713fe138a4b7c86310a508f611e81cc90d3015c205483980ae102211dcb570f1e19ca0aeca9713e628620abc15702ba073211cc23b04722d823e4cb57120a1f222afc83916ad0d9e75783651d1a3d5c35e8e951da23bac32e865f10d10b9e1b3855e85c70b9c17181cc8a7b12f429e426184c21aa24b6c6fd085904ce5a6805f069e04ca49bc2df126e1d124b5c0ad080925a6131808692cf023c08c49638ece296450e49618d960de445e8b1512c9255605c80bf081522660478898815f02bc1a149538b8a2d82449c0e905b5084e5298a55042502be0578bd1016213c4449494f8b8a15624a0c06100be163a057c823015d0f261978863022102be05785fb0aba2d540ea853d07921f2a49fc5cb033e0ada3eac0b9017e12da38ccdb10faa1ef2057c05d015e17ec49f45278a8e149a2a1c5430e3124fe12b88b90e2207440be8a97030e253a11fc613047e05ea279c02309e524de11c835c8a3b220428e40af868602bc0588bd109e2224e0ea8892925b02e405f841091972d340a088ca815f02bc5a6834f00be04ca2d3c0b9017e101a10cc0b9017e2312099cb4d099204ca057c2190b4e02bc2ce8823117215740ea853d11fa2ba44f98a19030e05f41a18892904b12b4412492591ee13d2412c4f509e7031427243df939214c210cc5fb0aba13cc486882313e622e454b8ae91432061c12b817d14422d543ca85cd07be16dc2dc8219000e215c43e88530686075443a84c10f1e1564056882491ef015c20c87ca8433294c52a8a9715d223dc4e489d1085e23641c7821891ef243410f853114ee0022068c05d01a1128e25f84a291cf16bc60a85ac8d632bfc3b288370d6221740d0836d057d23465ab89ed09c522c66ed81ec913723f44f58a888dc716dc37147af949e2fac52544b381c21eba1a9ce990c9a10f474083531d2a1bec13a84b2905b20fc5404217905a085a449c4c110e922465ab87f1161a0ba2447ccd3126d21be196885107e121a62508f571ed212cc2b18edd06ae15a477f47799d5e0d822b5c94d0ad61a6235dc6bb00f1176e117880c85c31da43bc85da835306a417047a786561e9a1d9c3b30f2120ae02181c50ce91af6746856d0d790cce740889285030ccc14047fb90ba214a385c6c50b1d155e09187fb0aad0c2e064870a8397072c185481590e23a62407c03d03f9202639a81dc8e072ba438147db86320a4a34ec1c70d3a1d9450c471189b62ba440745718d761c421a0c5cd04da15c2146cb55075a0a3218bc31706810d662e683588f9b20a4404473999fa1ce467d45ab979e16aa3d8c21d0c1d1ebe74c879f9d5e0d92397c4390e5d1dde4aa8ed08e9b06f43a647738b7212c441d4749843a0bbc674846919a51cc602184ab02211ade67e86b719f51cbe2e485a88e2301e42b08b508c5318a4447470393da1e7a370c05500f51b661e987b08d1b36a46d886150d191b267758efe88633dfc21846999b52142c22c894c8c97273c4cd42e182d2207216fc2e105be1d121e1c1c5078509c613880131249192643186988aa704ac44d43378c920cda148c291066d1466324864a87bb0a44325433387ba0cca18bc3dd062d0d861b0851887a70d8476b436586c23b5215cc2b907a509ee13d83d283db37dc2a9417b9b1a0d920b3c1ed02ce05ea34fc91911a119064e788f68787094c1e1463f8ee62d5a31ac269127d0c962a783248c3b22445a641e5825607922ecc1311029144e008870289f31cc45ab44f384a221ba26aca0509e50abe48782ae865b27c43a440c38a9a0cb2052c0c30149))) (q (ReplayFast.packedGroup 6 0x13ec52c87390dfa064434681ed138e0d9c740845d1ab6010c0fa83e481d30bc417b82fb0602012406980cf0196031c5a68283010206dc0588305016e2d544e7899511ba00042bd83ef0b6e16e43678b55019e032c0db80b101022d4417b82f113c622cc07489370aca270a367c07d0d9e1ef41af46cf969a192c4d7874e893f2d343048a21034610bc43e816d10121682192c35f05be019c03580510fa215941a48941051501f603b829b00fa021411542c191fa269c1f24283939e28145ab89190f1e2ba413941698ace103a06ece8d04ea1942024c04916a1035603085670515012602487bf0d9e1f8c3f0884710a2035436787e10fc601244e7880b01a503565a680dd1016132c06a40498f7e1b3c3f187e1108e28144dc86cf0f7e211c5028049152e21da024c7bf05ee0bec36787d906021f8c3f0884710862814178804900c205a424f404990a221dc13c88fd16aa012419281fb093e017c1068b4d139e163c0558283058126e64288a80893f159c18082f71412127c24a89b894131efc367884712ea159c18082f7051601cc5038a09016a1302504c9af11fa13044d38a0894073a045014a07933230244cb47bf8d9e1f945ab84f109de1302367c7bf018e1b3c5a648b596a208ac33c804f00ce0b023dfc0d301960c040638b5500862d344e782f1116a23f4224806f0102130405883e512021efa45ac0d3019e032c45a8a05018e281c5418a8710a220dc3b28a2909f5282605883e4940f2d344e7879b0f3a1b3c40548b5897a281445a450d8a1a116409148858f360cb241dc83b0da516f65888885155e16f24a9c95316ad222e2b3888a94071af47684a018cfa011c49f49fd913e20324fcc6fd08b927d603a80de93e30e944db449192261a2a06ac0d506020bdc248856705120a2c0398829010202cc202496f8f2a25ba040c0b5004e06da03fc193010101de03f8077045526c65a8823313612236446874e93df117c45b49e986be279e1c2880493cb33ec17e80e90efd278e5aa808f06be22ca4f0c87d10a509e646e827893bf159c3e5424d839a19e401e824c86470c8c1894933833224ca4eec0a10f55276e4f9825704b2243457485ac93b324341d849d78bea1f4a3ffc3190cf500ce5ab89ed006500e64f587fe8023033c01c801084572d441148b810455275612b829493a71e544ba49cb939a147c4e588dd12e9273650088db1511272e28f845f150d171e5ab85c716ae17cc13485b0938f3a3473c892e938b2d3436589cf11021682392c25f0e49207e3f8881e938717cc4a7409b91b6237404d495393e6254a4c3c1bd0249254e5758272924b28ac7b4490792ae159c34a438187020732482c04f057523ee282828a84930994124489b89ea23ec45547df961e1f7a2d5cb570b5613823efc90513e61f7a07dccd301f521ce18c8872908316fc4a948138b9a13923dec25106361cea0a9c8b907c905460a9815102921ce45a642b98572360413d87751ab62eb46c146b18fc21ac2045c12b01151e4640888128dbf1b7c5a845578aae1172185c3a506150cd619a8924802300444204773866a1ef2397c0170f211a5634a8b508dc7261c5a8429f8ac20a7a343c6e316ad147628e8b4c8a4f0e9c29343b98a8e226a198c3310ee509b63978b56833b13b4136819c84e72d5c2e78c0b0b59022622082730196022212ac3b90d0d028e12a80a28a1f241c2874271801e09c24e0c3a516a926fe02186748e6f2d440de873690271e7413f879b04ee204a1a4c34911020ada484c9d1155e002203ac075121126f62ea89ed15b926ee2b38a869373101414580b300e6037a4dbc35f11cd26d60b681dc81a303445ab4913845200bc48948e7881a2e0420745ff91ce2d5a1bdc37106f5072e2ff81ca83730b1c11781b893671f9457585ce9363015c1c940298cf20734014839293530d0c36fc2270452015c36f402f845200bc145497592ea2a124d3c04316a926964f984d291e32ba4478499f802e00441b185cd08d5201626584b7170210321bec37106f917be2f7868c8f7b24943de480181560db440088050575267677e8434931f064c11480850d15262e48688608fb7061c3ed480f901e07324c4c79b0f3a0f122a4c5490c191c3e06280b90e1d261e11789868c37243430d4987832608a24c1caeb0f1b24643c6497f96a207042ae869492fb0cac25284e3030a0a524bdc5cd0e5525e62b38289080a25de5e1840692eb304c5414791873e1e424b9c1bd16a125c64d689af03362d52498c85112611236190848c92d706dc1cf88418ebe2102369cb51037a1b4a37bc63916a235bc6bb896c848736c43ad8dcb0ded066e190819a812b090c04a4949897e24b61c58058924b0bbc31c8d77085a36cc27485ef08b923d62a38b5481c718c407148f196ae24342d648e3952e2a0a468ca311ed11836119803d05b9155e285855683c736f40f1417582ea1832120cb57078a16b211ecd811b062d44120823c8f0f2d5c3f88786916b2d5c58588f0904b220c5a646958466015c113430d8636094418645d19356174222ec2ef0c7235dc216860f08ba1a346d4850b08b2048a01ac035074e2d52295cce70a0513e63578403124913ce0cf852a886f02841d9c03705790cee3908626847722d44a4418180ba06da068c3d70b5900d619d80d1140a13e45ab8ae9121a) (q (ReplayFast.packedGroup 6 0xac18082fb05e2193c1e88a591496063c21484fa8c9f15cc502800916ae00ac7dc830105f60bdc2ef800514ae292c0d082b70456028433c43d18086281405f878307a1177e73c856d140a033c06584bd05aa1bf46ad8dbd1f1600a40158f69018e339c401863904f6002c78384a11dba3d5c18082fb05ee0bc46b786f71b6e190c3ad85190daa119447281ed01c2193c1e888450f3a10a44e684931d1a3a6475783610db21af4740850d19a613642d0817110c110a6534821e87a312f450285c1150e1b2c224835f00de02841b1803705750b5654b83d0801315cc0048a5914ae10a45868a2511a2034c06385df169a1ce440186f71ade2d4418082f708ca2d5437e8e79057236dc3ad80d3018e032c67380cf1b7a12840148edd1eae0c1415c800b1b6e190c28c8f07140a3b244c583890c22334c25e81911f1610744728d5b05a919be0d98735042512d625a8b4c85ab07b416a40df897e037c43580b3014227c220eca970839197627f8505051601841a4457b8cf208aa214c0d3083f2ba4486865c8013034c004841f16aa2d442b98a0506020bec1788aad155e2ba410f890d11be29d453b8a6113361e3c339865d09f628844d789a3135616240c388b9085204cc43e857b10a6203442a888c883f107c015465d8f1e1c22192cb51005e0c9447b44fd91720fa20d5c4c716c100262b9865d0cde0684502830105f60bdc17880cf01a6031c065802b149e1ebc221868b09fa002442288430356281429484a907e22a1c5aa88df152e269c224878300de0d7c0db80b10a7d06ae48986ce80132d3400481a116a2163c2d08061051624344cd878f03562ba45aa8529140a26ac2bd807900861b1a367c0cb019e15cc502830105e22d542e084130d962a1c25e83888d9723f4224853f00de02c40db46c791720362337c1a106020bec17b888b14720354337858f01561c0c15b466f90862ba4502890d15b90d265a683150b0602ac1a4465d8ae617542c985068c1b1db44fa45df958a1e3a2e3c911135a266a2e0c8df074e0fc22b9c57316a116f617d8933105115ce5aa80d301a215ca2d8c5670aba1072068c30506020bec17b82f10e22149c486821f133619bc3c7870911be236c4f989ab134603442ea80cf018e032c5a689090e061abc2bd857706c61304397837b117213d4074860c8af72c044f98a970f2a15d421488d910fa214a2b9c30505f6033c2de451d90aa2782232c193045e08aa221c2c90d150fb60cc867f03d608a2024c8b907d500a60148049060a0bec17b80cf01a6031c5a683ed139e265446e88db16a21f242bd81d106d617340cc8465056d0fb6024830505f62464221410b934e23f40858b5486f3010411981fa862f067c49f82b70baa16ea16ac50d02e9062613f89eb152e1dac2698a8710ee287c4288a29125623b20bace8d10e23a64326872d087a0d94774865d0cbe198c77f83570f6e3dc47c1863104160c5c453862f1efe3db47ae84351df6280c77240d981061e8451088fd0cf502fe47e8547150d00a6024830505f60fb401480d90fbe2d442de402992020fb40148049060a0c0417d82f7169a271444086cb139e14740b6806106f22c544b2802b0e2222f40c481dd05aa206c0bc8175034228f43ab828b017e22e435d4189969a1b2c44081888a471e544294189938a273c0c489b487db1fb43f7885101a624044ca89cf117d0b4e52c89eb149100a606980c7169a1b1c17882f705f60c0402480d3018e032c1698b4d139e24044ca88df0c9626bc06781ef07da23f452c89eb16a200a45a881990cfe08a40f54029836e13ec0c387690ece148c39d801d0051148e5aa81ef030e1da439d804301310fb617882fb06020c1402480d3018e2d344e78901132a237c32589af07da2d5c46f8b5514ce2a5c22489a7058204940c383e71172105452c8a1b09b616c42e385df0b82227c5a843ed87da0c0417d89eb17f629645aa81ef12c6287409281870ed2010c49e857287db2d540f78a5913d6288450f88b9030e1da41f6873b06bd042e08582c085a7148c0698567018e2d344e78049060a0c0417d82f705e20b4c2b08b5085a727ac16986cf13d6159c52c891f034208ac5a8818f05a6148c5a686c711be23743e7864b135e1efc53484fa8f7f15945aa8b570ace12a454384490582269c45c83e70106105426d85b10bbe22b2367c99515021e743e746c79106236c464857a8d1f2a342ba45bd83a215de0cc86a28a4715745a840eb940a148c075438186be158441c8380893f01cc14543ef8046007c0c2867910990d9e4268232864b01cc04042858ace00ba141cb55030a15da074c8fd152e1a3a03ec7590ae9012602480d3018e11a45a6404996a20124502830105f60bdc17880cf01a6031c0658b4d139e0a0c25e85bd01d207a403780730892087c48088df11b62374428864b0d8e26bc4d589a300fa22e424f893b10ce210c423858f01aa2a1a03ecb4d0d8e08ac5aa8901139e0d9c2be85b900fa0a14305881d057d01f603e829b064a1d3a1b3c295052602144f140e99202033c06581b7016202dc0008081018e2d3406982830cfa12f47c580491b52139c66982ef0c7209ec6da8643139e339c7838b51140a0c14325899516aa39e474689af11ba15b42bd8fb9058235bc37b82430a3219441f784db0c123b2421e80e9030e) (ReplayFast.packedGroup 6 0x15b42ac8b4d19ce07744f58e8d16aa0fdc1e841dd87de1b54311861505e61fb445b81870d9d06ce2e684e08363001c5138a3313d63e2c2508d6f0572002c5a880291dba3d5c18082fb05ee3c1c09688030f3606a437b82d5150e36a46db8b551cf20fbc36a80e914263a341218db10c86188c30a85d70ada1fb417941a98f3627ac44286b0834b2d5c2be81e900e604b45a882f7060208a41178b55000e0e3401480e5892a01644f840d596ae2d44003838d00520c1418082fb05ee17240d280d509da13ac27f850500c200944148363036e28045a685ab11e622041ed80e501fe15642dc86d2834b2d5c13685c90b5226b4488899a8323134c413896e831f2d5406980cf019612f45ab8301137e130404080b10d7e05e64d7890d133505c601482f70c1904f6487894a81db35bc5a88d5b13f1035627f88fa80932d44264805f080a127c0404009921a04f2003c1790ae606940038a5701da0124002800916ae0c0417d82f7031e15cc0d2800714ae012417b83010ae600245ab81a501a6001c0b8888114ae28145e78a49149e06843bd888b01aa163c3628851043d05c64408a57140a05c44408b57060a0c0417d82f70ace222c06a828b0b1e0094362803b140a138426d821f14c218220b8ca4f14a213fc27684eb0ef60a2c41480610b1e1b140b8418f8d16173415b80a1122505e65a680c682df13244bc412d843e26b446e8277133503b6502856709fe293a024ca0503421414524403b843e19541b1400780122d5c2e680c705ee0bec0048b57000e03b4024887d036219bc0bc81b3034a15cc5028301096a168436086c50d2604b432e866d02de0354301803b0bd6236c41641798b9a0adc467895a81db001c0698803034a00245ab8573140a00a4182830105f60bdc5a880ed0ace222c142828b1d1a339c012817905ee0c0400381a501da035444588810b1e1b140698573140a00ac524877b10a2087a0bcc3731402173425e8b5507a105c6428821e81db15cc5028a4f005501262b98009034a034c00380ed14b22d5c502830105e22d4409682d516aa031c015842100921dec0b887ef02f105c64288a89077211244c3857301a600245ab8b51046208d45aa80430056032c0678739034a3ee403781eb036e020400080b107ca26bc25784b113362664420890f11ba00ec2ef404981a600245ab85cd009104b627884ef098103b6401863904f6002c5ab8029060a0c0417d82f70dee36dc32180ed09e213bc26040ed955e2d542b68e790ace0a2c030888b19ce3a346b78b51045228a4515828514b21ce452a8a5316ae28147c585cd0692136466981911b66154428c8651045e15b47dc8edd0c461cbc4858530800f00245ab85cd034a15cc28281a10842159c01482f700122d5c4e18d6f16a20b4c39c8aaf140a292403980d3060a0c0417d8007034a15cc28281a105a610845028a4900e6034c401800900520c1418082f709b22d54076802901a607745aa81a50ae614140d082d309b210845a88aaf0ace2814524830105f60bdc03082210b0e1f2c20d812d07e60d7c26485f50bee00dc05080c10576121c440861d0d8a087c43089ad0f2206a40f986e2825b15cc0698073034a14140d084210ace01842c3840501661302076c0ed025a20a4059897881db2d547468b51155e159c0d0844b0f020c542c186c3108a210c4cd899902e2237c53b885111ee3e2c223818e800f334c06780c7019613041b18ce7010202cc27081910e6a06cc003887d0cde168425a80ab00c21eac23583930f9603fc25d80ed0b722d8239ac8030c7209ec37b8db71b6615440658b57019e12f47c5807309820004014800b0c863a34557856714aa294c28281a1140a0c1418082f716aa39e419287350ada1464328856d1f723b74311872e8e6b064c5a8472f9e0e3d5c764821f0a620e3c21e8a7511ba243c49886570cbe158c1ab8eff1dd20d947578e9901c207b4346892b106d1b8e42c88528b0f237c10f41dd922221820d2c0d300122d5c2b98a05060a0c0417d82f705e2033c06380cb005612f43718beb03ba2c4c58388810baa2d5c2b38aad0ab206945028b13155a28945a88b0711022d5c26d8587043e237c53a8a6111b623745108a1f103a22e40c388530c7e16e436783f710ae09dc29841a589c2087c488836314ea236c46e899b00e620741c780d510a606943c041dd8f5e077410f46e3801215cc2ea80490ace28942148b5483bb236c46e881d02f221442498a130bad05e652b8a5911021b140b681dd02f2243c38d46cf96aa203411a82310f81193e157888510a110a674680cf16ae032c25e80c719ce00a40158803140a0c1418082fb05ee0c941e8c56d0dee18e413d8db70eb6002c3218d6f16a23e2c7b48fb91dba39e40c78a970f2a21dc28886af09022a5c6de8f0709423d5c21984fb05fa1dac3b18da904ee36c476488611b8a334c0c882f2831f15b437b863904f636dc3ad800b0c8639e428c86511b7a3c1c7dc8edd1eae1b5437188e50c4607b40708e991d5e0d8432b865f0ac60d5c77f8ee91d920d92024c00916ae15cc0158a0516a2193c67e8cfb02a21cfc3498a4b19f603bc40c8a05019e032c25e82d516a22d54021802906020bec17b82f107a211941af82fd0852063c5448a1d11be0122327c0cf00122d5c2b980cb097a2d5450282d50052))))) (q (q (q (ReplayFast.packedGroup 6 0x256402288030daa239418a817100861304039806f00ea1a2c11581f9046a1534050867906be0dfc02388e719a60efc28681070d6d0c566b782b900161e544ac8db70c861d6c6de804510061b5447281ed066e21c4145856d1d1a3a6475783611e0e00a40128b571f7200ac2508f691eae3b7406780cb097a3e2c36c875285e715944a742b18142014415e417189960e1405b80b500b20d7c40240df805209042de404789960dfc47388df0f85011618082f708ca00a40128b570b9a001c26581710142037c4f8807306fe15ea012c047121a00942b880b116a201145aa422188ca2d42023ca05004a159c20e803516a1011601580290e06181c50280250ace14a420e86bb000e132c18082fb05e20bdc02285a305e6031433c82b1101a0d6c03784f709a901165c086070ace107400384cb06020bec17882f70ce6211c25485c1150e0cf4074889a804b1c0c00380250096011c014830105f60bdc01389b1099601142c982f30f15011626586530baa141a013c98f16a1009600384cb00520c0417d82f7004e02cc5aa8045036e0204012870308122d44110835f05e613e42ea850685e702842c985a307650116039802706fe0c0417d82f70e06110c2484027804e164c2ea8506804f00a417d80270e06233c3958073016e20a2013ca05169a009c02282d7000e0bdc26582fb16a20bcc29a84f916a90bce5028b4d004e011416b8b51000e132c18082fb05ee0bcc42389d885e72d5427c88df0102269407589be85af207c4c48786808b001c265802906020bec17b85a3008a034c00384cb0052168c23a858905ee0c1416b82f101b611fc23c840f11be0204486899700e62d544d7883a808b1c0c0224027800e132c0698027140a00a418082fb05ee20fc41e82f311e2243438184bd16aa0c5446f840300890c564ba8997008a26bc062810a85e720f448685a30761011602c8b5109221b7c039820d03260114040841081cb132c0db8027804e0392130c4ed04c10b4e15789ad12610a2e3268e8d1d3109b60db836307f5090626480a9070a267a114c2ef0c1d07ce1b1877c83bb030c4fe409f8282027c09f41d184ee15c2062c0b9018a11d20d9cd77085906c65a6870b038d069646e81e481ab008401180d4831f244421c8996828f09a43a6413585762d42095c339068e2d82091cdc91bbd01ae503899b12362142028c05100d611c2072c0250809034620684070ace170201dc12b04ee108a019c87b10a5001e069800716a200ec01989ed006a107c51b841c8067031c003803b006603945a881230b4603445aa41238076001c01980e500520bdc18082f10b9a0e34091890d0bee17d44b8899a82472d4423289ed15d2243410f841f13362d5446f8a2d135e0d7c02186c70e9d03965a880290b9a0bdc1808465071a12fc21c805913e22d52019c033000e290c283403385ee2d44019897f00760bec381855d121a0e24303839d0f1e2d54288808b897e100a019cfb705ee0c045a884651d1a35bc15c86fd1ab61dd46bb842d1b6e339c10e86d51b66154400586430076001c1c680e5007627b400387e515d600cc4d98a371482022c3ce879b0789022e1f888ed011503966d4868d08b207b419b8ae9112236f430b812310e23a64326872d06c23e2c7b484a100523b747ab8b551cf23a0435e86d91e0e126c486860701c9035625f89f081172374120403b80522d5c2e682fb060a0bc4180800701aa033c06980c7019600ac7b4818f011600ec73c8b55034a27ac7c58e8d1ade0ae40058cd305de1bdc6db864319ce3c1c7dc84a116a20e3476e8f5708b23b2410f88df10a204d4182800701a6031c06780cb031e2d540d289eb169a0b541fb8567144e10a209acd5b0daa0fbc37e8db303621544077851919f613a46ed81ed01c20d4c076850d110a36f2045c02916ae173417882f706020c1400380d501a6031c17d80cf019600ac0c78b55034a27ac7c58e8d19ce2d3466982ef071a243c4cd8995135e237c764808b05aa2a5c2b38a27064a0f4444087ef0d8a1c6c0b686910269022e0a38b550ada39e47468d6f0572002c66982ef0dee36dc3218f071f722d5c5a88edd1eae356c36a83ef0dfa022c28c8651087a06c41b1806f06ce188c32b865f0ac60d5c77f8ee906ca3abc4e381ed0d1a23941578dbc83632d545ab83310b9a1ad431f81b106be17dc4eb41b196aa010c36588e707d612ec26388b9113e0b720d2c2fb060a0c040678b5103a219fc0c1418f96ae2d4425e852716a9035606a8b51060a00d45aa85470a4e063a06acb5701aa10e42e340d596aa35bc15c800b0362339c10e86f71b6e190c76481a50ace27ac7c580d51ed23ee45ab84a116a200a476e8f57060a0c0417d82f71cf2173427081b300522d5c2e68b51000e0e3418082f708ca03920d9cf07025a1e6c0d48e8d05aa159425483ef0b7236a42b686d50b1a090c6d8861505e61dec3f685d701f20baa020c6fb09021b6c33c8041101a07ec0c3894683632d5c003838d005225ea0d2c30506d62d5c18282fb1d9206cc06a8f691f722d5c2be81a50362034a0d2cb570afa27ac7c580d51ed23ee42508d6f0572002c5a88007071a00a476e8f57060a0c0417d82f705e22d5473c81a50982005405a80b101a63c1c09688030f3606a437b863f0b7236a46db8e8d00920c941218db10c86) (q (ReplayFast.packedGroup 6 0x36f422c8122809308dc1088213046e08443ba827b03c60c6c103823704221dd413d800b03c6040c6d48db50c861464121823f043a0bbc6748cd30092082413d8da91b6a090c18d825f068a09140f2895884132d5c3248958840f36f4111834504a2116428c8ddf1b9236d46db8da9047e081c1228b510e920822109cb4d19ce087411f877504f636dc10985190eb6090c6d485511b66115c36a41e5843a33a444085230fda1fbc42881e4848b17f429b830b039e2d420f2c2ef19a608740f28ce8820708dc1228b5704221dd413d8b511ade1bf46bb842d042636dc28c85511b66040c10e82ef19d2334c42e89ff05ad09161de823704221dd413d8245047e084c6db85190aa2040c6d94245843a33a444082ef19a61f643fd879b0f3a0b4a11bc2110eea09ec6f483dd042608fc10e8ce706360944063807116a1084610883a3046e0e9c6ad88df152e274a11bcde907ba08dc109824503c6099419080c700e22d42122cce7043a1bda108c21116a108de6b782b8844736f400584590c89079610f87c30e3a0792109c00b1b6e190a108c2131ab6084431c827b00161bdc6db86430a32090c3ad8da908ae04ca109c2110c7209ec0058de907ba190c37b8db6842308746738b5100be0d2c0638045099202a419e86ee8413021c4998362840f2d5c4ff80ae83ef1fdc36641e3875200340088b5083bf214454541d384960914123847c835f175417441a5913e07ea0a8c50b02a105d667e874319f505c6144856716a2088c5d2888a82a315ac0f1413f952215d207fc5c5113d00c65a6805f0061039e2fd821081cb2d3406383451195037e45c828c80671f6442a803281a31bf45a840c98e3e3a3431040bb811a1cc205bc7f5084502d65ab80af182a213a051ce8d0516194438280e0810f031c1a2826912f602a42e684c906fe23541588055039901de0ef81f680eb06144ea40558286015409f40738de6021a038c1bd075d012611f821d19ce0124064877516a235bc4ac8d7710c60f2c21681d3039e360418682090932127405181b7070a2282025cb550086151c25583ad0ab501264ac823f043a339c06384c900962d5c378877516a235bc1a7805f1aee10b46c187b30f4601cc11e8077047e08746738b5100be218c063832f00922eac3da80b5075e01c403a40b596a2075405d407780ee237c19e8b5480ef26642318a830e3a0694143407584ba0ed2039c21d013e339a025c775009610b46b78d76809708fc10e8ce7065e36046c18b5112b2218c02587b30f460294063825f075e081c3af820909920e144ba88df0809012e2fd8049847e08746738863018e10945a840478486179a022cb51037a119201dc4bf09f100ae2708bd10755009646f89c10f89001e0038025060a2d542938b50800f033c01282fb060a001c015803b0e06001a01dc5cd16ad00ae3818b570b520d8c5a88576800f001c2ea85cd0a0d001e0158b550ace2d4400380cb004a132c17d82f709f20e7c0cc86a2805700ac2ea85cd0a0d00ae17b82f106022d444f582d516aa01d400380c7169a032c01282fb005602d41cf81990bb900ae5a8830105f60bdc1c2837f09820664221857a804b2d440128b4d018d0096182804716aa15b473c8d5b0eea09ec00586fd008a0bdc014802516ae0bcc7dc8a0500563d5c00384cb1dba0c0417d82f100923e2c06980c7019e032c7838ce7100627444e484451d1a36dc3218ec91ade1b546d985510a32194421e804b0076159c556832500ea010403b86570806197c46f80810ac62a0c0f4807306ae20fc3ce822b1dfe17443e182371dd2334c1b28eaf138e07b42f7868d09d21bac67e815105fa084c1704077839a173425280a104da01cc161403b8052001c1788301004a2d5c18282f705e6011c5aa80d3009639e46ad877504f6002c40184451b6e190c36a8db30aa214646b78ec9018e339c78380491f161bf40228a05005612847b48f571dba2a2454388df131a193c423879b10221a34362803b0c160cc41f781ed19a601040ba845d19f60b6c0af80ef0aaa1f543c4407580ee176a025cb550086032c06788fd08921d2c3c1806f0982020405881710d960b042df88c080833bc477986fb0c461e5c0018040809300945ab84ef09e21302023cb55140a011c46f83a709a5011e01a8305000e132c0228a970f2a0fdc502830105f60bc417b89d3150e21dc4c688db10a2159c0d781e711ee100c0238045103a2a5c3ca8a0505f60bc4003888113921c6c429809110ca215c21784a50eaa13ea023cb4d0092222c05980730f9901160128b570b9a0c0417d800705ee1194023804b016e01142ae897f09e203941bf84f4808b001c0128b5701be2d3402380b706020bdc23280450b9a0bec1788b5500ea012c50288df01022a0c037844880eb02d42308075098102d626589b70142039c15e404786020bdc232802516ae00a42e6800709960bec1588047039a204c1bf80db01a202d447340d1805200945ab85cd000e132c17b82fb05620c042328047039a0dfc1ac830509c2204c07f847901b601141798315000e2e0426580d0862b039403985b90da503460688b54808f0c0417b8045140a0bc44d8897f0ace2d5405f82d506f101165aa8d6f004a2d5c06f8ce7005217346de830505ee0bcc00384cb06020bec17886fd08ca1e543ce879b1ab6) (ReplayFast.packedGroup 6 0x9ba005c00916ae09a41a180330b9a10dc0048b570b9a04cc019834304d205345df80d5001607a40cc885108a21a24300400b96aa010c00388df1092132c6ad808719ce087434b8e8d1e0e0c842b68e79094227ac7ab81bd0dfa3ee47c58d6f008a01040058343008a237446f800916ae2d5402183210d2e27ac0de879b102209dc0f3899b08860cbc4d78098801700dc764800b1ed222641f08371065d05366ad800916ae00cc0438ce7043a1a5c7468f07037a0ffc2f98b550686001c1348323064215b473c84a113d63d5c2e686fd1f723e2c6b7804500820404115819f1ed23b2400541018466053201bcb5506be010c4f581cd0cf200b436f80370ace257408085c107cd01460508051057500ce0048b57037a0ffc0198595087e11045aa8207065d00ce09980330c9e0352019cb5500122d5c09981bd07fe17cc134800706860c8c1908697055e17344f5841f0c9e087c02289d1139205d41c68791006621bc4ba8037085e2ab43ac84e50dd62c1c4c0864682eb2514235805905660bc4115414d85e2139206ac4cb097e087a057c63b1dd20cd4169407d8642112203dc46111cd00de34a84a906f100b61af807b0399002600489ff015e1a5a012c37f01a9002609989ff0fca2bbc0d780af006e00241a1825700fa27fc057890d006e095c30d88b9068620cc3f2802516aa2bbc1ed81af0f2a00b427c407d91de1c4c28081a90d9900de09989ff0fca2bbc1e28b09006e132c03e81c302ea1a3c223407d93fe04cc01b84cb0fca2bbc1e28b0900fa27fc0578133006e132c10f8257121a2d547648e8d0ada078c328843d19a60f6c3f28aef0f2a2044534860101560d0c11083171ed205343048739048a0c8203ec175088e2a342ba4037837a0d0c01b8ec91d1a04cc5aa856d03c6194421e8cd313fe02bc3f28aef078a2c241ed81af044201f41a183db16aa27fc05787e515de06bc15282571022079c30080ab056e06641368010854b00dc099890d16aa010c4ff80af0fca2bbc0d789971346111413480071092079c30082a508ad01f61908175071e236c12b841f00fa0db40cf853907010db67b4824510b61dac1b68188848b12847ab824d0dfa35bc6bb842d050e1d6c5aa856d1e0e36f44ff8f8b1dba356c02082290cae079432f89c70f3e3ba477f83570f6e19947b88f830c62082c14088a70c5e3dfc7b68f5d086a3bec7728ed10ea609141ff8ce70b3a021a1c7c90d15de27fc1e28b09071e265a01bc133121a2d5402189ff015e1f9457783c516120f6c0d788df07460ea44cb868313460d0c1528037038605d41c7ca81155a0e3a152c9ff0fca2bbc1e28b0116120f6c0d78199056e02ac152844502ea1d644ba44458fca2bbc4ff83c5088a0c820d8c8810361113622682dc88af02ac136444b902611ec1784447921a0e3c4cd41758fca147203ecb0113fe05d403e8740888b09fc3c888af145a0362221c2330d2a0de401688fd11721f72166cdd3059a3742214c023004209d2212c019003609d21c7caef078a2c041c7442396ae1f944a9442186fa073220fc85f152617421b6c6a70c020db4474441d90b61f8c353860110021a6a20dc8b903a1104626589770e451016003867687ff0d0c190800704d20c4a168c2d106b90fee0648ed085f735dc17d43f3908e25d21d6cdbd07590b8637e892084fb048c17781e50df909be774827c81c71f944c1400b8eea002c14686431dba0bbc28c8651087a195c32f866301c63e0c7b887b706ae3bfc774879f125e07943d88ce7010d079649082e0806f0e7c006801306c62d4446f826f014e270415d8995006e132c23584df07fa0ffc0f243ed9b8a0eaa107c20f05a50b5e40a82d6866f3a0419b43ad92420eb21eec92112bd0b6e6d882da87b72434393433785720cda1e9c56d09650f466f480068797175425684f4878b243456e43b59b7a116430f42d78f3e1ca416b43b388b21c621d6cdc50757116448b43019b520c020a0c14112cd0e762b48edd1dc90e4e033890486d715845a8436791be26bc245899680f708cc02b807a86cb06fc5a842b19d020ac21b0c46d179211ca1adc1c704fe22da1a9c35f057a1d12191c5e906450d267418516868f172449643398ada2d5219bc2d7066b3a3474a432f802206da16ccb550e8a0fa215ec0a10b860b6415e4325882a12ec207431588060732182c9af0956265a129c8dd13de21420bdc25302f635bc114423d929a08f4470430192be116448b40718246339c195807085f710b437e42f791c21bf2045c3a501150bce2b3855d150d0bc633c847908fe227a051c5e701450bbe143875a85d308a447042e19b7a116416dcdc51161087610e817b1ade1ec2068c92101a1011e2738046849f048c12742d79d620d92169ceb107a50b0e758836085833abc1e9428b90e20a2a15cc8711d350386070828a8563038474d41ed9bba07b2148c2b91b690a3615c8db684f709ec6da428784f636da005c27b001509762b7861684a70bbc309424d85de18e210ec21d0c25092e1f68b50848f06f41264245866a143211fc3350aad06be2e681ae846f24343934179895605e2111c9f3083900461d48010842727645ab421191fe2d5a05bc915016d00ae0158b5684131b143f7859a840f094c2bb41e58cf2089a0f1c0491cf1011e32180470521048e10e86388207))) (q (ReplayFast.packedGroup 6 0x273c07c88fd00fa1e0c3a58125012e0d8c0f4806d10a20abc1a9807b056d03e61a1800b11be01144f58aff16aa004402185e90be62edc0de831f010e08c4117809706c607a433f8851030e07ac1578a1906a613f204bc233045e08d4118844a810f17341a180270016237c02289eb15fe2d540088043176e0c840de831f0402113445c857111ee100c028836303d205fc036832910a10146013800916aa27ac57f81bd06420d0c0288394810b2d54021874505b21d3c2a588ba80172d54004804513d62bfc2fe85e90be62edc0138321037a0c7c2e68343072a087c26589cf010a3014043822f012e167411b800a812f002402285fd1e0e3d5c18f8027037a0c841a18395043e273c76e85f30bd217ec5db8aff13d617340428c05010e074c7468e79009215b4328822f099608cc764843d0cae197c11a8231135e033c250834f1ab6123c673821d050e37a404b807d02161c1c272818306c5025e7648edd1f16087437e8a891ade1ec449085510bce24bc3cf86e906ae0a240d4828102e218c47c189511ed2249414f838b07ea07ca043c0cf0686010c19081bd03f6113445c857100a2092c1b14085843e273c2658343037a063c1108051046208d4119808680a30d0c0218321037a113411588b903321784260404580120c840a340399172042a013cb55004e237c09782690b9a0d0c57f8039117201140e7819904561f1c345808506be14fc0f8404585a62bfc01c88b913d6009c00888dd11b604bc134834306c601442cc88c30bc201140db405184d204bc2e6834300a20064010851080a3002413485cd11f204bc01388df05a617cc2f4831f1eae12844f58a970ed613ec52d8aff007222e404b8051032627ac1a182ed012a085410289df06be0d4c1c982d080a3067c7b48193086608ec39c8d6f077a3c1c2b68e8d1cf201243288dbd1f1637a41af813b004e00241af843315fe00e445c8a9713d61dac27d8a5b063e08ec39c826911f235bc2508f57077a3c1c2b68e8d1cf2012432888df025e36f47c5834f1bd2159c4ef88f700be0734673837f08060e8417d8ec908aa0bbc21e8edd0bce0b741a5805119a603ec07c83ea8277272c09d81e7121e0cbc1c289e711ce04b44cd84c919a626bc673836700a2140c28a8ec904fa1eec21e84551dba0b7204bc3bd04d223e42e6834306e61f1c34582b7065e0e1404b834303ae0bcc47b86af06be0c1c3dd40978456025c042835313ce239c22887bb050a14544e589af121e266a183c45311cd0b4e004826906860c1c0de402796aa04bc6de800904d223e47c58343069e0c7c6f483db0bfa3c1c746856d1cf201243288f57086612844f5876b15fe2a5c1d78897047613ec19a8d6f0aa6159c39c8925004e087c6698611139e0d9c76e8ec905de10f42f3892f0f3e1ba41ab82d31dca3b443a98051067d0b4e4a88f830c6219643b7865f1eba0b4c7b6843087b700241348343060e2a5c19a412f825e002413488f9063e0abc42883af93d61dac57f8a970dba22bc51188971216289c2f1438f939e24044b0434b8686181204fc34b013d0db62338edc80ab1324054805486cf0cfc071435b818e0eba1a7c123067f123c67343399f1618c216ece79066e0b7219ac1d503ae25d2194c1cd055e1f1a191c623100d0c7e5a68009091d0c5e42886dc85bb1d4c16e42f98dfa06ca173c17105010b76768824f1dca197c13682dc85c33b9419c886c81c71bf407142dd8cc60d5c3c9426f9eba09ba169c33f0cc90a9619f8f7285131edc332426f8f6e3dca136ceeb1e01093e774865a848b3ba478041e59f6e19a20d7cfb70b6906a67dc866883133ee431b41719f7216d2073c0910b3500a622f835a8023003400840098012108c014869681c7093c21640b591fa0f9a04ec43d0cb100a600480290f361e7409989cf0a1e202a014c00916aa027446f88db11ba038c5a6804315fe2404287864b135e00a4209855b0e9e153c05a4029813a236c46e892b01c62d3400489010c960b9c4d78343064223b40d0802916aa11a402187850cf208ac0de40e381c602744f58b5500860d3c46d88dd125600241908133120211a4173864b11da26bc0d0854502e20b5405f828f0cf5027600480e701c60fc44ba856700122d541a7828902e2064c1a789a7140e26bc085821f10ea273c18f85a70139039e5a689cf043d027604e83770059038e073800901c62d5c31a40e780122d545a689cf0a8e010c57f89010a1e087c4cd88db11ba29ac2a080b591721a72004c1a90fca062400481d5121a02d407384f109de16941a184c106360c4a0d4cb57031200245e88b5706860754003887283132d540c485270011062600485fb16ae1f9405a409f8992017c04f417584620ca416e414d8e0e2772089c35307cd02be6698502810f204c23d810080a309346bb896d0a060b841f6400b80a20402004c00b00122d5c2e68269152e274c46d876b15fe10740c4404583ce0dcc4638850806f3b74057403387163da2005c1bd00122d5c1348343000e00cc2e68d5b0eea1bf47dc8f8b1dba3d5c4f58b551cf215b41ff86970642078c0218f071d1a1944005843f088224442ca8ec9065e19fc21e8199126601fc17c87c719ce01041af845b08c2087432b88e705de197c46f83670d0a044c6b7822b116a1ec40f581e507c624bc06b879f053e) (q (ReplayFast.packedGroup 6 0x9064fd863c83931cac120859d03910996480864a84a727dc16a424f818e01561a280548497110426642119e0e194416b816b0dd208420a1c1430495084632f8210849700fc20c86e082cb3b2419b824502d60592122cec9066e1bfc764824505c108fe3d88236847b1b241ce826c825f140c0974137826e102211bc3dd075508d6214842505c908b612f87d6808b3a3476e8e7908b236f448b83331dba1dbc4ce8045067508863748220845725443b781e2840b0a2413782048423198c1ab82108443197c1ab819a80632d340188241068220a210acf5709420a24108c951040b069c0e981710501078e7ab84a103c5002e01b8f570942002c10240279eae1284144826f004d08160e981b9040905fe1a483fa8217042c475817e8337254414480278336074c013420b950e2a1446e845e83ff09a41a1893e83c71be47bf866703c607fa102c1991efe06a414041ff8352066414040b7816e1b320efcf7f03bd07ee1ee8038832322040c841658cbe0d5c0b241f796a235bc37e869883e739e43bb41899dca09b41ab84cf02cb2544144818903a60b9a0a8c23f02a23a0c151414f829e05941c741f1849a0be45a841eb96a2048c17d41e59f0a082a0f1cf850671077e7c2851a83133e0c0c441d39f060ce20e7cf5f1ed906e67ae862c83633a0c15c41a99f16234a0d3cf8b0351066e7c581e483333e2c31941938ef2093a0bfc2c3049d05ae21e824e829b1de432b413b8ef21962085c2c30cb103260648ed2820308bc08040d181a2042a014c81d005104be17b8b5081a3038c068412981c635bc28180d116a2257c37e412591fa0fa203fc3d50fbd00be5a885610832015c017807f0ebd044e3fc81f681c7038c5a840f996a235bc07c410b86021bf207cc6fd05d103c65ab80f10b7503060c980c081e330442d740eb869a253a060c185037102ce0d88b4c81370f440ff4097803200843508b9f0a21021e1a182510d5d02161be81b68103067c1a185cb0f8d01fe1c383a3081501ee18c81bd040101be2e982510686067c164830280db0e144bc406386fe129a022cda90df61204166823c8073116445840379ebe0a92005c4a1051100260058b5713e600dc01c803700162d5c4f98aeb00120d0c19081bd12861d7412a82730b9e09942ea80a10ed900e648688a9013609442af8997014217545aa89af135a0e4c15d8063033500de0058b5713e6002419081bd121a0e2404d825104d61d343868b55135e010c01b88230a4a011435c40379f16002c5ab83891286002419081bd04d62d540f1890d1d1a15b43288043018e339c09189f301361c344d78e791e0e05ac2af806d1dba22a45758f5706861bf46f48d6f044206cc03785e7125e1de425083af0082356c32b87b10cbe0eb47408753006e0d5c14481e5050206bc3188f8312a23da44688a3b01b200e4544406f851a1d6a036c00b16ae27cc5758321037a09cc3f587e9128609ac42880c710490146171835c808b002c5ab8aeb13e62a5c3b58a1f02ba01143f587e9042228940ef87990ea101165ab85ff0722069c4918a25145e147c1cc81de804f06bc140400b804e356c004848f19ce087437e8de9008a002c1d68d6f0f61002e0048027037a2d542b68e8d1cf201243288de91ab6123c673821d069e011417785e7125e1de4005801106420d0c1ca80cb0cfa12847b480510bf63e2c2cc85e90be62edc1de8f57140a01bc0e9806c80df12845aa8f57101a01fc020806c808b0024013800b008a06f45aa801106420d0c1ca80cb0cfa12847b480510bf63e2c2cc85810bd217cc5db8e8d1cf201242b68651077a010c57f8f5711be28141a78d5b091e339c10e82870dfa0c7c6f482af10a207a43b2832d1ade0884260836914d21ec402080b1143e248452c85510e72179c497877900de08c411a8085025201b43b98cd301f6233407b83e503d60a72037c0450012009c0de8b550ada3a3473c80490ca237a41a78d5b091e339c10e82870dfa002c18f82af1ade1ec449085510bce24bc3bc8aff140a00441908343072a032c33e88510eca0da41968a69143e296439c81e9098202c4110804109423da402885fb1f1616642f485f3077a3d5c46f8987101a08ac2a582b3054e01b43b98cd301f60a3c078828301820d7423d406d9e0e2d542b687530582196432f866303520a040b886311f0625441ab86c91d923b42028c0090642051a022cb55001628140048027064206f418f8043068609a42e688f90d2e051c1ca85f30bd21654065821f0996273c04b81fb0402153c075806f1512241c1978081044202cc32089e6801700240138321037a0c7c0228bb70be617a400588df11b623745aa804300222bfc4f583430b9a0e5403d806d135e0144118822f010e08bc1188b5511be07a433f885103d60abc089408786c6130404388fd14d201f41f3818706a60abc3768252810f08cc117823504622bfc5aa83850bc2026445c870701421a7423b82af09760af444f40518012009c02285f30bd2002c46f88dd16aa2bfc4f581bd06420d0c1ca807b00da26bc0088043089a22e404385710e9e0fe4028822d03320d8a03dc5cd00860c840de8901122209dc0f484c10bc20dec45c844d046208d41178233029a19e2036c0450bfa009c0de83210686173400588df16aa004402185e90be62edc18f899b0996) (ReplayFast.packedGroup 6 0x1f9c03f40819dba0c8a03acb550086072c4f98ae91cf23b2403a81df001236a46b78b51121a092458683c504b205cc67381fb051a37a40f587f50fe6039c6ad87b1046e0cdc5aa83ef009203840be8b4d037a3c1c18d8f570ada220c7468edd03de1bfc0b5832706ae21b4772808104c23da4020822a8103072c4f98ae900ea077c486824902fa2c341e2825916a205cc5a6899516aa002404087f3016e033c00887f501ce0fbc18d839f065e0d8c4f3838508320d7c320808f0afe208408b40e793e62a5c1208316819f0c6c04680cb022101d60408b55121a02f406781250086057447e80e714c20aac003868110560e7c2ad83e70832033c004825700ea16142028b5081cf039c0ae88fd13e62ba45aa81250086033c18d80bd04ae02044868a6912ae211c5a882ab06f219d456e83430796156c1cf80cb0d01039e0e5815d11fa27cc5748b550086033c004831b04ae020448683f111be237446d80070ab60f9c1eb8419082a105c0e789bd094a16e42db812b094e0afc05581a10bae19c43fe80e682bb033c12b8081039627cc5748b55121a090450c88b902ba27cc27d8241019e2ba448681990f3a289444e4199921a2ba40e589f309f609040678877144a22720aeca8911be23743a7889d16a2104c20c83430795049606781cb13e62ba44868a97134a088c12084fb11ba289444e40ef91b2215c0da40cf96a203bc067820281f7105420b81cf0b0a16e40f240cf818e2d3406780cb0cfa172c05e800904ae02044f98ae916aa243402183c309820e7c21f8513070e0df445c8a1911fa0f9c20c8415082e073c2dc85b70256065c253835f0c82013c0478971133503be5a8834301de3da46f480bd1e0e072c004831b051a11646de8e7916aa3b247ab8da90196031c7468ce70ada0a0c091827b0206179c497879f01f602045748b550012356c0a3815d0b0a166445c81cf040e066207dc21d0da2245c37f810b10da197c11e835712a2078c0228d6f0f6103be30281bc8103072c4f98ae91cf22d544868ec91eae00246d489af09563c1c14681251bd206e4746856d0506077c6de8b511ade0a4408185e7125e1e7c07789f315d206e40ef8b510686237c12f8b55095626bc48685cb0102065c1c084cb133503be7b4820301f603bc063899b03e2096c67d8b4d19ce273c36886ff0a0607bc0858045064e06a2101c343091907962db812b073501165aa856d1d1a39e422c89170dfe21b46d483b5008a1c842b4836e83bf2c3443c83c4837326bc4868b550956265a0b9c1bd050d04965aa84ab135e24344cb890d15d2237446d83d7049226f412f8125012e2d42092c125010e2d42092c90d135e27cc5748b550956237446d83d7037205cc4cd84cb11be2ddc1af81250d26000c0e68403067a2e045a84125943613ec45c812483732ba448681cb11ba236c44e89af16aa12ac4cd824907ae26f400388df04be2ddc40888510ce207a40d0815b0d4228e45a8822307de27a44b541a98f72078a0ccc39f0e9d00de14480370372074c7bf819903520a020dac1b507bd073e12b8419082601d20e5c5fb03960c6c3558b508397001c12f88f916a1056e065824a82a30544764886d1dca1dbc0ad86270c56073c7bf81df03ca0a042848e7882cf26ac4cb40df80c202ca01ec03d039501d6252832b00ea138a01ecb51087600f45ab85f9051e109c12a84bc8097046c3998110807b00f40c28202807b0a8c486803d09b60a9c303809701be27b402581cd006a19e419581c1054900f6486843b01be2ba41018187030a060c153804b15d227b450d8a5911ea2434004832b09c6000c01e8166854f096412b85fe854b152419581c109a2203a151c90d04910a3e12a82ad0306080e5aa80430096002419585470382080c33c873b04ae276c5ab424995d22c341244269952e09a2146c6fd16a106ae2dc85b70355020e03388210536136c041416782ce1ea2083c107076d0a1e18d835a835712ec0d5427396ae16cc2d682590baa2c3404b425b801236a467381eb0da209aa124c7f10e1107b667381eb0da2048c13d8243169a22c40f6887f05fa04ba11ac337046a1e7a097cce7025d08d611a861883b727ac269897511fa26fa073c0e7022105f63928b50817b0ef45aa401788b236f46d4812304f6040c139400f96ae05f45aa8017001e02f41248b50817b149429680bc82fb2d540ed829d050d02f612d81db074e243457489f3051e16cc58682a3050e17542998b51012e021c0be835f017a0a32151c1db050e005c007829d04922d4214ec03516a10a3e0ed800f002617ec29e428d830e2a5c50c42878a8e26fa142c8fd134a269c481406591fa2a5c4d3806485072d5473c856d009219420fdc29103d6090c2f38de9134a356c37e81fa84fb1e7c1104273843a0b6a137c03d046601ea136c2510cc109ae166891683f71ec40fd4269865623f44d3867a82f705ec36880091b5102d65b0889f0a9607f2000c001016501de4ab8a8280cb2d541f3835f030a1e0c03b829a80b32a2424480b4809b0e2c02c89490bea132c004832b011e266c4d78b5504ae1f4c026883300b101362c58065009a20cc1b042218bca0882122c09d0d92197c1ab866312a2069c0e98171050107be76e8244801300245a8417f914605fc382886c83472d540f7835f0e9e0f9c45c88fd0345)))) (q (q (ReplayFast.packedGroup 6 0x197c0178d5b0942013407c861903de0d5c0cd8f69148628ec3c883f082b3010c19581c1074e151c35c415182b21b9c0874139935e12ac132412b865608cc2f64125819a25a208bc32b0382010c2a381a480e7032c00a807281d717cc2b280ea810726bc1f18b5517860f9202dc05b010503460688b508227002441840e780121ef2051c243008e028a005c66301ce074c0058280822301740ec410d9ade00246d48290801706bc0058170805f00bc5ab4101850a2d5a07dcb0d16ad03de005824481eb002c0b240f380160842073c00b034d03660058188816f002c10240ad8016085204dc11316ad00ae005802a8103002c343407f801618fa03ec78f16ad01ee1e68b5680eb0f545ab40638ff22d5a02ac90d16ad01364f98b56808b1fdc5ab4037849a040c13d80091b5100c65ab87f9122a17fa017c02f0fee1fe414e8851134900be109800b865600dc5a8802f039627cc57481df121a2d540058b51068602f412b80750ec6214446d88dd11be2a5c3fc889d0f2a088c2d8869f137a06b4580813f006203bc27c8853099621f4298402f805e16140a3402f839627cc5aa8037001201d40c382570e760a54163835f0526002c5a883430ec621440f388df152e013402a807513e62ba45aa800b0ece08ec39c80370ada3b247468e790012077c6d48d6f0522040c6f485e7125e1e7c0c38257052a0b1c1498b51068602f4783873b05061d8c42881e711be3d5c2ce859900c615a4234809d19a6197c0228f6904e2067c197802f0841011605e8f07039627cc5748b550ada3b247468e790012077c6d48d6f0522040c6f485e7125e1e7c22c8dbd03e21b4448b86ff10da08f41ab8b51051a3d5c4a8820303c6031c295804480c716642c881cb13e62ba45aa856d1d923a3473c800903be36a40058d6f0522040c6f485e7125e1e7c5a88011017a3c1c146828304ae01d43b1885103ce237c3b381871eae3b74308816b0dd2197c1ab80630686158414f8271033e099c47b80d71155018e7b489510406078c06380f719ce334c0948503008901565a680c704050136184830f116603d407981d70ebe02644dd80ad10d100de0e589f316aa01d40058a9715061eb2005c90d03962ba44f9800b15ba002401b85711172159c1958075030e095c39d85d500861e345808b5104d219ec2b2855515120bcc2a6804d12ae0a4c10081750b1606ac0804037806e237c0048043065601d40c3897303f208042a6854b16a20cac0c382570e7619e4118841306fe100c4948325035610aa026c8df0e7a26bc0d189a3124e02445108609144a296c543818b10a20ad42cd877102ee0dd44c2879701822d4201bc1cb13e601d40c3803712ae2a0c1348b50806f072c4868ae913e6002c56e8e79009200241958075030e2c3412b873b08b236a46ad877504f6040c6de80431d923d5c224820115122d446b789590dfa08bc11986790da209d426788b101c200dc45c8a3b155a1e347b48e8d1dba0d7c497837f0266022c311816f0f3e0c1478387c5132a059c04e86e919ce1d3c06a865f06ae334c208874107460ea41ac866312a2054410684d70b32026a01bca2501b1002e48680bd010200dc4e7878f1bd2018c05e8f070ada3b24004804d08b236a46ad877504f6040c14681cb1b7a020401b846919a605ec4588e791d1a24bc3cf89170dfe21b411e83571eae01240708569013a197c02a815b139e23241958075030e096439d8ac900862ba448689f311fa078403d8f69033a1f9c304839f113a05e43b081a319ce1ce418e8045001635bc112407b80aa07840e588fd017a3c1c2b68ec90012013422c8da91ab61dd413d8103051a36f4040803708d2334c0bd88b11cf23a34497879f122e1bfc436823d06ae3d5c02480e10ad2027432f89cf11920cac03a818704b21cec564804315d224344f989510fce078c3048883113a01140bc88df0ec2068c67387390639018e03a818700861ffc5a84055808601d40c3807b16a100de2b681cb001202f4783832b00ea061c12c804d0e7611646de8e790092010c6ad8ec91eae36a476e805519ce005c10e80e10da201f41e889c71d1a245c3cf81ef02d60c9c1ab80630ada3a3473c8dbd1ab608743688459122e1bfc4368ee5051a1204267876f006e18ac3138721076a35bc3d8406380c62d4203ec0b700ea06340e5818713e6211c3fc8851150601fc03e40b784062d42054c5e90661018e33c807a80ab17340ad832b018e0d14054805500c60722040c04d04b20cac5a680c7068a02042b48b4d018e02f412c8009065601d40c38ae9121a02dc4d681130ec20c3407d81c50b0a167c08683550d660e7c3a740b78ada00246d4804d1b7a356c674821d0da239e40e58049002e03845a68149017a3c1c14684591d923d5c669888f04ba186419b809d0cbe02dc46e88db1d1a0f5c37f8de9091e21b40228d6d047a08941ab800a816f072c1958075030e01fc3b0844907e502060ad80a90b9a235409c81c906fe0dda03fc1bd16a101365a881cb121a0924146817d1bd227cc57481df1cf2012403a818d04b2010c6ad81871d9200246d4817304de0fbc5a68ce7060a02dc10e8d6f019e07ec3d880e1046e15b4158833700fe09c41cf832f087e0264441804d0afe08b203fcf071eae3da474686ff021621b432f823d06ae25440f180811192) (q (ReplayFast.packedGroup 6 0x2d547ab8f071d1a39e40868da912b2090c6ad8d6f04521bf41ee8039125e15b414180ed0dfe035c32f820f0dae1284017894d0e42032411e8357016e3b2431440b196a2042c00d88dd11b63c1c46f8e8d005204ca040c04306560504003405b96a204ca014cb51000e00a404f8ce680532d445aa802f012e00240de80eb00a2004404480a904be001c40c84a113d604346d489590486356c37e8d6f0f620f7401c805b01da334c49e813d030e00a202dcb5500860204004808f0df63d5c1418b550ada010c1958e7911fa050c1f5811b1172016c5438925020102061f3853f055207f42578363036e227c058808080a302a40478021003e010c1958417082a0b7c08985b7016a016444f8050828715b41ec8ec9018a3da413082668037237c4f581430036007400b412f96a22d540e6812f11ed050e46f88dd16a22d544f5879b12ae050c00e801682870cac05980430cf20734226841b11ed006e5a88b550286006c47b812e828707341f7412f8952091a05fcb5116aa27ac021832b005e017c05284c9067a19e40a181cd016606140e181bf0cf60e144bc80be821700bc05e41019d92031207fcb51065602cc0c281c304d225d207cc62304ea09f207bcedd0c461ba206dc3370139035e107810a818b1bfc43682d701ed03061ab80b6812f095c2e68096817705ac475809c816706142ed400b8f3e179400540a78ebe0a1a049cdbd0765002e32f800a8117106441c4079940e26bc0224077939a09fa035c5bf01fd018e4ab87950401002e44a800a80b3055c37a80b4808b2d344e789c502a201aa01eca9709a607d448e88df02a500ae0c289eb04d213ec52d80c0802f005c5a840258c320a344704017807a356c1bf802f0b9a00ac02c8b5508263a341418e7911b6237402284811d9210a400482570266201447380251eae12ec26484c71e0e133c67380630992339c5aa80251e0e131c0178f570dfa04cc6ad837f0b9a3a341418e79090210a4010806100ba01dc10e800908b236a4233836d0d5a17946b788810cbe1ec46de801707ba238403c407780ee2074059888103d227dc4a08363102e1c5405485d705e2061c4264077843a39e4746800908b236a46de80170da224bc3cf80771ade1ec203bcdbd1cf23a340048da911c2186437f886d00ed018e205844f0ace15547b4808b00c600bc4f584c9103a22040de809311fa124c48786c50412086c4cd816d127624e44434093898e12ec5aa8043082614ec29f83e70e96035c25880b503560eda031c2bb002e0db4031408b96aa010c16582c5119a22ec2a683e6807b0dfc015805916aa104c74682831cf2236c46e804509023b242148005005e002422c8da90f2a00f47ab84cf152e27ac4dd808b0f4a12dc20187cb118a3c1c4d68061169a339c669812304f6024c233836d0d5a17946b788810cbe07ac6de81030da210cc4588739025e01e2049c9ad19a62a5c3ca89bb16a200bc5aa837f082623146738b4d0f9601840458f07096e3d5c74682831cf212042148005001211646d4809307ee02ca049cdbd086635bc39c81ed025e04a44978619046a1bfc436807680f3186437f81ef10da0d5c772876f016d01de07b8f6903fd00f61bf802f0b9a00ac02c8e8d050639e446d88dd09023b2448789111326240413b8f071dba1cac2f28ce7005e12047468429001211647ab84cf152e094c26e87630cbe13ec492800b12a20d5c374879f125e36a4091827b005235bc6de810303d60b6a015c05916aa104c022802f04ae29ec535803d122224042e6837f0056136c03b803516a101de5aa8547008614ec29f846f11720dc40538a1906ca0baa01ec02f00b22d545358a7b0826011412b803d006a2d4201ec03d0a8e19ac29f899b11721f54294852d0a5e1e9c388891c80b30114017805916aa104c03b8b550826244448085cd01aa100c06285210a7d01de01e866b132d0166022807701260dac2b38b5507e2104c3ca8b5100f22e0402180b913d601642064093808a01dc01780db0f2a0cac5a8895716aa104c02180f90a961534080800904ae02e41b887d512aa024c10f89a100ba125426184b9135a02ec46681b703060a642db81dc82031d3c4d784ab132d036e1bf809309122d5406d855b008503e65aa84130a7e156c3ea874681b723f44ba4093881e104c5aa4077804600bc48789111216240413f85cd06fe035427283f101b605a2022c8df104601141fe84010ace2d541d2821f11be00bc4f58351151223f44d38b51055204cc1cf89cf06b101165aa88df09023b247468429005e002422c8da908260e941d38f07043e132c5a88d6f021a04cc4e78edd06fe101c1ac805f073e339c0f58243008a356c37e82610f623d5c1ee8f69116239e41418063925e17943cf865f0dd20d5c0564045952e274a018c13316a100be03e803d00fa018c26d883516aa12ac1d28055005e0ec4018804510a20cac0218b51004a09cc33c8149039a030408080770125018e03e8b5509560e940048055076209640228063008621445a8802501f225f20a4cb5501f3106402b83e713be0ee204dcb4d19d2052422e407d96aa3c1c5a8805507120eec026884b04e6157c7ab807d0266273c004809b19a600dc74682831cf201140318851132e26bc22c8dbd0ada36a40178d5b02f622c44e3815901f2186437f820f0216) (ReplayFast.packedGroup 6 0x27ac2508de9017a00246d4810d1ade07ac12185e7008e0c6c7648f5716a20fbc001804101e500765a8831b028d00666738002802f3a3400a40138012004c14b401596aa39e41e9401389b61d54452400d84be029405340039ade07ac6ad8b511ade1bf411f400196aa2d44099802f00021e540018025063627ac16a8aaf0fde243c09f8a971102095c38d8853017a03bc52a8b0715e6024427d8a210eaa24d410b4001802600340018019002a1e6c3ce80290002255c021832b0032060c031812b002e19e2000c39f0036000401c401580860cac0098003003200740f481bb0552060c05988fd025627ac0ed835f039a21dc46f88db002a09dc00d802d0e9d0076009800d00320e7c1f78031003a005a01cc01906be004c3e5400180c2017402f8001036d00ce1b8818112a900c647b81cc805b12ac4d7899a8037132c0458314802b08644aa87d501bd004e006856700260e7c2e081e90f2a1e740e88b5107820efc154401396a200c400d8567005e15847b489eb05aa3b24019856713d60b54021801b000600640098105002a010c00c879b005204b41af802d06fe201200ac3f105e6236c46e8269103a061c0c288b706be00b40e8812d01722012009c9eb0ace006400a80130d4a273413f8a868067334c0048f57021a36a44ac82431ab63a341418e791ade1bf4021832b1e0e15b400c822907ba00e4497879f003e197c0568357047a21b437f809b046e0f441f781bd017e010467386e908ba3b7467e8139009500c600d8f070ace15b4746802f001236a400c8ec9006203f40848cfb19a6093413d8b510ac21bf47b489eb1ade39e414182d50366356c12182291eae0f7401c892f0f3e007c32f80ad06ae08f443686ff08ba02fc673403181222d4400ac567000600644f5801305aa2734543879b0f3a09fc13b8014803700bc05e4015841202fc5a64013808623f4134882f07cd003601780090032079c131808d003612ac1d2832b00ca00342b3807704150036019801b095600bc004808d00860334195811b01860054006801300b2098c00180310956010c08d80ab074a00644408121009612fc30e85971322018407f857880630e945a684c5023a047c01881370b6e1dfa019c1e7004a000a018c3a5098a0c2c0a284090be21d12012ca9707ee21444e9401b805e00945a6801b11b6242c2ec821f071a132c4e78358803700c401281e70036214410f8013005e00345a689cf06c6132c0f3801b10a209fc0218019019e02a425789eb12ea2d4418b88fd01d60fbc0de898706be091c074874b016a0bc4035837f0e1e1df42db81068037079c13f8003005e0024046826307ee006a018c1e7135a00cc0178009004a2d445a6800313d60644006801306c62204046826303ce006413f801b10a2071c09683f1150603fc2b388fd00620184208837f048d00ce0a580808063003413c86e50b2e02ac039401b96a227ac3f688b7030e1f6c13484db003625d2012c0a5005d008633e808480072d440188f070ada00bc00484591b7a36a400c8087094227ac6b7810d1cf2040c0248021000600fc02b803319ce07ac74680dd0da222c401e87950656356c7ab823312ae1ec403180e9044e00940c3856109f63da452c8ec9092e031201ec019010e008402b801d06be00bc01e88df074625d407481bf02b500f64f5801913be0b540974033810e008400c835f00a500c601784ab074a034c21c84a30bf900a63ca832b12ae02ca010c019002e073200fc09d11d6064a00cc02f017a00242418da916aa39e402486fb003e0064783807d13d600c4746856d0ca2016c673812304f600841328edd005201140188b5500120cac03e808f0086095c01e8007011200cc1c28b51065e07a40c18851053604f40338118806700245aa832b00fa236c46e8031006600a446f8257011e00f40548881103a001c429804316a206f447380eb00a20b7c4b783c9052e04641e383cf0b6e055416c4045831e134c1a38d5b1ed208741218b511ade1bf43d88f5707ba22c4497814d0cbe02b41ab80f71d921e7a01ec09716a100a603e803d16aa0cac03e89eb006200cc06a88dd0042132c4cd891111b6237c5df82651d1a3c1c02180070b9a1c5c0c88028807b025c5a84021801236a402d8ce7024609ec5aa8e79009215b4746865113d60cac03e8f07011e010c40c86fb0042007c4d789ad02a2043c3c28cd300ce0f4412b80e310420a6c1218f5709b63b242f3803d138e356c3cf831d0276034432f86ff10da011403e89c5012e2d42022c23d06ae128404f4033801236a402d8ce7024609ec5aa8e79009200c42b68e8d0ca227ac195807d011e120c0218021003e1e543cd879d1ab625645a88d6f1eae1ec412186fd012e0f7445889c700f201f45a880971102339c7468f07011e2064010801f027a1b1466980ed0dfe083c06b865f016226bc0a8810f008a3b242d0804f00d23b7443684cb06c200cc06c40b180fa3c1c00f801904ca03dc1ab84a1013d01e649888110f2226bc4d680d500f20e34087804f00d20d8204fcedd0df602dc3b78ee51d9221b202dcb5100b50206098893080b7031c04f4059870604940db401b96a200245aa8043065600bc085801b003e008440c8483012e02c44ab881100b604f4669808119ce03241e8825f01d602a446b81150b6e0162064cb510012))) (q (ReplayFast.packedGroup 5 0x12f41b1808900fe00d408b84af02b100165a880030002149c5aa400396aa02f40048da9021a37a400e85fb0036011c12185e706363b247ab8b511e0e15b400283ef037a123c5a68ce700060a2c0058cd308d23b7474682d7102a007c32f84a113d601043748357016e1dbc77281f2801737a405e80091b52043400e85fb0036090c2f38047000a2d442478ce700060a2c0de83ef0ada0c6c7648f571e0e12844f5800d094237a405e80091b52043400e85fb0036090c2f38047000a2d442478ce700060a2c1f78d5b004a00442b68ec91eae3c1c2b48e791d1a031437f8f6910da0984005862906c61c040fb815f02b60082006cedd0082179432f800d16a200742478ce7008606f46ad831b0bd217cc6f4800903ee33f467d816302c202d40938893040500360d8879f0dd20d5c05b876f1dca3a340bf4005803637a45a880bd08660014006848f169a339c2348cd304d600246d486d10252008c6de400d96a200a400e85fb000a02f4764856d16a239e47468f0709420a0c2b48de9001236a4086801b0486179c0068b4d139e00947ab80c51ed2158447b802b017a023c0028901152e0c6c12f80e501ce0b2402189cf03ea004c4cd88b9010500ae48080cb05fe0bd40168b510ac2010c0ca826101320cba014c1bd072d008e0a787388037097c1468d6f16a206cc0f58071018e339a005ce791eae02f4783801701b608f432f80c0800b00742fd8b511cf2012474684a10ada3b246f4810d1ade00246d48edd001a339c0f582430bce001437d800b00de3da2002c01d0bf627ac54b80050052002400280231bd236a40868d6f001a339c0f582430bce3b7400e85fb16a239e40248e8d094215b42f485f31d92159c00d802b0ace00140118b511ed219e439b402b80163bc477982cf090a08e44d44029950e2d443d6802a80372d440de400d803a17ec4f5825f16a20a1c00684c900da0252002c01d0bf627ac012825f16a20d7c002828700be277c04a40059eae02f4783801d0bf62d4474682831d923b7421986110bca197c1af8e7900921284012856d051a37a40868d6f001236a45a68ce705fa07ac12185e7002e002c3748f6906ae158422780b711ee006c030876f039a3b94002886d0dfe024c11b85031112334a005cf57017a3c1c070892f001500965a8825f004a0c6c0de8343062100961d188df16a200442b6825f019613040128f690cfa1aa2012c01d0bf627ac2508de9017a00246d4810d1ade031c67381eb0486179c0518b4d043e273c76e81e91d1a0bfc18d825f051a3d5c78380250866238c0148e7901ea1e642c082370f862794057402996a2081a012c01d0bf6) (q (ReplayFast.packedGroup 4 0x279a008c00b01a62652005c007003a236c46e8ec9002a002c004856116a1002600280031eae2d542b68e8d050639e401480091b5237a47b484a100222d440868edd010e008c08185e7002e24bc00c802916a20d0c128831b0eba06f200ccf07003e00ac00d8611049e1bfc2198018803b00542ae8b50802b2d5446f82510c0e003400a8027003a1064209835f094a028409a401d8052003c006860716aa0c6c5a888f704da189400e80cb0a4a00cc29f4015801a00540438b50802b00343038b55002a1064209801d16a1005646f87cb0052237c7ab800d1b7a181c7648e8d050639e45aa82511bd22d441a188f709f2017c01d84cf0c4620cc7838cd3006e179c49780150176197c0108d6f04b5009e0438b5080432d542b68e8d050639e437f82a1003608f47b4835709e600841b6880680430004013401d84a20d0c288400b8042002a00dc20f01ae21b432f823d06ae0072005c00b003500ae00080f8805300040174025800220d2011c00104e5003e000800e8043000407d401f8002088200ec0010335006e00080f0802700042af401180021f22006c0011151002e0008074800f000402a400580020132001c84b0003001400180010bf50016001800700022d445aa8111000600045aa8543000a13c45a8825f063607540038313069a) (ReplayFast.packedGroup 2 0xb510002000c0038ec9001a0022000c003004a0d0c003800b04a200145aa85d300de0034009819714760044000889711fa20aa000c00100f500160148343037a1812001c00d0006021c5a8400396a200140018029001e001c18d826d0046004600380cb002213045aa835f073e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a0082050000000400004000000000000100090800008a0200020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a0082050000000400004000000000000100090800008a0200020000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a0082050000000400004000000000000100090800008a0200020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 45, 53, 55, 59, 79, 84, 87, 100, 154, 174, 204, 206, 213, 219, 229, 231, 235, 250] 0x40008a0082050000000400004000000000000100090800008a0200020000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
