import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ba1742a81d) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63746d85b)) (.fork (leaf 0xf61d439853) (leaf 0x115623444))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622a452889) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae35469893)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea39452865)) (.fork (leaf 0x1021e43a869) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xcb58f240)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b232463889)) (.fork (leaf 0x1c61ac32863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1d439865) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbc5712e0)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a432829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20238440861)) (.fork (leaf 0x1822844e899) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x114a27)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12581a)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x10aa13) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x12e25449883) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec39853) (leaf 0x138840))) (.fork (.fork (leaf 0x101147) (leaf 0xb355f2bc)) (leaf 0x17a2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21a433865) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x15a29416825)) (.fork (leaf 0x1be2fc5089f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d239c728c9)) (.fork (leaf 0x104a07) (leaf 0x140850))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd2d9e33a)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1a432845) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x79072)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc33837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc3d802fe)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x14227c4e89b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2444688b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xc217c2d84f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16224447889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f636c698cb)) (.fork (leaf 0xee1cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x105145) (leaf 0x1d239c728e3)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce38c63867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x101153) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x4e01c)) (.fork (leaf 0x16e27c4b893) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x116a2b)) (.fork (leaf 0xf21d432835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc05792f0)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be35c63897)) (.fork (leaf 0xda1ac2582b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c629451883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ea3cc71873)) (.fork (leaf 0x11e23445883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2744a893) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11b806)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea35462895)) (.fork (leaf 0xf21a433849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e27c4781f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd65a5348)) (leaf 0x1161b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c234466891)) (.fork (leaf 0x1ca1b432825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x12620c09803)) (.fork (leaf 0x1b62744d893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ca38c628a5)) (.fork (leaf 0x104177) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc758730c)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646b859)) (.fork (leaf 0x108a0f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2744680d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023045f8a1)) (.fork (leaf 0x10315d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x11318f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e61d439833) (leaf 0x11762726c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ba36c6a8d3)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635469853)) (.fork (leaf 0xd219c23827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c71867)) (.fork (leaf 0x1021e42c839) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcd593242)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x5)) (.fork (leaf 0x16e2644b893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0x126645274))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d80a)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be3646b8c7)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844e891) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023c4688b1)) (.fork (leaf 0x19224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdbdb035e)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1021842e851) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023e4748b9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61cc31833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb5563234)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21a433865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x620bc1682b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a473869)) (.fork (leaf 0x1021f43685d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd4da2246)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1b432845) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2744d893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239471865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11f88e)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b435865) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2744888d) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe0dba24c)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa334628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a224446889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61cc31853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb155b2b4)) (leaf 0x1da2b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e635c69893)) (.fork (leaf 0x398370680ce18823026) (leaf 0x103e00260))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1422741081d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1f61ec3585b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd159b244)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a23346588d)) (.fork (leaf 0xea1b434865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x6704e)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d432855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11e88c)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x134838))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1c62ac51883) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e638c69873)) (.fork (leaf 0x19623c45883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12689c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xce19431823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1aa2744c895) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb956b236)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a432849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xea1942a845)) (.fork (leaf 0x14227c4e891) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd85a9248)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233448851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1322240c809)) (.fork (leaf 0x1762744d81b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239452865)) (.fork (leaf 0x1021e43b875) (leaf 0x13e84c))) (.fork (.fork (leaf 0x102151) (leaf 0x120890)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1021c434851) (leaf 0x114621440))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x15229c52889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x10f18d) (leaf 0x148689288))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe3dc024e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1141bf)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1368bc))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1ba36c668cb)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1a433827) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e434859) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x121812)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x10e195) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xea1cc32855) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbd5732e4)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a432849) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xee1cc33863)) (.fork (leaf 0x1422744c821) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023c4778e9)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdb5af24a)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842f851) (leaf 0x12a824))) (.fork (.fork (leaf 0x820c417811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1a625449883) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe618c29833) (leaf 0x11de34270))) (.fork (.fork (leaf 0x107147) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1b235462895)) (.fork (leaf 0xd219c32849) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e26c4b81f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1d239c72869)) (.fork (leaf 0x1021f43d85d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb215422815) (leaf 0x123896)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca1a432845) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc4d82302)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b435865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744688b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe05b924c)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2781f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0x1378be))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc738e3)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce19c23827) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce31c53867)) (.fork (leaf 0xf61cc3585b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215429845) (leaf 0x122894)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0xea19431845) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023846f8d1)) (.fork (leaf 0xfa1d432835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc157b2f4)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf61ac2582b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1422744c895)) (.fork (leaf 0x1c629c51883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae31c61847)) (.fork (leaf 0xe619c32863) (leaf 0x12b826))) (.fork (.fork (leaf 0x102131) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1aa25449815) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb8569236)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d21e434867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da394668ad)) (.fork (leaf 0x2022043c841) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x124898)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x18620c21803)) (.fork (leaf 0x1b62744d88b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca38c52865)) (.fork (leaf 0x108177) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc8589310)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1021c436851) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe35bf24e)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c631461883)) (.fork (leaf 0x10815d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x12223c46889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf61dc39833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x102145) (leaf 0x1be36c6b8d3)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de39c71867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xce595242)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x720d419815) (leaf 0x7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ea1d439835) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xbf57723a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3646b897)) (.fork (leaf 0xf61b43584b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023f44087d)) (.fork (leaf 0x14e29451883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x19226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xdc5b1360)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2644a893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb6565234)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b23544a855)) (.fork (leaf 0xe21a433829) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1622b41882d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd5da4246)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e2344668c9)) (.fork (leaf 0xda19422825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da39471865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc6d8623e)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c23646b859)) (.fork (leaf 0x1da1b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12789e)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1a228448889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb255d2b8)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x131832))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2844f897) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10117b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd1d9c336)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba3346288d)) (.fork (leaf 0xda1a432825) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x73066)) (.fork (leaf 0x1b22644b889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc357f23c)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1be35c4f897)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e634c59873)) (.fork (leaf 0x1962ac45883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xdf5b724c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x19231c62889)) (.fork (leaf 0xd619431843) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21d439855) (leaf 0x13a844))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xba56d236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21c434865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1c22844f89d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd95ab248)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4d893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da39462865)) (.fork (leaf 0x1021e43b859) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x107151) (leaf 0xca58d240)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1722a453889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe45c124e)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x1288a0))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf61d439833) (leaf 0x13683c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1722a452889) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433847) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e43a859) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcbd9031e)) (leaf 0x1ee2fc5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d232463889)) (.fork (leaf 0xe619431823) (leaf 0x12c828))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023fc778bf)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1d439855) (leaf 0x125643274))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbcd722e2)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21e434865) (leaf 0x133836))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac32863)) (.fork (leaf 0x1c22844e899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1161ef)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12589a)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f859) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16625449883) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61ec39833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x104147) (leaf 0x11a804)) (leaf 0x1da2f4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21a433865) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xea1941a825)) (.fork (leaf 0x1be2844f81f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43d875) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x123816)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd219422825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc39867) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc4581300)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2744688b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c632c61883)) (.fork (leaf 0xc217c2d81f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a224447889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc29833) (leaf 0x13783e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728e3)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1dc33827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x122814)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1c61cc35863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x5602c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d42a835) (leaf 0x128649276))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc0d7a2f2)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf61ac3182b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3345688d)) (.fork (leaf 0x16629c51883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13623445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xdd5b324a)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619c32863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb7d68236)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea35462855)) (.fork (leaf 0xf21a433829) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xee1cc1b833)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124818)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c234466851)) (.fork (leaf 0x1ca19422825) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x14620c11803)) (.fork (leaf 0x1762744d88b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ca38c62865)) (.fork (leaf 0x106a0b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc7d8830e)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c436869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2744680d) (leaf 0x144858))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe2dbe37a)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a631461883)) (.fork (leaf 0x10615d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x11518f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f637c6d89b)) (.fork (leaf 0xf61dc39853) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e6354698c3)) (.fork (leaf 0xce18c23827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d895) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c718a7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcdd94242)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b234464889)) (.fork (leaf 0xe619c31843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x720d419825) (leaf 0x85)) (.fork (leaf 0x16e27c4c897) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc2a835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11d88a)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x102169) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10313d) (leaf 0x2023e440879)) (.fork (leaf 0x14227448821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15226444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdc5b124a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1151c5)) (.fork (leaf 0x1021842c851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16a2644a893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61cc29833) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb5d64234)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21a433849) (leaf 0x107607262))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c64869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd55a3246)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1d436865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4e89b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xfe1dc33837) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc658523e)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac3282d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2744888d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe0dba372)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf61cc31833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb1d5c2b6)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635c69853)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd1d9c244)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x19a32c6288d)) (.fork (leaf 0xda1a432845) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x6a054)) (.fork (leaf 0x1722644b889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc2d7e23c)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1c62cc51883) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e638c59873)) (.fork (leaf 0x19626c45883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdedb624c)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x10d1c7)) (.fork (leaf 0xe61ac32863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb9d6c236)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a432829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822844f89d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3345686d)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd8daa248)) (leaf 0x1f62f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x15222414809)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e43b869) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x104151) (leaf 0xc9d8c240)) (leaf 0x17e2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1be3746d89b)) (.fork (leaf 0x1021c428831) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1622a453889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2444788b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023045f8b1)) (.fork (leaf 0x10215d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x11018f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be36c6589b)) (.fork (leaf 0x1e61d439853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1b235c6a8d3)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc34867) (leaf 0x130830))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021e434839) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x121892)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023e478881)) (.fork (leaf 0x10f195) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c237c6d89f)) (.fork (leaf 0xea1cc32835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xbdd742e6)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c69897)) (.fork (leaf 0x1d21a432829) (leaf 0x10c611266))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844e891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c4748b1)) (.fork (leaf 0x15224444809) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdbdb024a)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842e859) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1a625c49883) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61cc31853) (leaf 0x11e635270))) (.fork (.fork (leaf 0x10c147) (leaf 0xb4d62234)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b235462855)) (.fork (leaf 0xd219c32829) (leaf 0x106605262))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xee19c1b827)) (.fork (leaf 0x13e25c4781f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a473869)) (.fork (leaf 0x1021f43d83d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd45a1246)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1a432825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2402803004003004)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11f80e)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21b43582d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe05b9370)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x129822))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16224446889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61dc39833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb0d5a2b2)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1f61ec3986b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd0d9a244)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1da344668cb)) (.fork (leaf 0xca18c22825) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1942a835) (leaf 0x12964b276))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11e80c)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1662ac51883) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15623c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12681c)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce35c63847)) (.fork (leaf 0xce19431843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x107131) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16a2744c895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb8d6a236)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x104139) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e899) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3945686d)) (.fork (leaf 0x20220430841) (leaf 0x141852))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd7da8248)) (leaf 0x1f62fc5e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x12222408809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10a177) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x120810)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1101d9)) (.fork (leaf 0x1021c436831) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x147e88288))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe35bf37c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c631c61883)) (.fork (leaf 0x10c15d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14224447889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11862926c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c698c3)) (.fork (leaf 0xee19c23827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xced96242)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d236464889)) (.fork (leaf 0xe61ac31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x87)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be35c4f85f)) (.fork (leaf 0xf21d432855) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xbfd782ee)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf61b43582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x10b13d) (leaf 0x2023fc4087f)) (.fork (leaf 0x16629451883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63d479873)) (.fork (leaf 0x1922a444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x102159) (leaf 0xdcdb224a)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce324638c3)) (.fork (leaf 0x10218428821) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16a2744a893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb6d66234)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3746a895)) (.fork (leaf 0x1d21c434867) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x720dc1a833)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd5da4346)) (leaf 0x3703e0600b91682a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233464851)) (.fork (leaf 0x1ca1b432845) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea39471865)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc758723e)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1b43582d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe25bd24e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1a22c448889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb2d5e2ba)) (leaf 0x17a2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e636c69893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xda19416825)) (.fork (leaf 0x17e2844f88f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1f23a4738e5)) (.fork (leaf 0x102a03) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd259d338)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1b434865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7506a)) (.fork (leaf 0x1422644a889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc357f2fc)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x110619268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x143856))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdf5b736c)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1a232463889)) (.fork (leaf 0xd619431823) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x110a1f)) (.fork (leaf 0x1aa2744a815) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21d439835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbbd702de)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf61cc2d853)) (.fork (leaf 0x14227c4e821) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1131ef)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd9dac248)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e43b839) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x109151) (leaf 0xcad8e240)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ba354668c5)) (.fork (leaf 0x1d22a453889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe45c1380)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2982167c1d10792162a052c65901490b3621984dc859711dc23f806b094a06da164ca55032e077a0ccc8d50332236a163ca150f150b160cb8496857f27f44f042bd9066235215dc8dd1606236a15bca1110fe235215ac20b14a90a8e51789f713722902150c96512ce06d214ac945129229b2148c8e505210a4e1c5838d03650a3614688bf052323a40dc428f827604f40db428d94b622ec0d088be85170e141c081b2850b0e241c381b285033bcc78141e583ca34ea136c1e51a7109ae0f28d3684af079469a425583ca34ca0eac1d5189d09460ea8c4c849b0754625424b83aa3122122c1d5188d075e0eb8c40847f075c61f423783ae30f211ac1d7187508ce0eb8c3883b30764611423183b23082117c1d9183d08760ec8c1c8437076460d42198016304a10bc1ed177908560f68bba842307b45dc420f83da2eda102c1451735079e0f38b8a8407079c5c441e983d22df20f7c1e916f507765b681ef03ba2d7a0ffc1ef16b507ee527883883eb292c32141f3949a0c7a052ca4d014900ee524803a83d7353c41b8d5083cb34bc0008d3083c71e643cd879d0f3e06e4438887514d9077e1038a54833b29340cd819c83b7022404041d9982e070460c41d7986a30dc0cdca5503361bdc52e41d598860714622414b9806300454c8bd8822304445f6400b80162ff45f681d5001607840f68bfd02962eb45de8bcf001607b40a28bfd02962ffc5f28be717b22f2c5dd81f3175507565e08a9682972fb45d18a911749002e0fa814b03da2efc0f08bb103d62e840f38b9103b2075c0ed81df03c607540058f011dfe2c82005c00b165d07560ea8b3c83c7078c5a341df83be2d520edc1db16c9075e0eb8b7483b307945c1414b83da07840a281e703d22f545de8baf173a2e2c5be81fb03ba07645ae8b5f16b22d340a58b4a83f72db45b341f583da07840a28be917d62f640f88bcf177a2ebc0f9cb9b17262a2c5ca41f197b22f0454a41ef83de2d240de8b4a83df07645a641ed9766070c5da41e1828a07ac5cf414583da07bc0f081dd03b22dbc5b88b6916ba2d7c5ac8b4d028a2d2a0f7c1e916fd07b60f38b8c83d707ac0f481e5170107ae0f38b8e83d32ddc0018b7883cf2e140df8b8683cb075c0f08b7283af076c0eb8b6283b7077c0ed8b5283bf078c0ef8b4483c7078c0f28eff1dfa2c7a0f2c00b1659078e0ea8b3a83c3075c0ee8b6083af076c0eb8b5083b7077c0ed8b4283bf077c0f08efd1df62c720f0c00b1655077e0ea8b3883bb075c0ec8b4e83af076c0eb8b4083b7076c0ee8efb1df22c6a0eec00b1651076e0ea8b3683b3075c59f81d903b63bdc77a8b1683b7002c59241d983aa2cca0ebc1d703b23be477b8b1883b3002c59341d7966a07565268b3080172924591400980122b3c00541d380122b3400541d180122b2c00541c980122b2400541c780122b04005400780122adc0054005800a29f400341c5800a29ec00341c3800a29e40034003800a29dc0034001800229d400141c1800229cc00141bf800229c400141bd800229bc00141b9949e292c53441b7949a292453341b59496293c53241b39492293453141b1944a002a0d7c9c9001506b64e3800a8357255400541a9909a001a0d3c84b000d068e42480068343211c003419f9086001a0ccc841000d065641f8006830b20f400341819026000a0bfc80f000505ee406800282f3201c00541778e16001a0bac709000d05c6383800682df1c0c003416d8e02001a0b5c6ff000d05a637e800682cf1bec00341658df2001a0b1c6d500050586368800282bf1b34001415d8cce001a0acc661000d055e32e800682a7187c00341518c32001a0a7c617000d05362ed80028297174c00141458ba2000a09cc0070b9e0012099c0070b9a0012095c0070b8e0012093c0070b8a0012092c0030b860002091c0030b82000208fc0030b7a000208ec0030b76000208dc0030b720002089c0090b6a002a086c5ad001104062d3800881ff169400440fd8b12002207cc587001103d62c2800881e715fc00440e38afa0022070c57b0011037e2bc800881bb13ec00440db89f2002206cc4f50011035e279800881ab10ac00440d388520022065c427001103262128008817b108c00440bb8676001205cc339000902de19b8004816b0cd400240b386660012058c331000902be1978004815b0cb400240ab86560012051c3290009027617e800081330bec000409785f20002048c2f7000101fe17a800080fb0bcc000407b85e2000203cc2ed001101de175800880eb0b94004407383720012037c1b7000901b60da800480d706cc002406983620012033c1af000901960d6800480c706ac00240618352001202fc1a7000901760b5800080b7059c000405982ca000202bc0bd0009015605d800480a702e40024051816e0012027c0b5000901360598004809702c40024049815e0012023c0ad000901160558004808701fc000403d80f6000201cc079000100de0378004806b01b4002403380d60012018c069000900ae033800480530194002402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x35c20f2c1e5046a139c68f4235800e34b210ec26d043a139c68e421d800e34aa107c26b041e139c68d420f800e34a2103c257040e139c68c4207800e349a101c203049a07a46168236840712bc62c41ff83fe092c11a821d185507fe2578c5683df083c10384b5040607bc0ff84f48703107c52c42058cae196432784028323151c2ad8557040905ce0e081cb032205ca040c1bf010e02021b1c1bf01820284040433394c215141b1422f83820e020d4ca6113f625844f041a3834606a411783328b2f00cc09b458b95d2249a1a7c34f026902fe0e180be8a6b14d453045378a6e298224bc49714b916263978a5287630ec452d4587800220522c2c1c91395160e4cc8a5c8b030014428457f83a616aa2bec8c114b50bfe00082fe886307040b943af875e296a1d9c3b314b50ed61da8a5a87730ee452d41c7838e10c22bdc1c50e1915e60df8080805b06f4016420d841a29522b6c49d14b9126e24d8a5c8933126452e41bb838a06ea27ec1c909f908261048a5480e3000c03844df89be297a26ec4dd14bd15a60e086dc86bb0d7452c44e189c2297a2b2c72b14a515663928a528aa71cb4529454f8e4e294a2a6c1d314810d6e1ad8a588a93279c530454393be29822a0c9e914c114ce4f28a608a632784530452f8a5e2982258c0090b6512ae25584b114d508be5828864842317d452941e9845e07a46058c031802050a0f4c533042214c40f48bdf178a083c10384b5040607bc27a81ff16ae2a045ac453384222f645ee81e90a632f04063452d9a0a110c68145279be60f7c6fa4525867e0d140d940cf94c2284c3ab8460819b033c06681b28a37294c228816d0a231cf4148450394aa072c0c881de89f729540c58221041113e621f81b285d700dc17544f794be137c55d84dc89eb2d9c5b542fd85fa3b1a279c2fd1d8908461088bf6896b12d45cb4207840e2e9a133c2631546099a277c18300e60992276ccd90f42336a275cdf311d637d2273cd1503da344a26dcce719b2336c55a44d9832e126a1b0c05b00b2077a19ac2930a710b760f681de8433064c52a421591ce238c536420593ca21fc52d41f18bce21820f6c2dd14a9078619a8a6083b3061c20941d7878a23ac52d41d586c229620a2c4a305d90446379879b0f1d043e4438883036903466d083751b45002e26c84db03aa075c0f38c3303b20854102800b028a07840f68c13180230545e081f1021e2f046008b9301a1043e5cd8baf02222f04600810f174504465de8bab17762f445f2811117f108161028bcb0432052c5f042158432052c10a8be517f6002c60a44db895e317226ccc6f18bd08c62578c5a83cf08c426c821117f6079c10a8be689b330441088bf517da303c6018a9b180108460f38be317c207c40f4c1dd178d079e0ee82051799077610884d909b6079c0f48b6703b9136e25a8b9889b3081c5d440079a42001c69144d79aba00146af44d39ad60d1c6b644bd9c5e253471644bb9d32104474d42fd85fa3b0c2a48ec085fb0bf453044b79dc6074c77242179dd600247764215840a2f4410b820703c22eb2102c215096e12d410244b7840e2eaa25acb93012a2e52257ca5318a21c4c62941eb94b235446a781eb063a2972246c4330595082e66c82b319b5081e5d186591749018652a820700c2082a245c1c3036d121e73e84bd1cfd11d60a981b888c329844ef8b0b13cd115e022804904c1115602b805104c1114e2998a6088a31ca4529444f847208ec0d944438fd2294a217c553053a098a216c68d0586041a215c4a5094e06da214c86f10f206e21a3ca5f068e2962213ca5b117e2c0446044259176296a211c29b036d106e73e89a51cfd105e5758926882709845438264882313b452f440f868e1372204c4df14bd100e09b81b9000a0a3a1fdca5b0792153c18483ae87e31cec39b8a6c87db1ce439f8a6c87cf295452c8339056a0d6c10380ab00c206da172c89f05c90f8e3aa875307c3214c0da42fd9d823b0c17e89ff14b50f7e47988ef03710d7e1af8a5887bb3234651429f99b20a7c66d43db903223021ebca5f088a0df21eac54b0a9a0f4e4618a5a876f297c222837c8743237c56f88dc872b130c535432f865e294a0b2ca5302ca0cbc3c943858e1e0e0637186dc86ff297c26b8ac309b50cc61988a5e86fb135c52f437994ba2844150899886cf3aac0e48eac86c710ec29b43599cfa39fc4d589ad03710d5e16a813686a706e440f88c2869f2a3c098434b9b8a376a1a4ce3b038e38f219bcecd066d0cee21d852e864b13c4192433986be296217dc2fb1dad0cde17d8ed486530ca452d43358a6e2ac42964333834606a442f4185830a065442f43318866135a0b6ca530e5205b4393432f82e205bc392416582ca294a196c6e903710cae1b08a5885d329842b382e886530ed455c83b6862b072418a431f9cfa12a473f431589ca128427e42fd9d82156476142fb9da20744769416582ca059c39242f98ec21d7c0da42f78542277a178c89905e10bd644882c7142a06643c8816903710bce0ae81b884ff066c13f82d685e3225c0da41f383e60bbe41b8a5c85db11ec55c847c85d3298411e82e885d7065c10942cd93760b32146c28d14b50ba62a3853485cf1d5c509878a85cb22740da42e386be2962170c75714c10b660e8858a85af1d5c16342d18a62) (ReplayFast.packedGroup 6 0x41a34fc42905c506560ca81a711b91a76017802c8d3736346ca469987fa0ffc53541439806050c600469787ee0fca324c92f0c91039e07880e707611a5650a8a210a6d1a4e0d3819511bd1a46370854e8d1f00bc016468d86061a2e18c82fe8d03069c0ca88d88cff02ec1e581b68c6718cc434467d86d606da33dc4e514d519e673b85f10c4619d67428e87063e39ac73846739ce23a02338cc8704563222334ccd90f52336a333cc9303ff31d411a41dd831a126a0a5c1dd029607fa332c2110bde040a140cc750406325c63e8c5f03d107be140821103dd198e6c08d948cc3321c39a8c888053041c014810282e305c42a9465f94a61b9c39a85528cbb397c738430b94b6209c524830a8cb719640404657811a0a9c133465384620942328ccaf196d193666c87ab19b505a63c881690f15192e40c85868c93209c0a8434386860cf40d94647813e02fa322ca530c8717b44dd861a8c832974736831f0bca39d474286228c7f34f41848d3e8c7b38742008e1e8c7734f44138d3e8c6f193c46d815d0f211886251862082af237c0ab88d48c6b1b7c2b4462d8f3218b2319cad310cd18363cd860c8c6315a40da462f8e26294a316c79f14d918ae6f58e008107020c2bc46299c02385218dc31b05fd0106020803a829f153c0a785528c4f398c73a8e848c4b075c0db46238be612f417d85b504620cdc1284621894229aa30fc79d0371187665b8ccc8c37218c57f88648c3318ec46246178bce06d230ac79d0c9e1e42309c5ed10c6054c2284177813604d20b5c17702d61e4a1a9c82502a321840a88868851b296c14682910c760d4a308c54b0a5d183e52d81b9052218ec2be427994361e2a13ac27504f2077a306c6f30f25182e388870f036910e621c8437036518260c984308c0f1c3c117460592ba257c0da46039036161a300c79515de1e42019c02b0066042227cc1b3089e05ca21ec43d09f117fe52e8a128897113422581b28bfb024c1d8449d893a29722fdc1cd00591006200894114b517e60498a5a8bef25844b181b4860b0c0c18285f594b624bc21245bb85620972151c93303a61fc415145b182162a2408245af811e041a2d6ce5b1ce516ae72d8e6e84af393c71182568b5337e470645a79b9e37a22d2cdcf1bc5168e6d38dbc8b4335f46c844d39afa365a12ac25509a5167e66f8cf28b33337c67c4573896e33222b8ccb3199113d66598cce895f12bc651421b843631fa278cc6518fd139e10d8c78846b319463c4207840e16c46fd420783d616bc6f241eb83d616b46e841eb800e16ac6df4007800e16a46d44007800e139c6c9400783d6081c11a80071a8907ae0f58d7e840f13c410385a71a1513c626585a519e9132e25d85a319c112ee25b8599199512de25b84f5196912de25784bb194912be12284af191d091610d824518f5076e0df8013050a076a10dc2330436319a166c2cd14bd0e160e089630ebe0e1213fc65903da09fa210c7f103a624f44dc8a0714810b7e51e8644834b0b7c0d240a9884202a2020c4f100810c462b98310896b16842b8437b8b420dea191c5a10645101e2cf84ca879f167c20343678b3e0f3a186c59f061907760ee85ba83ff07745f881ff096e3022119c1dd046612d45f942fd86ce0bf22d9c5b305f916de1b385b68be716cc2db45f19cf63a2a2f5ce791d1517a673d8e888bcb39e474445e39cae39a22f0ce571ccd177e70c826c8bbb37c470345db9bde381a2eccdf11c09175e6f78e048bab37146ee45d39b8e37722e8cdc71bb5173e6ce8db28b9b367c6d945cb9b3e36d22e4c24d1b11135e26b8d8a83cb33fc0f245c79a0207922e2ccd719d5170e66a8cea8b83335c67645bf995632fa2deccad1981002e0058c9a8b772fc411941dd8b7607745e445bb978a2f7a10bcedb042d094676c8216847f3b6c76f42319db23b7a0f3c1e71905080e0f38c808017079c0058c8483d3080c63441e78b7608c4128823f03d2079c61845bb840631b22dcc20318d5085e76e821685f73b3c17d42fd9d7e0bf22dbcebd05f913ce75d84f28b6b3ae427943679d2e0d9a2d9ce9506cd107e749841e897b3a4420f44039d1e100a136ce2b04d909ae714826a8693389c1a484bd1c690d261a48e428b6337842d7cdcd0b5b36ec2d5cda50b53363c273c1eb1af509366a5824c89af3534126424b9a92092a11bcd47046d134e6a1823483d7001c26984d71a8207ac6a944d789ae3582269c4d31add079668881e4843b343c10e420f9a1a083a12acd09040d001e2d38255000e341c2738d16800f001c69245a799e2169666e85a3998e166665884f5994212ee64584af98ee091610d8c628467301c0ff421b896e12bc12282331852301410d44af895e315225bcbef096b2f145ed41ef96b207ba140cb5703dd085e1408217096e3ba210bc2171de10a0614084b5096e3b9a25ac2171ddd0d9e1b38ea909763a821b3c3671d65107e20f8ea709763a7a20fc3671d61100e2018ea509763a72201c3671d5d09b613684bd1c7109b61a48e4684d709ac25e8e3684d70d24722425784ae12f4719425786923902126c24d04ae07ac6ad425789ae35a2126c4d31aed092e125824d03d63562126c4d71acd092e2698d74846f08dc12581eb1aad092e26b8d64846f134c6b94235846a08dc0f58d54846f135c6b1423589a6))) (q (q (ReplayFast.packedGroup 6 0x13e280851f08ae014c3418689009e097c22187790cee2f6414d47778d9a161a2d4cda10efa368a26bc19b0c0d0a9e6d18da106de296214dcabf112a36e42968cef0536330c657851f193a2f045f6814b050232a465d8cd118be014c60081e90436199c6538cb709b633ec10e824b0d8a33346718cf7041e08dc6c386b70ae2167c12a8d831b36140422a804f1476249c6bc84d31b62370c2df85c303ca135c2e5825f02020a9c1578df30a163b2470485211d6e297c74685911bbe16a44978dca8b530d2c2eb8dd70db237ac7008e150da61b3c2f1837394b236342d08dad1b82374c6f38dfd1c220d243688e650eee095c2d485a50b4636846d1836f06e629aa3bec37314b11dee2d482568ef31a243418a530d0a1de43a988530e891de609b81ed0bc2214c30547779cc21ab23bac8591b450f8642a83e0831f2b8c3e8415b94ba129c0c7849a82ab18840aa815b08551db605b81b684cb097c02782648ed3330c2768ccd19c519e65ec86788d4b172467d85cf043a0d2c12585d71b0a1b646cc86d51b5e17946e185f31bae0bec6f586a51c020cdc3b3ce150b6a1b4c3b2c4bd0c4f1b3c313463d9cea18f2323c28f0c8d108e14c84228ec7125c057849a8ebb3b2c5108ec88eb7223c44981b48433086416e44ab827e0504255828e8cf713a433d44db99d2136c6618ccc872b19a432681b8863b39f473f848707290bbe18e82ee8ea3133c15a42f382d21e4417988d88dd70a84375474f91d60b62385c0c1018606ca254c4a9098a29740db89ab0e151d2e3678e628bf31f844d9854c8a3b24bc2fc830885cb0b940be851c8e8b1a1c34281b48e73296c18383b88a3b147429181c114aa182452e89650d0a06d434345f5812602542fa412f825a2a4c097472d8cb22352304c1cb0c110c2649b892f07690b9628781c10d0e1a140da851d05ca1c34419821914b90b9629085050612070417286870d0a06d439688530b0d1cde3ab872f942a27aa396c68703821a140da86cd10320ee652d83b915120eca395c0b106da06da394c35f006e0ad2393c74d13fa27aa325c757142627aa184c3090e4e1a1c34282a1038206d452d88851066192a393c51d0a462974393819314a91c9e0be8431039629521edca5b125e0f6a325c8530c951c2e00181b88dd320cc2c3436793f627aa184c3671476141428e85230e161354385817d086228543ab8347033622440e086870d0a06d452a819314ba0a8441986e90b0e0c242c1472592c2180a386c8330e190c264bb830908ed1c7e03182608e3705f423b460390a6180a386c835092d1c2e52a81cb09b91c2638984dc8e0f0dc453546ff8586097a37cc069051d0d9e0498595147616342c885050a3a148c29084cf099a0d9c0be84308def00ac106448981aa0364535436780b21c1c37b86f900b2122427286ff08f21c0c448801703820d9c38084168e0f098412f80fd00ea1a2434184e514d61a9c05e813504fe04c2382c833106a15b2381c937125e0ec2380c6870d0a0f8237fc6cd1122070452a819314ba1a1c34286fd836a0a8441988530b0d1bee33b868900651be602c81b7016602ec24484788def062452a45ff8cee1a2409e810a8993064c2ff448993f61d344488a1513d6256c52e819314a9101e41888d8879b0b540ef436794b203d400e801b00060e041ad835f091207cc1b68a5d06420d9c20383cd099226b41ef46f392b61bae50889ea808f04c4023812c85cb1a1c17246e994220bc44f546e590d205440d381b88dbb1394271406984be01a413146a7827e0504535433b94c2151419d42f794c2284c17b431d863a296233cc143046519062a583b087a324dc1c083d1124d18f674284bd0b6917863e88aea8bbf3a8c33c426b9d4618f43538d9b0b960d2c2eb85df0bc219047318e5504d638547008deb1bae370c34d8db0850318fc14046db9d461902311cea30c4516ce75185b28db318f42ef42578d4e18f412b44039d46100a1a4c63d069116e631f85b884ab18ec12a42378c7608da265c63f03de132c67c424b8c76092a2e4c63b0b91080e31f820283d318fc0f4421b83de18fc10d41e78c7e079a0f5c1ef0c7618fc0f58de28ae718fc0f78572897718fc0f784ba800f07bc31f863b000e36f2273c1ef0c7e139a36bc1ef0c7e132c67944af8c7e07bc25742458c7e07bc12242338c7e07bc119414b8c7e07bc0a544b78c7e07bc25b8cce8b7f002c2df45bd801616f22f9cea30be50bf675182fc8b6f3a8c2db441f9d46107a25ecea30979178e35385e28dab1a9c2f046d38c7a09aa136c63d1c3609b2368c6a71ca51b3e3538e548d9b209c1848a5a8d9706dc215830708f11b260c981de8d8f297c0e6837c8d8b33641588cda8d870c7446f46c194b6024c2ab83ae8d7f29843ab8a150a851af632788d88d77300c35f8c008d7317dc0da881d13091ade0f7863f18ea12ba212c093012a1092082c105150e042235acd8d1b621ace6ca8d791b011ac6353863d1cb236346c18d951b62370c6eb8deb1c0238541358e551cc61ab472f8e53069238446fe8de71ba63704357cdad1af21682356cea31cee19d42f885b7097a1aa617d85b5066e1a92351c78d15e61e2a005c63f18be1a8c00546a794be39242208e4a8c7f30940c38c268c7718ec31f8a5a8d4b3b8410b46a383d2079a350c047008a) (ReplayFast.packedGroup 6 0x20460da875b0b0d19e60be81728467203c1198678901f2f0406347b3997233343d9480d8da236623b2c5190ec91aee018835c846708cc0a586bb17d90f4e52d892f07a50a4e0e581cd0525202e33d84e0901306dc18382ca900f083c6718cf68c471e0c72f4425820a042c49b8424841f1f6c10742558fb6095210ec7db0439171e3ed85c683cb1f6c0f240078fb6001a21cc43908560bb220dce6b14ba0d2473a85df0be2397c3118e5908363a121f1c85507c51a963ed8cbd0b8233440f286510d491cbe448872e900b065c24f48038dea066c24b462786820dfa2e8cd811b3620042e58dc30ba2375c2eb8deb0f4e38042f285190c4e188a400cd9b0d690afe5308885057d1ffe5308a371122150a3fec183094e11f2328cce709b613b432840df81c2037c23e47f9800610aa30dc5ed0c35155e2ab825e8883110452f47f7990e1cf464447b3853e338a323c14f0c8e154a329c7db1cd6297427a8ce319ee083c6c08d951b5637046e98de71bfa1e0c1a48e750be215c42cf82550b42168c2d2877b1cc239c474384bd05fa0bec329833709e6100c2d5ce811d06106c72c85aa8ebb39f473f89ad0fa918a66d08da301a219f204cc09914a916f63af87448b1316245698552830b061446f45078fb21f9c536432f800a06e2101c2910f66193c15d40d980d611fa04ec08d0c51026628a8521002e004414983871b92296c03f80970132027400082030a42027404c8097070e296c000852b0a0e145406c42038406285429084e114be1454283852b112a0cbc4b38744865f1fcc4fe89f913aa294c34180c70e8a296438786f50fc60cac1ad81d9030e107420a8479017201cc07c828f0cf60b4c15487f684072974736849d092e0edc0cd818d03ee08045298c75190e080c1c2874484071f6c2908cef040614ac64e8ca90b7a317c0f48c7d1922329c65e85c103ca330c6688757146e28542708e8d112a36e43ae84eb1bbe382472c8411063e12946bc892f0d061724063867717da36340ea835b17822f641478381028604dc49386b70ae6196465c878f11b61e2c26d8ccd11d21ed467d8ce5043a33dc368820f1b32360435a85cb1b2a370c2e88dd70bae37ac3d38e010bca14643a58e751d0a12f417e82fb0ca60cdc27984031d0239c472f87831bfa379c6e98dc11b56368c3ba832f08511fde09b86590f1d1fce51b864a81b3138452f87450d0e0be452c82c51422259c195835b0ba6036420e841514a613a438787f103b21f8a3f8c29d052e29aa3f7c19b092d1fb604f81368fd70b0c3e847e99b4210a46d147e38fbe15a23f0c6f50ad11f7e0cd86f5092d15262ad85450a911e7e506879f0f1d1f6e68282c31a05079e0f38c7518f91f5673e84a91cfd18c62fb863080eb097c03a82608fa724bc49b830901660ec2162ca5d0ace0b12308ca61050a18423e7c44509c11f363e8890a8f971c2c0ed47c994b210641ad47c791aa2c1c46b404d809a01460288797017d1f0e70085190e951efe40c810f0b0d1eee44b82bc8f6f13ac6fe47b3852206e441888de8db333641568cda8b8b01a40db45c18b8a170466c8cdb19a22ad466146d594c214c457d85408d9f368443b8da28d23294c0de802d036a084434845e38db2178a136c26d0bc508de13686d4841f083c11b4203840632520f3c1e7192d178e36785e286931b3c732424d869237e4709424b849618ec1268d8a8e53092c6c346d1849636121a4c3490da11b4e70b86d28d7327e435c43e78e520f9a1f9c01507e51ec609e870b0211174e44285d2828f21fc0a345fd94b6155c2fe46c983961b2221bc4370d191c9638983b689b329742b384d883b700340ed452d867e14b2304c89d0e4912a626384a88893112430447498e921b84387856883eb02540fa44f18b7213c23d5ca110a811d1e4fe85328e4f285429946678e9a14c22e9ca370e4d14b6223868a8a33385436943f388961a2a1b9c87f142a236a140ca070a99086e23c847f030e10442a7414793fa04363a3872e820310641f9404f8cee1b1428f8c9d195e16fc55f8ae917da031c5e0814b050232a465d85c50b72142c47d8907070235e42218147009e008400f852d112a36e47648e090a423adc2808a3b17b20234147821b026a012c0248ddf0f2e027c08082c30572330c5298c5f19de334435b86670d0a1a1c0f28d8d19ce15c465385c919f6167c65b8131043a095466681ed021a092c2d08ce31b0a33dc6cc820f0b9608dc6c086b51b2a370c6d685d31b82175c6ec86d91bd6380470a86d30d9e178c1b98e8d0f56206c40c8dcb0d610dce55f8e09112a36e435a8dc31b1a35e42d08d811b2a36b46e08dd91bd6380470a86d30d9e05f42858ec90a423adc280851914761ec46bc8ec908ce26d416c88610422042474683731b920e646e547b18f6237246e58285073204141088027004a218420884dc8f633a3435847af842221823d5c6890c1617823d3c6d90da91e9620d8a5c8f430a9c2d48a6a8887110c2758a5a8f2f011402482628f1337f43c1c6d11c220d22029cc8707da3222028c05100ae098a026c04d00a6098a3bccc871912198428846898eaa1d4c0da464782ea06e2314c021003e00642118646888737cc1e58df4828f300c0a38c00853737ac31486d2809f140428f84130a3e140402984570d061a2402783810269)) (q (ReplayFast.packedGroup 6 0x274e2cf84ed04a9273e12a857309da167a4e6cdd50f85272e412886093932bac3e848e18c52070c3f446558caa23823e1ce590bb237b43e147cb8c52195c3d0433d867a1f2a3e1c7a70f851b566ca88ba8aab17dc36a43f9872a000c36d423f8aaa0fe210bc23f042d222e2ad828c8f871f0c44549c7851e04da4e2c6590269270e15087f2938328dc3758684937f28442e9896712ca1d124dec8490b3d1b4e6fe86d29377031408044c78e5236621b1c4c70fd1091e12383628c3323a430c49b38c0a180c0da4929838a10a231cc6391251256e4fc895a9353257441c49a78852217a40ecd831af225da128c6870d0a1d14302881d0dd108c611882508e5f28dc4fc872e934b330c2b849a38ed222ba4d0c8af10e1267e0a58234933b36bc441499b9bbe16924ccc77b130739847388e87097a0bf4118898304a1265e6e482579b3236bc2ea85d704ad26562a5809304c5225e2ae889684af365444188f71bd6095a4c7c59f131737243584983918e100c18f8e8092fb35e44bb490b9af218a4485495b92b61fca4bdccaf196e13d448449799bda380234dc69b11ed25de26988871b1a16824b8c1c10e8925ae0e2828e84ab32bc25d859f109e09524afc92f07a615f656d857c9093336466d820b10911f6e18f8e5912b2257c2ec87da92bf0c7c75b85f3047e085c2da84bd1d0a39d43a585191c02377c6f548d78692228e73a831f1d0a17c44514871850a235a3e5c38b0d151efe00980150f95171e42981250f7d092e2e3824a83cb079412545c98b8e172217dc1e50b9108fe17d823e84630bec11845d590e217524acc8711bb1220e4388dd683cf079c441421d99fa0872440cc93110118ee005863a925724ac5304899913229824abc38106bd1f3e3e78a5e8c4f189c52f43f380220fca364c6c914a925563a9895f0dea181a0fdc2ef03f5210e02b88428f671ecc4264953830e1f823b2cdeb0ec9254625f84c1051d227e353889f14d5253e09e834e929b090c043825e9297021c1b14947810e1bfa4a1cdeb115114ee29d8e7e9283151c297493b86260bfa245cda301a2122c7424939851e04c2491cde71c0237f428c8922926b028409646d794421f1a042c09b0109095636b82549143228473e48d79bbe235a454c7a71c0222a2498ccef115d24b667185988997377c6f3420f8996083a495c545050a21423a1c6f50e861e3a461c57f0b461b6446144079436187c1488406891721e4245492991d215f2492c3dd09e9248e3c189228c7b12f42794337866e39b431e48879b5a221a491ce5f06921ab2490c1ed0fa1247e1478134923b1d2c445490b9b02242a48bc4ed19c513ce17e840305f613cc11f8337042d244e07a8478898f0714314448b9cfa39fc1ac84c7098a122a488c2d5025924361a48e74895326b4254490b9b2a23da2a8c551094611e2484c84d053e338a482c5230a0a097a480c1c5036d095e7008dd30a32379c136878904ad23f667d821c91f3324444048f79b56221a47ac241048606ca477c38107ca105a46bcdc90ba122864508e7e91a70f7465c48d1831606ea439c3dd0ae11b3e6d08da30d9e21cc53648cf8806231e279833691871b1431448219042168a460cd831b2922fe2b8859e917b379c45dcdab110e374a45ccda106d6368a357c6af110d1d9e43882fb1bae08fc6f582171c021d9c19b40058db600141ca484d9972213245bc74b1d6e2292426ccc30ed2333442648b59cbe22c66f38788915f33dc10748ad87ba32e46664085810a15e2454c5190bca1d2c452ce751d0a228e25e86a89143131426381b6913f0b4c098489d8d4e0d5a44dc7e10e891c6e2a3871a8aff35e400343f987f215fa44cc55f112f14fc29a488d8b42168a41cc8190dd1199e53089fd0ccd20de147834e905305f42184227990e089c64446bd91d21af2407c5d70f4d1f6e3d385e48d5f36346c18d950d5d1b6e66c882f19b51a960e181b88ca700bc016453b934e26a4536453794c214ec2ae85368b5729747358e710b5516d62da83368c7f298429d855f0a69174641b88390ba118ee41b88390d49106e41c841a84af20e41a486da840f20e441b865283df20dc40788290fb6095c31d81ef0c7e081c70645df9072177a356c8390d5909ae41b883904d51ac641c88370d611ade414880f0d6d222e41c86da8b4720dc2d144cb901e20a426545d5906e17521a5c837069507ae41b880f10521f6c0f54573901e20a42b944bb901e20a425d44e7901e139a36bc80f10521b5a257c80f105212ba122c80f0489052e407814a87bb20a41ee44b79052203c25b45bf905216fa005c829001632ac66042fb90720bea19bc839066d221e41b8dc0910720a465448819052329a438c8371b8521662ad85470a6121465308537156614ba30fc79b0c3d001e4148837101e363400346a9907216dc354484f853e330a426cce5195e15c2425c829101e317c2574849855229aa2ccc599041d211e0c6849e908b05f42ab4843817601cc0db476d80aa00d43b6484188d611bc1d8483f904a0f4a41eca61110a1d1a41ccec914423b2a41bcdb7112a36e241accd309b520be158882b855a06da414cc9d0eb2327a413cda110de368a23dc47f154611ea311cdfd0c451d96700876490471d2c73a48218b42167e2cf8254902b203c5f681430489204e46c8b0d11ad) (ReplayFast.packedGroup 6 0xeac1cd852e83ff159c402416b89e207fc440414788760fd451b88850d06051c38787110e261b3433b80c70d0a1f143e0874502d60d1c4978927070215ec1a38a37110a24bc49383810a42143c2828523099a287441b872f0e5609944df8a0a8e570b5450a8885051e04d413f88290e1a149404282b68af7137c208886910c219241088a1d106e13a427282db05aa28540ac86a7051e0f6c52e855d141505ae34183f5146e22140a387130e1e031c34287c506fa1c242c8850f0e560b5416984110e8a1f043888af10d9a24bc1f08723124e21a443081ab0e2a1c5c19c835b10ee0dbc177845b0cf6171c0e889d113ae25944a4854d0d7a126c536869f03361e8c0b5857a87b70a843744159826a041432c83a90f2205a43408291037205641ed483780c224e2395c88500c209a4391c92f0e430f84477426986ca24e2132c183082601cc23e418b86ca20da0a3c3f50cee031c3418885146e1b344978757028e0d1c4938381031607b416a87d105861f7450a8a1d0a8e09941a387570d0a1a1c15086e90e8a070413487e084cb297431a85250486021c0348267051e04d408580490d75062e1fa892f146e22140a38347124e0e043428687018e1a0c366812f008e04c432c8141027e1cbc50e818b051e151c13286850d0e151c50a83470eae221451b82a10dd21d140e086f50a4a1e3c12182ad141d099652e8a0b0ac609943fe46bb836e0adc17786ba8c6b072c1208193105109a62928187129909962ae867a828f1d5c1fa80c704ca1a0c4428a37028e07b416a87d105861f7450a85470e561a143438885142a1f741618757125e1b3415087230702105c31b84e107c2104423686f50fc2253431a8721126a217c03d82688e4724bc34386cd06720d6c17786bd0b8e1d1437a87e10c6a1c8c39089a68e571cac52e82d305b610541be84e10402116c33d855d09351cae1ad872b00f604ec09a809b12691cae2a38a0106b60bbc03d82b70306253449a42b7851e06dc09a80030cb20bcc472881284d310a40ea414787ea24bc34280c704ca1a0c4428a150a8e0adc046813b008e04dc1c08415083a1964024841711aa13841f082ef08b611b413487570d0a1a1c15081470dea18d2134ca5d0ada157428b82690cf50ade13283f50d0a1a1c063872f0a8e1a0c4428a01142a062c15b81c50036060c0a38a5d141615742b187fd0856063427484e509321a9c1778131026e0e0439642b7942a1d5c4978685018e221414781b7026204dc00183810cb2105c46d84e107c223a4148841105ea1b7c37787b502e21e3a0a3c6850d0e221450a892f146e1b341508147056e0e0410184e1024e17b4208885f02a610a422881d5058601ec4a68934856f285449788850d9a04bc19c835b0cb20bbc15b86bd1026241c21482910bda219a0c5c6850d0e151c50a8757110a28dc11e872b0532062c0c1841313fa1bac104806f09b11cae0638885051e1cac1a78137058a0e0432c882b85de23521b2c0a301620d923f6c13b0fd91cae063828f036e0d3c09b80030702196450387bb0e8910964db84e084cb1d5c33b8685018e148c282850f0a421a0c4428a37125e10940f687d105861f7450a872b05aa07b4046813b0f2e0994133813508da118c15888ef081e1e4c1f082010dea126a395c2e50e560d1c26a852511de021c0408a1d00d209fc08a81b70dee042a395c6831402109416a82d303da031c291850f0a4216342c882e50e560b944428a15125e1d5c34286870a46141451b82a110560e0447783e1141e1bd43c98635105e000c101482b8d0e1a14150875706b620ac177894d0b8e061c44d472b94ba282c0db872b082a04a431080810ada126c03d820114191cae5058a0105a60ce452e828f0e5604d4310827f0935283634e81b29417283452e482b8eae1a1434382a114260d6c0518687018e0bbc03d85c703661d140e686f50fc21a743c9882b03b1109649786850d0e031c29185050a1e16342c88683110a1cbc50b8425068e13344778131143a282c51144258d0616442c6850f0a0a148c06386870d0a285c3668a010d0a031c33b85230a0a143c2c68591141629745068a5d142a24bc3ab850f110a0a3c0db8131026e000c1c0841511de196446d83e111aa0a4417786df03aa12743f180310c4227442124a23851e1ff452e4a1d814602c41ae4a17942a24bc3ab8885146e023409d8047026e0e0420a88ef0cb201241f088d505de283c52e849d0c42118c134c2b904d1283e150814703b21f82506c18d094e126a397c7570bee1cba212c2b90849282e3428687146e0a840a38a0b0306104c03680630411282e4978685018e221414781b70262282c09b469785321a5a505c003070223bc32c83e1140f1a1434388850542284415e82bb0b7a0a44378c6f10c69280605180b103a927fe389837c926b1b1c4f9837c819b07340e581b3019a24d24f9c1cb03651a5e0c1841287eb0d042ca843b07ea0a4c1be43f58a8e10ec2ca834106fa138436381cb09d213940628683083226ec34b83f50f9201ec051830b03660c3c12183230a7207cc2ae8563113d27b610f8225036d27a627484e508da1fc420949e78a662c5429849e595ce1f424f1cce30439250e2eb8959128527863d4832f105d277e0a5823317da19ac5ec483d94c228dc41e49dd97b220524eccdaf0ba9)))) (q (q (ReplayFast.packedGroup 6 0x1ed415a8061006e146c0db882f0422023416c81bb021507ee72c84eb1bbe35e46778bed029616e40f38bd90286289c65e86b71972334c26d88fd0da2002c2e082fb1b1a36642e5823d109a22bc35a85d50bae1e9c6c08d9519861d6473e8a3903f615b450d8e5909d6377c6bc8cef17da052c2dc81e717b2050c5138cbd0d6e32e466984db11fa1b4400585c105f636346cc85cb109a22bc35a85d50bae1e9c24f8a17051e04dc0f681fd0fa218dc63a8c8705861f744db8255131507ee73585e50be6085c2da84bd1d0a39d43a585191c0237ac44189591b9226cc1d3857105b2093c65741f59b420cac47b89591bd6380428c874b0bd21ab42f98e5f042e1e0c2da8dfd097a379c7428dd51cea168c7358e6d0b4212542cf82dd0ae21f443ee8cae81bb0b4451080dd14421044267887b0aba03cc52e83f50fba1d0437085e1029e07b4101865f0569037633d8a3905a60ae432c87c711b623a447388e301ba0a0c0ef40dd85de21340ea88af136e1ad46e485d5101e09aa01fc4dd039a317c35b8cb919a6136c47e86d11b32172c01f88530e8a0704342860b1b1a35e451d84eb1bbe151c121823d0a1a06cc661884d00f60c0c45781d51b92360435a834b1b2a220c2eb8deb1c021464136848b0c7239643fe874b0d5a397c3c18dfd1bce374c47b89b31b461dd44708571195e1f7442b816c807f0b44510869303aa00fc06388530e8a07041c08a210d262fb40a585b903ce2f640a18a27197a317c35b8cb919a6136c47e86d10016170417d8d8d1b32172c342860b082a21ec2758ddf0a8e0c7c2ae8567109a0f8c4578d810d6a36542ea85d701ba196408b81990f8e236c47487cf0cb20c7c2758ddf060637244418deb1c02146413688470d0a182c3a2887b08ca26f424c81fb033620ec117878f05be25bc182876f03e9211e72c87fd0e961ab42f48e5f0be61e0c10b8dfd0b6a379c25e8dd31d0a23dc73a87a10c52238473682b902221e5a3e7c1b3010e02143e788e9125e11944da89bd0dc612640cd818d045e1e2c0db896f0f6a1fec3fa80030a9a154c31f81b88f9f1ff40db837100621f3c53540dd818e13ac6ef8665147206cc2d4830311ee37244ac8dd31bd6379c7008dfd0a321e0c13683490d5a17a472f85f31cb2085c4de8336807f00fc08b803b051100fe5f6814b0b72079c5138cbd1972334c26d88fd0da2002c2e082fb1b1a36642e580c709d6377c33281b3060637241a585d7108e157c1ab8a39027a0a3c06d80dd0846060c468403b94ba031c6bc84eb1bbe21344de88af0d6a17542eb88471b920ea4181810503660844018803b010a06dc01f8183096a037c2b7484794ba36342758ddf109a26f44578e591b021ad43d38d9511060a6c24547cf8572042a31fc733042918e623289bd0ad9122e2758ddf14ba39ac4de8e590e961ab473a8e5f0be21e0c2f98dfd042e379c2da8dd3097a122c47b43ed8c720b4c10083ec8c7304dc09f828f02aa211a1f6c621093d09ae2ca8cef1c1228ec2758ddf198621341f188af0d62167c2b88caf0fba108437085e1056a154c3fd83ec83770ae433d418581c203cc0dd40438876151c0a386cd10f624bc02187e50bde09ac03f839b0c720dfc49a84e10e26090c208816d08a214d442f8153144210a414881b912ae0612135c5ef0fca24bc43d843b0a8e051c366852f04861384208837f126a217c389807b060605b451e81d4808721ec6bc868317da052c21d8c5f02d613ac2a3814717b2050c35b826b00fe0e6c021807f08320d941858a2910ce0d6a021ca0106160c3c186832307220e3c00680130486010c01e85350f9e38246778bed029616e40f38cbd1972334c26d88fd0da2002c2e082fb08763adc20e84151d1a1384274845b09ca11bc73e8e59147218fc44b884d1cd626823e7c35b025e04d40f982db05a605042ae867b0f9d09ae6bc868319de2fb40a585b903ce10ec62f816b197a2f640a186b71972334c26d88fd0da2002c2e082fb0a8e051c75b81e110a214bc5108cc3109a090c4578d81100228b451f887b1b1a365470484eb1bbe366c2e585d50bae24bc1c0841d082a105c746837f126a1384389807b06061044274846f03aa372472c88830f4e09ac6f58e010a321d2c2ef8e5f0f0637f46f38dd311ee26cc6d187750ae221e46578a2f040528fe1ad807b126928f631c842894731a9c53582d3026d28be3ee816c945b106449a807b06b528ae2568a2a912f111444b4a2b8966227a514c445071a24d2513c16b18bd1df63be836f113d289629f892905a1288e746863a942f15740c684b3093d28363fa87d093a33a3425e49bd92aa1a141f08250936f1b341d48093123d17ee0c6849a85c71634563859111de21a443082e30efa08441b7889f0a7e15741688241048617ec0d949b39af223dc4bb85a91379269e1f8845092731e343c78af8925315741288a5c8d270bbc03d87c703661964332c2430101094643d895504a111d616187b50c6e041c332828f10be15940e2869308e9247e0838665051e24a442f48e5880a0c44205489b8d0e1a144d9487790f6031448c890f0c92237c3e382910cb2071448f486783e60c34190469b86a2368434d40b1814602c40ea404d811a0132402c2ef06b51e8e12082430a491cae14885ed10bd15ee17781d487eb151c23684128757) (q (ReplayFast.packedGroup 6 0x21ec35e86cd125e18cc3408d790a8e12442478e6d05ba06740e287fd136a1b920cec2b70f8a21ec35e8bed029616e40f38cbd1986334432888fd0da2002c2e082fb1b32172c6d785d50d0a1a1c27585470d9a0adc0db87b90e821d4c0018caf10220e540dc8cb7199a338c4578d811b2a23dc3ed8473136a25d420987a90f1a059c2a940df94ba07cc4de8321064e0c9418681a50aea0c2c2b783a901be060c14781b7033a1bdc0824189944221ec2a3843b0366070433c8635105205f43a28a5d033606244d4828f01be04c409a856f03da19642bb86a30152115c05241fd85a20e6c185830d07220e3c01e8135051e060c50589bd08fa07de032806f041907d62a383750efa06dc0708929030611f20c2c68319de050c5ec803b068221ec1a3892f082e0e0450e87a300fa151c21d8bed028e3adc366852f075614d4185830f061a0c8c25a8391071e06fc01e812d026a0b5416d82d30276050409e828f1af21b6c0a585b903ce289c65e8cc319a2339c47e86d10016170417d834110f636346cc85cb144237241a3892f082e0e0470487a309d6377c2a3843b1d1a07d40c181c5125e21ec1a3834d030a104433d886902a203cc437860f0825061626f820103f206142b7842b0ffa12644da89a912aa185c43041f59b420d740f9849104ae36044578c5f0d6e1eca01dc03b0ced07460cd81de837712842518a3880ff1f7437f40439cfa39fc24384c3147100fe1a486ad0bd2397c2f98e59042e094419b403b8086165443d854708761a0c500803b00fe0e6c285830b061e0c34191837b07220e3c060803d03ea1a0c021803b0b2a21ec1cd807f14020c2c1868391071e00f428580c117da052c5ec8143144e33bc2c685910a8e1b3420a8c5f0d6e00fc457884d12f60b541ab895f027e04f414784fb11d629ac21181d0807f13ac6ef803b073637246bc804319de1a0c5f6814b0b72079c5ec8143144e32f42ca887b125e23bc21d850b0a3e01fc500830b061a0e441c780c1007a10540df872307c60e04746803f081e317c35b8cb919a6136c47e86d10016170417d8d8d1b32172c1a585d70e1e0c44205858d080a28ec043830f064638242c88547028e3adc6c086b51b2a220c6f58e010a3209b40dd84eb1bbe16a447b8dd31bce37f43c183490d5a397c72c8465137a18e452e849b06a207dc18a41bb9472044c0dd841506a20fb424541bb86560bbc0f983a10c421d3c15580dd051e00a409b82c3037507d61ad8339026a0bbc0f98141027a0a3c0e28a0b14361af4214837709ca1ff44de41d189820b620ddc1ed0bc100fe6e4859510f63634677868317da052c2dc81e700162f640a18a27197a170417d8e090b1a16442758ddf0a8e051c75b86cd099e104422d84e508de317c4248a391cb21adc0e88cb919a6136c47e86d11b32172c1a585d70f4e00fc14e89e90e9e257a01fc70f1b92165443d8cef1c1228ec2758ddf1986213445786b10b3e15c465787dd12be178447181ed04d500ee21d81f509ba10ec0fa81470a8e3adc34180431476165443d803f03760b44510835b00f60ce45008d8d19de2fb40a585b903ce002c5ec8143144e32f42e08d7905f624bc2c884eb039a072c0d98c5f0e163a344a586b70d26330c4268cb919a222bc26d8d8111fa36543688d991002172c2ea803b06b601ec0e58e8d0e1610ec2a382d106721654704858d14761644366855d09221df47368da311ee1f6c4da82e3120d00ee0f983250aea15bc070890714ba3824128803b08fa060c14741f58876051c2a38eb70d06010c51d803f03760b441ad82ef067228042c68591099e104427280c703ea0d3c2af86a683eb2884497887b0d9a1af40fa821103f615740798a5d07ea1f743a0883703da1f44306870f0d0a10a41f0886883eb1b34430885f07c61df4214855d01e6071452e83f503ea09a20fdc89f0d4e034c08241f583da18320ddc35b00f60ce45008d8d19de2fb40a585b903ce002c5ec8143144e32f42e08d7905f61654704858d0b2213ac6ef854708760904121823d0a1a1c2c0d98cc3039a00b434e8cd118be084432886b711fa213436888af1b321ad42e585d50bae137436d892f10f613ac6ef86cd0822116c237885f1d1a39643be87a701ba0b643a783a712be372465788bf0d61037615782ab036d00fe34180430b2a21ec5008d8d19de2fb40a585b903ce002c5ec8143144e32f42e08d7905f624bc704858d147616442a3843b028e3adc1c0841511de214c0638e8d0e8a070401f80430b2a24bc341868510f623bc429860b0e8a0e0474680c7082a28046c68cef17da052c2dc81e700162f640a18a27197a17046bc82fb1c1216342c884eb1bbe151c21d81471d6e133c20884e508de317c4248e590d6e32e466984db11fa1b446cc85cb01ba35e40218cef0d062fb40a585b903ce2f640a18a27197a317c35b8cb919a6136c47e86d10016170417d859510f636346cc85cb08de39642c884150b1a1394424845b1cfa133c51d892f0d0a23bc429860b1d1a280470484eb1bbe051c75b8759047a330c42688af1b021ad46ca85d50bae1e9c0fa823d0a1a1d6462f846f09ca116c20884cf0b2a28ec49786830d0a21ec47788530c161d141c08e8d018e1054704858d0b22151c21d81471d6e0d442b687df143607ec32c8129022e0aec3c5878f11d6) (ReplayFast.packedGroup 6 0x10ac0c686d90932338c62f834d115e36846c086b51b2a175463a88f7000e25644e641f185aa07c409780a10a4909f6530874d146e0afa07bc0fb01ed08e6530874d13fa279a026c423009a06da111ca1108c107c611c86788317023405f40f781ee09720c0c1b3089e19e20acca6113f2155203dc03b14c201ec50a81590882060423087c482b31a0c03d871302b20b541648a5d00c2140c01d89ff14c221fc50a838f060a1c2c0c54181947608ba0acc07b0e1200ec4ff8a3b14c221fc20886cd0d7e056449f85ef0cde21840c0860a82b300ec530887f00f627fc51d86bf0eae1c243418a150822031c3e08685125e1c3c366860b030205fc35e87230c9221843198365042205644b5869e81ff29843ab872681df09f4139841281d70bbc3e340a3828e0b22048c223036d01f649e81f080f7028c01d807b147603ac21f844114c22844230875910fe15042ad8667012201f434b86830e160e3c0c540eb814610cc52e40cd91c60a442f689a6814701ec03e803b14c221fc366868305aa028c508892f01d60b5420c8305019a037c19340eb94020e3c097830506b60ce432c80a1028e0bbc07f80df09ba236423688e909f2030c016834f01de03ac072891e81471a0c03d8a3b00fa00ec530887f01461d344fe85331429028e01d833705aa35e41bd803b14c20cdc51d84eb1bbe156c4fc8e591d1a317c0518cef02ed0dee62f837b1d1a298443f892f147613ac6ef88ef0d0e1a14429872305f214c44b18e5919de05da1bdc12f060a028c050846906f50e3e4978a3b14c223bc343868510a60a8417c846084f729843a687468147028c52e82d5025e0c1419c80a1013e051c17581b7141609ec34b417797da052c2dc81e7195e32ec0b58cb719a6136c47e86d10016170417d8d8d1b32172c7048a5d063e39b40a182d51d6a19dc0638bd90fda1adc4bd88af1b021ad46ca85d50bae1e9c2f285f3042e16d425e8e851cea1d2c28c8e011bd6256434d88f702ee129c314433794ba065c16a858f0b26031420c834f04d20c140a0833714150dee0a384dc843f087c53543778f0622f46fe43739b0220046cd88830b9637ac2ea85dd11510cde2b080cd113e088410940b592b21d92051c0b5014605da0f8ca3113ea153203dc07d0076298443f86cd0d0601ec220843314ba28443ff875f0ec20f8437485bc80f724bc01d8a6110fe1b340ce81f109c2116c27284e900f6284419b896512ce1d1219bc7ff0ebe1d8417c83e10dd101ee1be81cb14ba05dc0cb807b093624d438585610ad6028444e41f190aa07c2190c69f0e550c2e53587f10572098a0c7c06b04b905de52e8197093101f6063803b14c221fc341807d066e0d6c1778a150eae28dc29989f9060a156c3ff844102ee25944b3874482ef29740c7841101be05dc0a3418f99de01f4497803b0d060cdc1b28a61142a1d5c43f8a370a6627e41828373067203fc36687ff06b60bbc7468d8d1c121af46bc8bed029616e40f38e590ab6110466184eb1bbe3ad452e8e6d063e0c840c78093011a372415b8a27061618ea155c2ab08250c2e0e287e881ff03fc18543738076298450a887f06b60bbc3ab8a370a6627e4182855b0ffe110406283270822037c0a3817714ba25944b3874482ef0d9419087fd056e0a3c0bb43379af200ec5308a150eae20f465785bf0d062fb40a585b903ce32ec2e08cc319a20e0443f892f083219dc51386510b9232dc6668a370a6627e4342868705ee297418f8e6d1d1a28046c680c71c12105420e807d1cb2156c3ff844109d6377c75a8cef11fa1b446cc85cb066e0ea407f84050b360f3c2ce4337865637241d688ab0d860dcc0ea86590c9e0cdc20887fd051e04dc1bb8106866f0eb452e86cd136e063c15c82c103da188409b833709310dde0f687ea866f0634147432b9b1a18ec1a580d10bae1b6c3d38ce30bca22bc2f986b50ecd01f601d8a61142a1d5c3ff8441033a24bc341887f146e050c03e8cc30076298450a8757107a32bc3418bed029616e40f38cbb19a21ffc220887f146e14cc4fc8c5f02d619442df85c11af217240ce892f1cb213ac6ef8eb50d9a0e0420c841d082a382420b8677018e1a1c3428d8d1402060474684e117b20bdc0da8cef09d2116c27286b71cda058447e8e7d109221342b886d1115e167c6cc8d810ba225dc2d085cb0d6a37244ac85d507520eb43e184751baa153c3ba85a280fb20141b283050d7a0c9c19c84e100fa13a418580c1010e0d94366892f100a063c0f6812d04d219640e287c70406241a0c7c18f0fa20b0c48f430b8752034c472830a864f0d94402887686472484096432186ca07b41348837099e1ff2188c0f100d10c3e001882e861b21d410a430580f60d6a16fc31f1d010b7616a82c8849f2974736831f0ce508be389837e840724bc43d8869082e0e044ab88050d7a10a20fec67b08f906963898626833b10442704189851a0a442be418581ba0b620a3c1cd13e5037e20884dc80fb24d403d835a807719dc063868300760d0443d8347125e105c1c08a1d0f4601f42a3843b028e061426684d503fa00ec0c28e8d068224bc43d8a3b09aa13342c685910d062fb40a58a2719de1b341a38633082e0e0450e8d8d1c121e8c1a2807d0876051c2858a210312004c4a58085010219640fa8da106ba037c51082ef1026))) (q (q (ReplayFast.packedGroup 6 0x16540688eb719de16342c886830a8e10ec6ef80950a16147c6578bed029616e40f38cbb0fca2f640a18a27196e334c26d88fd1af21b442df85c1049636346cc85cb09d60b0c7048aeb1d1a137462f84710d6e1bfc4bd8093115e37246c086b511060d2c6ca85d91bd6380428c826d00a226f204ac54708761a0c21180d108c221ec4978825018e1a1426e8471128e1bfc04a80930bea109c4c0849510f624bc412843b007618d41f981b305c600b41f082110c0e217c2b2816708d1125652e89bc89231784342868703a2181c3a2810f08d911d644289f90e6d11b649783e10c0623bc177835a83a307b40e843a9925e00b4108854f0752272a234c15305211186286887b125e209421d803b018e1a1419089bd0022297426e82e308be0f8426b849a81a3108c2ca8aeb01a219dc23082b90d0607340e58ddf09d633bc5f6814b18be05ac5ec81430d6e25ec457887b195e16e40f38cbb196e334c26d88fd0e5236346cc86b50b7e170412585cb0baa175c49786850bc207b40638e8d1d6e38242c685911af236046ca8469050a10fc6e4841511de1c8c441831d0dc637ac2a78e010eea146447b826d1ba6379c6fe8783069217a42f982170b6a12f47428e75137a39b2234c42301a21a0c234803b039a0c842a3843b05a2288443d892f104a1a1406383f3028e0b8c332890707c21964371860711b6053c2a98167052111a652e89bc88c300ec21d8683039a072c211859515d619dc6ef84eb19de2fb40a58c5f02d62f640a186b712f622bc65785b903ce32ec65b8cd309b623f43948d8d1b321ad42df85c10496172c2ea85d706423a3475b8e090b1a16442a38d791b023654230850b050a37244418deb1c0214641368051137911864de803b0846073406883210a8e10ec1688a210d0621ec49788250d0a031c52e83f3028e0b8c332894d120e0f8432c81870c0e236c0a786ef05210c8628f88f500020fcc3a2895514b90346211868319de2fb40a58c5f02d61f945ec81430d6e25ec4578595195e16e40f38cbb196e334c26d88fd0e5236346cc86b50b7e170412585cb0baa13ac6ef85d71d6e11841618e8d03960734704858d0b22151c21d8aeb1af236046ca80d10a160a146e488831bd6380428c826d00a226f2068c9bd08c2151c21d82d1144221ec49788250586072c01d8a5d07e6051c38581bf0cca2534171865908ce0f84303819b0dde126417783ab0f8e0e04190405194ba39b4505831f0bca17cc10b85b5097a3a1473a83490f0637f46f38dd311ee22e406887cb0c520a3c06e808d00a111860e6803b0a3e23d400083f314ba25543a2442395d6108c442844e88470dfc3418423087600ec0e684390549113e4fc89eb14290a9621d81cd039618446e48caf17da052c2dc81e71976317c0b58cb719a6136c67788fd0cee2f640a186b712f622bc39485bf0b82092c7048d8d1b32172c2708d791b0210ec2758ddf0a8e14d475b84e908e2104c74689bd01e6297412b85630f420ae415287ca887f04b41ad803d012e051a21cc8f500021d1430389550336297419b83190a26125a211c37f04a310ec01d81cd05260cdc48c825114b9030e061802c881f2974505856d09360c5c0cd81b70f2a02342dd440b847a330a1fac88512b50fb61a585d687ab39ac2488e6c879f1b2438543ad91ea18420eeca5d145607721d5c81314420f54168432191d20c821b6c54b10f61a0c497835b063220140638ac7039a051c47a82850f7e0b8c1688659120e1b5a105ccd919b6082c36d82a906da1c1a05accaf1b1a36642e58d791b021ad46ca85d50bae1e9c2f28c5f0be61adc10b85710b6a0e3c05a43a98dc60f8203ec7e700f90e9e297833b11150e761698a5d0276050409e842b0cf6137c2408201030612641cdc317051d0e46142839d10890e3e47b881d1172034436d859e844f35e40f481e70016052c0b58cbd0b820bec2e7834b0bae1e9c75b8a610d6e32e466984db11fa1b446cc8daf110637ac70085190e96177c72f87831bfa379c6e988f71b2a3604457884d121208f444c84b7044e19ea1bdca6106360b221b2c215019a1b7c3998552869b21ec50188e7107d0cde53083f305910cae16a8502864f07b409786c9007a1492075c787058a1e140754305868e24bc20b40cd91ce0332164c8f512810afe50d86bc83570bbc3e4407b8cd62f62029c6f50e9100ee01d807b068e1b340298a61146e1a143438885088210cc52e8a1107b616f423040538d9a00ec03d83470682298451b8885125e105c3438685129213ac6ef867717b208cc2dc81e70016162c5f68a27197a17041c08633143a36340d580c71af238241a28eb503e2330c3ab86bf01fe0bdc0ac8a1519a227f44fa89ef14ba39b472c86511d1a32bc029831f0b9232dc66682c9195e29741a38341110a24bc2c58a15032228741828347068224bc2c581f119862f641198bed0b72289c65b8ccd1af2079c0058cbd0b82334432885c914ba0c7c72c8e6d09d6377c50e8d8d1c121b340f68cef11fa1b446cc85cb065637241d48327051e0afc26687fc864f24bc09a81050136084435d886108221ff2182c131051e1ff42688836859314940e0817d0e8a33bc0bf88fd0da236642e5832b1b9222ac46c8659026a0afc09d813d099a10e215fccef14ba36340a18d790682382409d828f027a) (ReplayFast.packedGroup 6 0x21ec0f682d505a60b6c0fc8cc3190e31d434a857104aa1af41c785a112b2230c6f58dd51c02379c28c8dfd0e961e0c72f84e11cee17c433a8cc30d0e1a142758aeb0cee2f6462f871302862fb401d84e904163a3435684bd1d6e0bf410b88c70806093c15085c70e8a1bd437887e105ae1fa40c3865903d611e409a877b02aa16aa0d6c1cb039a051c0d5c8f50e160212062c547087604c4147818308f201bc032820880fb00ec0288683082a10744978aeb08760734063808110f60e0427084e509d22fb433b8bd918be050c35b8caf029605ac65b8cef12f622bc2dc81e71976334c26d821d0e5236346cc86b51cb238242758ddf0016170412585cb0baa175c3d386871af22124062819f0cb2249c34283e1033a1c4c2a386950f8e236c177837b063601f40a388f5010e252c0d287d10ff61fd41b241a58f6a1bfc3c5845d03361bd424c419f8a8e10ec33281371472051c17f8313051e060c2608478818b21ec6c68d811b2a0e0474684eb1bbe317c6778caf1c12050c16a81f90252330c6438c750cca15c42bf8147071e37541f982ff063625646f68de714ba0d441d08e011bfa368428c8783040e106c6e48eb711562702040c59506fe10ec2ca8683034a02043ee8419139207b40978659121e0a4c2a38695100a1f1a04ac65f056902062ca837f0d06151c20c8595087600ec0e681cb052626ec04a890f0876073443d8595052626ec2a380c50d2a067c0a388f5010219640d587c6812b031416a834f047a04bc07480f1012a0cd20cfc90f0a8e031420c8001067a0bfc18d874514ba0c4c46a86f50cb204b409a81ed01d203c4147879303060ab412e4175924204c20b3c8190f5d043e1af80d181560d6a04ac26f04c5014621d80510e261c44387822f0e1216442c6841108be11ac412892f021e034434180c70d0a1d1404a872307c217dc302800106b621a44e58a5d04220c5c19c80c30efa0dd42ae80dd0e9e18d4171828512bd034621d80510e1e1c4411780d10d061c24238846b0822043c49788250b1a164406386850e8a1c8c1f085f70c0a00041ad833910d2297418b83750efa0b8c06e851f08250346028870f0e2208bc08780958d0a059a028c0510fba02542f080d103a21a140f68687018e2824376843b007620944da892f02ea17dc30284dd14ba053c22f846b075213643a880610d92197c102887b03120a441908285118a0b443b78a210f1d05d63428607021e059e236874481a300ec57580510fba02540e6843b0d0a1a1c06886050396178443d896d0dda24bc140855302f229740a785f712e6031c504854706421fec0758285086e0b440a38a210ace020432c836d07021c8c0b1878f0332187a075c95f0c7e0a32068c05115d61f742f08a090dda20944da8421130a154c0bc8553035a05d40a7892f104a282443d86190522191c0cf89af052a0e8204ac37f0876317c0f481e7001603445f6814b02d632f42e0814300a21f7437684250aa62bac01d81cd0396272433b8cef0d0e1a140bc8bd90d6e32e466984db11fa092c07585f70c0a3a342708eb708be13646bc8ddf0ed2108436884eb0ff622bc12880951b0238243088d9b1b1a37241a685cb0d9e095a075c0510fba1bb421d84250aa62824412898502ea24bc57581cb039a053c01d887b089e062421c861081a301443ee8aeb13c901460b38caf15d603442ca867717b208cc2dc81e719761a0c5f68143144e32dc66984db0b7e170467788fd0496382402889691cfe25d44b9896f12da10ec01d892f01d60b0c4b9896f0a8e10ec01d80c70d0a1ed4343860509ba297422f847109b221ec2fa825d04be1434190856d09361a7418b819b081e20bc56f879281d7031c2f0854d03da074434286870c0a3a3452e8c5f029e153c2a98d79075218d435b81790da20c8443d897b18ea018415a8ddf115e1cfc39a84eb0ff6360410a88e1040a36344008d9507a6173414285d50bae03ac1c286b881d735e475b83ab01d620120b3c05102ce25844b1874482cf034433b868317b201444b48e7f12ea25cc4b7896d02ce377c2758cef195e2f6411985b903ce32ec5f68143144e32dc66984db11fa317c35b897b115e1ca42df85c1049636346cc85cb0d6a17542eb82c3007610ec0e6887b12de25cc2fa89691cfe25b42a38caf0d0a1ed434383210c0a1bfc52e8e6d08ce136466185710b2a1a14063887b1b1a3adc2758ddf1d1a072c0e68cef1c12151c21d8aeb007635e46c08d95071e25646f58e010a3209b42f285f3042e16d425e8e851cea0d243c18dfd1bce374c6e4839106da0b441f987231442051c0b1865b0f15059e06385e1029e153c34286870c0a31d421d81cb0b2a21ec3fd8a5d03da24bc575854d1bbe13ac6778caf046616e40f38cbb17da050c5138cb719a6136c47e8c5f0d6e25ec45787290b7e17041258d8d1b32172c35a85d50bae3adc7468e091af236046ca80eb06da0d6c09883d3062e0a3c0e280cc81d739b443d84eb1bbe32bc1c088ef01d61dd466188f70ae225646f58e010a3209b42f285f3042e16d425e8e851cea0d243c18dfd1bce37542d185a104aa167c338800481a30dfc02880d112c2258c3a240d18d0600ec21d81cd00a20944342868709c21814152845f012b23d452e83370632144c2b64051936a0144575847480a3108c06884910846)) (q (ReplayFast.packedGroup 6 0x30c108808d08f2061c2b280e505de237415a87350a2103964978aeb0d0610ec040838110f601f406f803b09ba1a1449383e110a6182c0288e0919de19dc3438e8d06fe16342728d7901c219640948037018608442a38ddf09d6031c5f68c5f02862f6435b841d082a21240a5816b12f622bc6c685b903ce32bc65d8cb919a6136c10e86d11b3239646c088010016170417d85cb0baa175c3d3869d011a11e40c3854f0f6a0b0c0c181d501da19643f6879701c903b60db836b10be1964076823d01c903b6076850f033d03b675b82d114420a2446d88e311ce229c6e4826a81cb143440182790ad902362a38e0908ba0394657808d08ae1fb402580490a46330c07b8eb70ae20eec4c740e580ca06dc05c80af03a901960378065042500de2a380e5038206cc47a80871296081446d87c711d20bbc0ea81a50fa2074415a878f006e146c2f689e1052207640b840e580220c6c3e3820481c339642758ddf17da052c2dc81e7195e32ec62f816b02862f6435b8cb919a6136c4bd821d0da222bc6c088010016170417d8d8d1b32172c2ea85d70f4e365420e84151092070406385470cca28e402180e51bbe151c72c83f305fe2974735869b0bca25646f58e010a321d2c73a8e85097a1aa475b85230542055407040e583661a740618211031611e40c381830a9e0b0c3da80e50316044c6c68d811b2a13ac6ef841d082a0e042a38e5905aa046466185710b3e0e3c2d089591bd6380428c874b01da3adc287819f142a0bbc46f88eb0e9e06ec3108317030906ee15981ba81db396435686b11cbe37243c180931bfa041c6f383a31baa168c45c862901ba02fa072c13702760a3c07680e50c5223dc4ac8deb1c0214643a581eb1b92374c6f38dfd0f06397c3568eb70a46143c50a8263033e0a741598317037507ae1e183ba8377034c52e418b898203e407a84bf051e062c0db40e192a611e203ec0e100fa1a0c0e687130a8e2bac19c835b018e025c055843f028e23d40f68087007a1f4409a82c30df10386341841d082a072c0e6807d050a37245f6814b0b72079c6578cbb18be05ac65b8cd309b6050c575867717b21adc4bd821d19de22bc394800b0b82092c01d843b09d6377c2a380811c12014472c8d8d1d1a031c6cc85cb0d6a175444185d71bd61e9c70085190e9603842c684cf0a42147c23d8eb704ca1ac43568e5f0f0637f46f38dd3037604a401e8147012e075406d88490b3e15c466187ed121506ee20e8415008606ec2f481ea81c3014472c80811c1210ec34181cd039613ac6ef8cef17da052c62f816b02862bac33b8bd90d6e25ec45785b903ce32bc65d8cb719a6136c10e87291b1a366435a800b0b82092c2e585d50bae1e9c746841d082a01f41428dc909c213942748d79109236046ca81f9007a051c07041f9807610ec34181cd0396020443d8d8d19de2fb40a58c5f02d6050c575867717b21adc4bd88af070213846bc8d811b2a13a420e841509ca21240288e591c1213ac6ef807d050a37242dc81e7195e32ec65b8cd309b608743948d990d6a220c6f58e010a321d2c00585c10496172c2ea85d70f4e24bc493868507c21a1c0638e8d0e26151c51c82071cb233bc0a58c5f02d6050c35b897b115e16e40f38caf197632dc66984db043a1ca46c68d990d6a002c2e0824b0b9617542eb87a7039607341428dc90e26151c21d81ed05aa08040fc87d1190e31d416182550d623adc04c852b0a2a28540a38087128e098c22e82b301a6126a103c1370276038447a815508f2061c0c1828f0c5223dc6e98de71bfa1e0c72f86ad1d6e14540cf8317035a29720f5ce6b114906b615087e0833f1f8c4b3856c82ab117407c841281c313ac6ef86b5110637ac7008519012e02640ea8eb70d62122c2cf82e91349034e37a879280fb038421d803b0a8e014403e84cf08ee061c23d806b1d1a16342c8868317da052c2dc81e7195e32ec62f816b196e334c26d814315d619dc5ec86b712f6087467788af0e52002c2e0824b09d6377c38980811c1239646c68d990b961ad42ea85d70f4e031c19c80b9051e0d6c177843b039a21ec2758ddf0cee2f6462f8cef0a8e050c5f68e5902ea031409a834f058607b410282b7035a1a840008d7901a605543a240e18d0610541c0843b0076151c028807d099e11dc0c3847b00d63a342c6859117da052c2dc81e7195e32ec62f816b196e334c26d814315d619dc5ec86b712f6087467788af0e52002c2e0824b10f613ac6ef87130102382472c892f124e363406386851b320f842e586b50baa175c3d3819f070200ec21d81cd0a8e19640f581170cb2031c20a8381007610ec0e687130a8e0bbc18d81d5040e23d40d680b901b60ae40db862114d6000c52e80e1140e0b42103c1d505fe02e40a381ad010e06dc018810a83d71f1c102419f833e35e40aa419f826e07ac0cf42059442285450d82d114ba0fcc47a41eb89720a3a0aacd8d1b02365465782d505a607e46618621190e31d42b88a5d04aa0e3c3f085a112b2259c4618deb1d6e3754491407d818e1a0c01d843b010201f419c835b0156151c7048051018a36346778bed0296317c0b581430cee2f6435b897b115e35e46c08d9506720d6c05582ef1cb213ac6ef85b903ce32bc65d8cb719a6136c10e87291b321ad400585c10496172c2ea85d70f4e) (ReplayFast.packedGroup 6 0x2421d803b0a8e0104046835b012e1c2c0a3843f007a0b6c0728135137a0a3c52e8a0b0aba142c1ce4041925e0e0449383e2806f2bac00480410876151c01b887b125e0e0449383e28083023419c843b039607343418547125e1d643ab83e30ea60b442978745018e16442c684cf0002206407081f50c6500de3ac85950a5e1d5a004c0c70012222401b80810d06014421d8aeb00760104062870f045e1c242c88501082224bc33b86850f821d141f087231032249c0a88861100a21a41088339011a21bc41b80e5019a0b5432c810505e60e64465895e818b010401b87dd0d062bac06280410876037c4978009111200dc3ee808115d60e04493868510a60f843e8869103821b840f68285029e153c04a885b031103161918175022a0312020c54701b200dc5758685125e002444480810d061c4c3ee89c903da07340e5843f0702249c1f086e11d1a107420a8d8d09d6377c33b8bd9050a38240a18bed00a2396421d803b0082044c5758421125e13ac6e487130fba10ec20880d3029e154c2a789fd02f2216c3fd80ea8227138423f858d01d901060f6843f083a10546c681cd0396377c1428bed026e00f40a38097013201040ea40ed897212fc35340d9806e002434187130fba27240f6843f083a014421d803b019a00dc5758685125e002444480810d061c4c3ee89c903da07340e5843f0702249c1f086e1083a10546c684eb1bbe0a1433b814317da014401d8137007a051c04b809903aa01067468dc917b207347048e590876034c27084770b1a096c12c810702161014108803100821032069cc5f19de1c4c20884cf0a9e1dd463a822681a30a3c0db809b026d031609d83e6816b036423b4009818e02d421d80510d06151c0628659001200ec04680d1022a0a3c0c1806508f1034621d80b500a21a0c01b87dd0a8e2bac06286590012037c342892f026205d4068870f0c16030c1f0816681a310ec0288683006e1f742a38aeb016a03141ad82ef0672196401d81ed05aa1f44384820501a1033609f814100860a3a004c547006e2bac21087dd0d06014421d803b0e2627240ba81ed027e050443d835b011a0bbc14781c50306010c23b80090b2212c42088a21019a2362062c03b025e0b6c04680e4816b1a0c2a3803715d6108449787dd0102014421d803b0702105420e887b124e031c342885307c2182c0e086e10fa207b405a8659018a00ec21d8547039a08143fd87f511b608544d885530e660332062c0df029e0254348829111b6081205ac5470876199409b813f00860a3c49d8147036601f606f86908087060c23b8479098219ea01bc0c7006e02d401e804300fa1a0c2a380811c12014421d8aeb00760ce41ad808d012e03140f682db06fe163428f820b01a63a3407640d38e121c6c13287d103660b0c34e8797036d02d602186830a8e014421d803b025e0b6c063808d01c9010e34180371bbe107420a8381111201f45f68cef0a8e0204704814300a210ec575803b01be24bc4938e8d06fe137406386770d0a214c2c685210a16147c2728bd90e46182c75b80430cb2044c34e80c3042202d406982ef062e1f1c52e8a1a81a739642758d79029616e40f38caf1976317c0b58cb719a6136c35b897b043a1b4400585c105f636346cc85cb115e360440085d50bae1e9c0ea80b906d615b442f82bb0ef2229c6e48c7501a502d605a82c30572153c33d80dd03b102d63cb81b7030602d2089c03700762bac21d80510d0602047048cef00fa037c44483811d1a13741bf858d0a16147c272867717b21a14391892f124e214c30585211d6e010c01e81291cb213ac6ef8d7917da052c2dc81e7195e32ec62f816b196e334c26d81430d6e25ec10e86d10016170417d8d8d1b32172c4578d81100217542eb87a71b2a070420e84151092031c14281b31b92025c44186b103aa37ac2cf8e010ae21464661848b0fda07fc175842a81a7095435840b589de11e2021cd7917da052c2dc81e7195e32ec62f816b196e334c26d81430d6e25ec10e86d1115e070400585c105f6107420a8849018e13ac6ef85471cb228e4021815508f2061c0c181131b920a141cb80c305b2084414e82b30a9e330c3da80b51cda286c06941139cb22fb40a585b903ce002c65d85c105f636346cc85cb1b0220042ea85d70f4e1ac41b9859f1cd615c46618357073607fa01bc037018d03860d581b2806f10ec01b807d09b900de01d843b00a21a0c2a3803701c2164404680e50b1a0ce4105835b010238245758e8d01db35e46778bed029616e40f38caf1976317c0b58cb719a6136c47e86d10016170417d8d8d1b32172c32c82ef0286396427580c51bbe07b416a8cc30cee33345ec8ce30d6e22bc2b88d810d6a167c2ea89770bae25643d38deb1c0214643a580d11436285452e8e6d1d6e228a068c87b11b21f1c35e81690522241c06840e5825e04d41698141027a0a3c0c1847708f2062c33d40e180fa0dfa068c4290c8902360688338806f24bc03e843b01be1a0c5f6814b0b72079c0058caf197617046778547010238240a180511cb22bac01d8381082a10746ef84eb10f6249c6c680c70cee1a143438e8d06fe137442983e117b2317c2c684e51af2182c35b816b10920bec65c897b19a6136c10e88af0da236046cc88010b9617542eb87a701c2196409480370d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x334c26d88fd0da216fc2e085c91b1a36642e58e591bbe330c5308547067e0d1447a8eb706823824028835d014e00f42978c5f099a1adc23d897b0ae212a473f80d8814f0cfc29280a502fa029c23c8325019905c609a813d02760a3c450862900a218ec1ae8dc9015e076c0b5847882cf056404380411cd600246bc8caf06821a0c5f6814b0b72079c65d867702862f645138cb719a6136c67788fd0da216fc2e085c910f636346cc85cb060a0e040f889bd1cb2286c2758ddf19863adc0638e09068e2bac63a884b12f615c40b8883310720afc74680d91cfa39fc2548987008e04ec0f6816682e30d043418cef1d6e1a140638e090c1605d409e813b11423a3406c416b82fa1492066c0af03e5010601d8009068a0d04343868314c221ec182838103e226f42a3833f11ea031c49783470c6a025c29280cd0f8a1a240388040819b286c0048341137a0c141c086830d0a031c497834715d600ec06687c102d6182a066c683018e05d43e8813d02760c9c24684cd0a5d021e01d800906821a0c530887b1b1a0c141c0815903e226f472c8a1b129213ac6ef8cc30a8e33bc75b8bed029616e451381e7018e24bc1a38aeb0fce1f643dc87b5019a1ed43dc82c300120d04341803b068a298443d8305070205640f88a1b129225144de8547067e23d4063892f068e18d404b8525010e251c133818702e21ed43dc8af114361a0c06387e10dea26444c689890f161e4c15f86590f5a04d4283813d02a226c42c2873b13c105c60b58744819b39ac06687d90fce0b0c50d8cc3067e0d1447a8d79068238240e086f50a4a1e2c3c980870cb2193c13387bf0f5a0ac43d48dc90d9e1f5451140cd8e8a20cc40c8e8d0c6605c432c812d026a05dc16d8023019905de16183410d0633bc19f834511ea2fb40a585b9144e079c0638d791c1204d409e813b114218a431d8dc90126076c422852482e31a0446c830d05e505ae40c88390c66264c0a88167938a1e2a0acc009068200ec1a286870d0619dc530887b060a0e046bc8caf17da052c2dc81e71976050c5ec8a27196e334c26d8cef11fa1b4419f88f51d6e16fc2e085c9018e24bc704834715d629747368ddf09d601946618d8d1b32172c2a386350a4a317c35b897b0ae222bc6c08d95071e056416182b90582059c3e28689103218cc0388a0b094e060c2ae856309021e842668e8d0c22265a0b3c009068219dc57580c70d060d14530887b060a0e0452e8e6d09d633bc657833f00ca330c5ec8bed028623d42a38c5f0d6e15c40a585b9144e25ec4578d8d1af236046ca838f02b20b0416181e7197632dc66984db11fa1b442df85c10b9236642e586b50baa377c704834718ea059c27589591bd638042eb851904da0c7c75b86830cee050c5ec8bed195e24bc6bc8e8d0fb600fc4da89cb0f061c546fe8c891bce09546ea85a11185059e3e880d303da0c9c03084d50a5d01c619f834514c223d4497834702a204d404d803d00a20b44297835d099a120c23d89b513960d4c108809b007a01c451082d081a729743e8817503da0a3c04083170aba158c069835c82b335e46578bed029616e40f38cbb02862f645138cb719a6136c5308cef11fa1b442df85c10b9236346cc85cb067e0d1447a85470c6a14940438c5f0d6e25ec45786b50baa0d044978e09068e01a40ac8825136a272c085886882b33a343ed410b8422042c0a8c13b051e014418b835c80cb29740cb834f129e0b5426c85670ec604ec0978065036d044e6578cb7199a1b646718d79029616e40f38cbb19a6136c47e86d10b7e17042e48d8d1b32172c06c85710d6e317a038c05106ba0bbc18b86bd036e0a3c09a80710cb208ac340832d0aa503ae2b382d0810329740238131027a0a3c01bc42b062e15b2004c00914c200dc4fe8aeb010203fa032c0a1028e019204bc183094e11e201bc00914c22bac3428687012e11042198a5d006e0be441985c6812f1a1c342800914c22bac0a8800915d6044c6778a5d018e1a0c07584eb05aa1fb46ef8d79007639640ac80970d0600245758e8d18be05da0acc34f129e013c09f81410856060c505847b0aa215ac33d4151854200dc17c88330b8d044e530888513f203fa075c009012e1a1c530888515d61a143ab82f714ba0c7c73681591cb2330c657868317da052c2dc81e7197619dc0a18bd9144e32dc66984db0b7e17046bc85c91c123ad46ef84eb1b1a3a3462f86b712f615c410e86d11b32172c67780d881cb1b141ca80030c8610ac23d40d99b1a35e44578d810d6a36542ea838f1285034e1b486a6818b13a42c782c1047d025e0048aeb012e11042198a5d019d025e0048a6115d6025c067896712ca1d1204bc68300122984063808115d603fc4fc855b142a297420c803b0f920bbc18b890f11aa196409782db01c90206004887f14c100de53082a10445002600480370e81013e098808d051d00de004875301021a0c01b875915d624bc1f180971112249c063874510320dfc2c8858d0702151c027863306be01443be81830555025e00487590eae151c21d82d1144214bc2c6859107c600dc06f892f0eaa1d4c040868310f61c8c1af80c70e8a000440c85470406218431981c5042201443be80c3055e03840be8412810300dc2ca862680a30dd433e4041903218ca01bcaeb006e0a4c0e586831112) (q (ReplayFast.packedGroup 6 0x1a140e0805903d507d60be870b04d20d7c09a81ed0cb205a448384290c6507ce20b868510a60f8430585690fc2066c231849a83e31a140f5c7450e1a2042028c381142a1d5c52c86cd1122294c290852305ca1c2c0f583470a4a18cc12387bf00a219643408a1d06ba06dc14782ef000604c40f682f283d70e0452c86cd01620d7c0db8375120e18ca0f1c02f0bfd017e02f8067041104b609680c68377294c52a803b14b106ae01d8a58815f15a40cd87e1100602bc24d4017860606ac4ea8017000200545298521158e2964292868b14ba1a143a2860b0fc106ae18180011122148451d85bd13d6284452e852d14b106961818476833f018c106419187fa0ed20c5ca01077202dc05681d4831324dc1da418591221bf20c0c3fd0c41020e04d808282f327ec2fb89ea82ef27ec44886f282e339ac7308e710b563a1c31e40eb81d629820b5ca55065501c6038886b03c5059e65b8cd30ca10116022804b0765056601d8a5282a329740c6820d00de1262020c2330b7231f447c8cb9096e245c020414987ee26ea089c53b1cf9042e050891081cb10f40c040d994be10cc26f40d386e213f2045c00d050a022c2bc4091990e322452a86710121033e32c86ab0259033638585b1058602e444883d0817305d43ab40a794c228443ff40978856188416981490261021e5ec8bed02860952032ce6d11ae2972020c2330b7231f447c823507ba25ec65784bb041e213c2cc403d942a0b1c46c819b05de125a01dc03d0012110421d827c801300f4575803b001229844428238807f1c6438b8860801300ec50d803d0e8213b4004834115d621ec3418bed029616e40f3800b02860d1c33b8bd9144e32f42e089bd1cb21a141828949128a0e044df84210fba35e419f834511ea01040f88cef1cd6330c17d8c7519a2212c67387b311fa22bc368803f00e2019438987c10c1618043c988190cb223340cd895f10521efc2924065868221ec3418305070207c450d8741018e26fc75b84eb1af2382419f8345064605d43e88659027a04ec3c788a103a23a340e584d510e20b2201fca1b0e821a14063887b08421f7449786331032182c3a283230fa21bd432c87f50f3e04443a18a6d080e26c430d403b807a2bac01f888513fa03fc004833f06822bac1a3803f018e00f4442830507021a0c0328a151292251434286870e5e1d3452e84210fba24bc01d86350a8e149404b80870f82182c40c863300e205444e28790810f1a0c0638a5d064605d4069809b027a13a424640718c5a21b40f1403f94ba298418f80091af200f419f8341125e0d1c575887b018e0c141c0858b00ca13b4661867717b208cc2dc81e70016170c0a18bed144e32f46688ce70b923adc7368e09068a00ec47a86350a8e377c677852509d623f463a8d8d0da2212c6cc87b30b9622bc6c086b51b2a17540538ddf09d600246bc803d09da2bac1a083470cee2f6411985b903ce24bc2c5814317da289c65e8cd119ce298467788fd0da2002c2e185c91b1a36642e58c7510961ecc45786b50baa175c6c08d950c6a0cfc1a288f5063e031c18283811d6e382441280870c6601c438a8e8d1912317c2b989d3071e16844ac8deb1c021464136803f0f0637f46f38dd31baa37242d18611050a36842c8858d144a1df2038c009068224bc1a388250c6626d41a98a610c6a149401e8aeb0b16151c19f834511ea1d04063830507021f7401d87cd00e207b419381c500c213541d340a79cb2025c74687db06e623dc6e4862901361efa043c9b5139500f6575803d088210cc52e843b019d00f6004833f068a2bac04383410d0a1a1c01e82a10d0622141828381019e23d43ab885907ea031c1a3803b1072182c3a281c10fc2283c2928187128e11e40ba8073051e02e4057835c810f00f400483410d06221418283810cee0d1c0f887571986297418f8e6d1af232bc2df8bed029616e40f38cbb0b82050c5ec8a27196e334c26d85c90d0e1a14063892f1c122bac01d8ddf09d61cbc4a28949142a363472c8191012e021c52e81f1142a064404b8e591b1a13ac6ef8cc3063e39b41a088851af232bc2df8bed029616e40f38cbb0b82050c5138cb719a6136c2e48e09068e18d4677852511fa1b446cc8c5f0b961adc4bd8571115e360435a8d950baa0e3c2eb89590f4e37ac2f28e010a321d2c73a8e85014e054409a8131013607b4028835d05de0c5c15b40a79cb213ac52e892f1af2368c319881f01ca167c2d085a31baa379c6fe87831cbe093c20f82fd042e231c7468402810f3ad429989f513de3a340438d8d018e35e416187d90a0e1b3c67789b10c76372404988b30c66042c4304087810e05440ba813519de1f0432c88fd18ea05a4368884b11c236642e6897b0ae20362043c6870d0a3a343978e5909d6330c3418bed029616e451381e7125e35e46d1863311663724677863a807b00241a0868300761a1c33b887b060a0e040ac81f1198633bc75b8bed0296050c5ec8a27125e38241a38aeb1bbe13ac4de8e59010e010473581670d1220cc40c82bf0c663a3401e81c5003e1f54089403d9cd6363472c8ddf06821a0c33b81f1198629842a38cef067e0d1447a8eb717da052c5ec85b9144e079c0638d791c1205c45308547067e0d1447a8143007a026c0b58456807b39ac6bc8caf029616e40f38cbb196e) (ReplayFast.packedGroup 6 0x98403a82ef0a4a03f40ea8a6b01b61c120a2c3a50f6104b6396813682430b4c09f872d026d04360138108819b012452986e30e8a07e4304409f8d0e1a14066874480f3024c024818714a6148428285230b1a164456381a514b214940c2875714b2294c01d80930092061c29085050a46043451d8a5311221a0c52c803b012601240c385210a0a143c291858d0b222b1c37081210dc2296401d82d3056a01840ef8077044a01e40cd812d060e06dc04f804b018e04da04fc09f017d048609086850e8a13741f084e5028a01bc0f9877682431b8452c803b00c204b4183819f03be066c030809f036e0f9c090868e833f031c4e3410d84c224140cf80c70d1e00b40c580fb036e1154194409f8cb2027c0868a150ed61e3a096c3b3076204b449b88ef0e01061652c803b030e06cc000830308ee11e41d983b109ca03d40658a6b00ea1b843a241778e1620da078cdff0f0502be161809304bd0126049804880df11e41dc83b101ea080a024c06f099a133c34280c71476294c44880f10e9a1a0c2918505002e01fc0248a550a42143c2c68591158e29640048177015e1d141f0814506b620dc19c82ef05a6161c36681f508f203d4244414587a20ec4366845b0e0a161a057c70f0ad207442f0406f818e294c078874d0d06148c28280170cee01fc0248a55158e11dc23e8307060602bc49b81450e1e15a42f0819b03da0744104814700de00ca0a2ca5514b2148428280af061223fc47d89370a46294c00b867700fe0124563847706060c1c3668685018e03c434388910a1e1d142c382ef030a282c0a2874d112214842878523158e297416284970892066c0dd8a53039a0d1416687090a9d06ee0d987bf142a020c32c878f11b606dc3cd8050806700cc0684145851e084408440af8a461414529801700fe012456384770d9a11f434280c7112203c43a6868314aa16342c88a59028a1c3c2b485e1033607b40e8820909aa01bc13480ae828b296434280c70e8a0f842c388ef0c660bbc1ae877d028a20cc52e412d825a012c1f3419f80da018c10640f1818e141400b852300ea19dc2098a5300fe01244488591158e28ec3ab81bb05ca03c407e81fd033e07fc23b839f06061bec0848211005e00c40d987bf142a1cdc32c820109aa1c4c4ab85e10a9e236c3fd87f5137226c40d888ed14d903c600b81bb0a0a148c03a89050826294c03f80490a4216445638205027a050407883bb060e06dc06e867b04c90816291850514a6005c03f86850a420c2405781bb05ca1a0c0638891040a1c3c30583e103ea161c0fc8130840b1a0c06385230a0a294c00b807f0d0a148418480af0eae28ec0ba40f988ee11e41d884e501f2080e1fe8a6a834b133c0d281468403083413f82b483ff1a0c06384cf0cf60ff405e86fb026a04c413f820c833f210c23c847d060e133c0db806d033d07f607e813d0282210c0fe41f58d9a20641dc40af8eae2244529850f158e02ba0ddc7570d0a1a0c06385230a0a294c03f88910a42143c563813b08aa115c1848135015f0e04477885307c2182c2b487e30bc21e043bf882a8093294c00b88910a4214142918a3b015e1c3c0dd813b03ea015c02483090d06031c3428721026906ee00b88910a0a148c51d81ff112228ec1008a15037508063428505002e148c03a82e514a602bc38787110e2626d452a867711221484287858d0b222b1c51d860b07c20004304870b0d0608040fc812902320f4447787230f7e0ed408487d3036603f405e8211005e29ac2ac81b7045a067a100c1eb019907fe13089fb021907e62878523158e07ce1778a5906b614943df827f0e1907ae1e888ef0fa60ad403086fb036d033630482ef00021c2c0988837004607cc52e84ab093902be3ab8017112214142918a3b13ca178406381ed015e04ec0fa8049026d02be2f08a3b018e279433b80171122141428785230b1a164456382e503f207b43428a53136a153c2f382110aa602bc066806d00c60822057c1ed0d0a29543a2863103362554057849b00e606dc0f541f984c228540dd41f584c227ec39b40cd8c120bbc429800103e6297424e84ab021203320f9c81b024a06120f5c22b041106060d9802f03d61ec40c0847c83d700bc26784cd018506ee3a6836682ef0c1c1dc80ad017615b40bb847f099a062a02cc2d50fd9005e0c18a590b2a06ec29080930a0a005c1d8893714a628543ab80590d0622442878ac70d0a03841c0841710a60f8430585690fc21f8c0cd86ef14ba126c36180510cfd038605980b7015a0d72059c8910a1e2b1c147803d818e28543ab81350cb2012c0db800302620d3c13f81ed0f1605a41ef8813007a1c3437a874480a3000c1ef40178eae016433b80930d062244529850f158e28ec36680b3073e0a3c00b8b050d0e031c34288fb085a01440f687d10e1e182c40884630e090146059828f073e031c0848a15026e196402588d5036e0bbc0198031056a13540ea4017802e01440be870a80a30164059828f0b2a1d5c0498683002e22442878ac70d0a0144529885307c2182c2b487e10336118c24d405191de105c09a804b00a1016604986830376005c4488a530a4214142878595158e0ee41da89370eae07cc50a87570a42024c28283b5126e29641dc86cd14a6143c563838100a2070c09d809d03ea0d1c1a280e10d0e))) (q (q (ReplayFast.packedGroup 6 0x1e0c1368064847712ac25684b30d4d08e6317837c845f07b410440a7814e2972116c43309ed089e5788558844729540e68180842b374c1b188f68427297c292837c841f08f4209420b8cc21a94048420792a21a9a102c52700060332101c75b0091080615080a681ff156c2a280fe83ff0c1c0eb83ae82c328440b08af70a8507f63c181f9933637fa0fac595068207720f9ca530c16153a0f8ca5f068a1b1a0f5c03b14a507761c181488393250453041bb83ce07a462f41ad94ba287c2b740a381462952020c20f095e010208ec11d035905460a88a54802312bc008415982b2297a0d2c61314a5067e1c78a5883230b245304185926a297a091c12307b5060616e8a548117090c045404992ba0122057c7dd015d055622c815482ef113431a417390fa20e204fc389013d020e0608082819f07b406741718476252a0b1c11f0b8d03360668df282c31eac5304145803a006404841218046007c04841199cb22472081c211020504560a383b6821b071429340f99422237a070ca5d0ada2a9c24c40db8e7a1142066cdf508861892065ca5906821f22059c13b0b5d02c65308a37112203fc58986be813f022412340978c5a1d04300408d8996380a040c52507ad01fe09b81310cb20e0450a889111a901be03082b50b2e06da02ac8ed11e229b2024c81b0dd100260048a54806f297401b81b6807f13340ea4011808222ba004ca53158e004452d800914b100f6043859f0d8a024200bc8c702e216b416f8402802300440df88910a42143c2918ac70d0e031c0ed80830112285412386590eae005c01f838111aa066446d82ef14b2105401e8ac70b2a294c448810d0a42141428785230b1a16440ae805700de01240ec816f00a20ab40dc83090766000c20b81b7068e02c201ec78f033600f402a81b480df0a8452e86210939015e15c82a904c501460eb81d902de0144417403f802e00442908089048e148c06381db0cb2015c0cd827f05ae1ed43e08683018e294c29085050a4628ec52c803b017200fc02f871e807f0a3c070803e80af005c00885210112091c29180c703b619643418a530a0a2b1c02b803d070a0b5c0f681df099e1354132804e80af148c00880c703b6196450a8687037e22442878ac7036a0154291801114b2294c01d8907002e148404480c701061a0c34381bf0a0a143c2c68591158e06d4386860900ae0a8452e87630936282c0598191012d015e29085050a1e148c2c68591158e01240f8818703b21b3403a80f8807f28741d9403d82c6057c02440178022148404482470eae148c06381db0cb2285404186830d0e06fc4488a530a0a143c2c68591158e28ec3ee82a302f200f451d86870a46004450a85210112091c44881bf018e076c32c80830d06294c287858d0b222b1c0c38017054200fc0a08115022e07740408a58807f1a1c1508a5d0eae19dc34180c7007e1e3c12c819b02c6041c24d83e107fa0f4404b403d80ae1a1c3ab8659054201bc1c088d5007a0bbc3f7878e80df1a1c150875702f2196434180c700de29740a0813d03ba1b2a037c03f0f2207b4098405780921cdc2e986e10ed627c41f081b50f221e3c3e087f5033601541c08295039202e40f8813f0d9a01ba02ac2bd11aa0bbc24b403f8d0e0a8415187dd0d06031c01e838111f6241c4a480710172182c0bd8632807b297446a819905de187c3fc849c80230044172813b0d0e031c3418685007a05f43a681cb1122148c5638173089210c452e819b09920a844e180490ed61e4c3c781ed0cb204da01ec1c107c20b9404788910a421414291817d08ae115409a830911dd00465298ac7021a2b1c2c8858d0a1e1414290889100ae0044024803f01261a0c02a8a590a4a062c34380c70d0a0a8426e8a0b051e00f403f813104fe04d203fc3b908b6126a03cc3030089015626784d5028e0c0c1d983b108fe032c07a833901b6227c063403f92c625843a24011813e01540c3805714a6148428285230b1a16445638079034a276c049803f0022061201fc68314b21494046818700fe05dc0b081ed0f9a23ec483874502f600fa02ac18700ae224429085050a1e16542c68591158e1a1c33b80c70d061a1404f807913ae0584150874507c200040bf84170242024c52e83090fa6060405e8055009604d205eca5d036e10ac2fd409f8d0a1a0c343805714a6143c2c68591158e1b8c2fb80cd0e8a00040a3809e80af294c5638057021a296c0a28ac714a6043434286870a420a8452e811903661a1434382a114ba015c0b1816113ae2b1c529810d14b61c3c3af8677018e1484282850f0a4616440e682dd14b2149450580df0d1e00b40c5828f036e08442a782c30fba1ed432b8793012616c44ca8107004e0acc1fe80bc828b012437180788233296c181852d14b104360048a58817b19ec26e4057912228ec1c086770d0a1a0c06385210a0a143c2c68591158e1d141f0872300020f444778a5b0366051c0cf89d712c225940bf8a5d028a296c049805705a601dc15a405787a2031c33b83b500ae02f407e81eb0cf6046408684dc828b04840dd818d0a3a02f4310856d015a237c1e582cf036e19ec017814508fd06ee52e849b0c4202f428e419f912228ec3a286850e46296c1f083d114a61484282850f0a4616342c88ac70092024c03c8187076a1bb43048a59017a) (ReplayFast.packedGroup 6 0x7ac0a3830314b501463438745051a0d1c157874480871a1c1a38525024625c2016ca5f0082284406386850d0e2244150805b14aa00b4000883310a61eec3048163028e03e432c8a5b0a8a296452a88910d9a10ec049804314b6024c2a28a55112228dc366843b001210541e886c103fe0fec1e5806f05ba1022021c135025e050409f813d02760b6c02181b701560a540ff402d94b2297c52a805b0d0a1a1c15088910cee28dc366843b0012010450880c70e8a0be40e086eb00a6149404b897f03d6294c52d89ff019204740c386e10e3a11e43e8809303da00b4381818b0bfa105c123818500a204b2064c891001229640e0809701d2149421d8a5313fe06742b28a5903821494004843b14a627fc0ce81eb14b6224436681870dc211e423b80cb01ae13a407c82bb05de15ec32c835b0192107451c815501ea14ac1dc412d8636021a016ca5b0126149404c852b050a051c20985570d3a00b442180fb0d8103a642d885d082d032e5298891114e09fc0658417048e216c05784508197294c366893710ba032c228405b8d0a1a1c15086cd14be2964020805b034203a40b9852514b6151452988911192070444d88cd120e23ec1c086850d0e0a8451b8a5f0876002450880c714aa05ac0e587570c9606c409681ed029a0b9c17987bd033617b426f820d08221cf42ac8187048210c20a6c945129207b43e682f30a0e17b44d8887510c504b60ef883704b20d840cd8479098a0de2074c05b120e23ec1c086850d0e0a843668a5f08762964004804114aa07ac19c8a5314b627fc0ce8545025a000404c874505f20ee437880e8825b061452a40e991e60f7c21485ed10c5035611e869680b70e0434286870542224451b8a5f14b2010450880c701aa0e04342868705421b3452f843b14b2010400088330c12058c52d854501d2149402d8a5f008210ec2a2889114222364004840914b2149432c84e909ca031c52a8135025e0b6c103817d08f103a621d8009030a295206ac74505f20704375852501aa0bbc1ad40d594b2070429288910876002446c837d0cb225fc52c81c10a4a28dc02983810d9a10ec096809901aa29640f58a5481ab0ee452a8339026a04bc3b680d5027e03a2096c14714a903a616d804280b7134402d84768197296c2a282c30fba024c05981ff076200a429585c4812f09fc0f58a5a810f04c41c0812c80a7156c2a4826314b5014614780e90621010652a804114b6294c52c803b14bd01060df8013001a2844063828500820d1c0a682a11122241c04f87570fe6156c028824714b101460ed86590f760aec0cc874511561bd402982d70f1e062c3e0815d0ad205bc04381d8808306fc34382a111221a0c04f87f3018e2844746867704ca16e4513855b1986079c65e8cd10ca201444878e0901961d1441981231166003400982850d9a0ee46bc8603001617042e4804113ee27c447d87570cca1dc43b986590c02044446c80970f820f7c0d289b114a5021e18781b8808339646e58d8d14b2027c661814317b22fb44488a37001a004c14280151bbe32bc33288f5010a317c32c86b711b231d442683c511e6087404883630eba33bc1548041010e0d2c15286af0b42220c6e988c31bd602340fc85a50bba146411b87830e96397c2f48e77002e1dec0f7866903131b6410240cb80a229641c081bf0d0e0a844488683013e1fcc2ad875714be00340098285002a284406386f500a6199447a865905ae1e3c52a81ed0f8204c42b4813d030e0764417894d143a294c01d80e680a306fc34382a11122027c3f9855b0eae297c044800d00260a1400a8a11018e0b7c17788330e8a1bd4029866511ea196415d82d70f1e22ac3e080cb0ad2105c028818885bf22440068013050a284406388d50cb21992029c05314a50a5649b8416812f25244a282950fea025a156c0730825005e72c8e5f0cea12f417e8017042d033e15687930f1e033a16ec2d305b619ea16cc5a70f6d05ce1a38525038205cc0da412594aa08ac52a82d50411048e09282f102450b3e56189130cf50b263e88aea858f104443441f99b96169c0fc42c58126155a075ca610a8e10d411e80ea857f152c15bc2910012111429c42b3910e36342d042b1883a12c2157c0010309091e1238a5f14a600ec52a424794aa296c12185230a5614a42848759068e061411c8001055e284c42a824714b60d1c29185290486061452982af000225543a24247912210dc181831b07721a144838745054203e40ab86f50fc20f2c2c18187048d0abe2958347086e2972155c59f000b05143fb8004844f297418c82c4823f089c2b2402b8056082208dca53023e046c4da85e703e50a966c682a484f7298443f827a85530a046bc86d0854b1ca46cc86b4815729640658341083202ac19c429382ce23f2134c2d504d10a462298ac705a10a364198810821b0434066405580aa37ca144ca5d062e129407042818b9636346cc427f8686077213ecce70816334211ac233046909e652a8197079909be63e88f884d733bc47e42698ed224c2132c14b04662fb43368bd884c7284443f89ea84c33344673420b8fee082a12dca5906320d6a11fc23f14a5096652a819303bd095e180893a840706d41f0820284a337cc1e08df480ab01546fa4225844a29aa123c4a908f105861508160847f17bc2a740658a32)) (q (ReplayFast.packedGroup 6 0x25e34180c70fd902362b182db05610196175897c80ab0eb4530404f809e298444881a8809f294c027804912aa1d12027ca5314be296401d8a5b0446297c63a8a5314b200ec6e58aeb1d1a1f743768c5f03d226d404b8e0919861d040a181db0e1e1a0c5f680d70232018c08d80091d6e33bc02888fd02f219dc5ec86850e8a03a41f0881b134605541a58d8d04ee013c6c68bd917da297c0a18cc318ea294c01d8dcb1d1a26d462f871500aa054c43240559af221946c081af1b2a0a4c6e98ded011a177403281f914a6149c02a8a1902c907e66fe8ddf1bcd013e644804f05d617b43578dd31bda02342ee806503f2377c6f38dfd1af20ba4086417983b61f0208dca530fba1bb408d81db0e1e1d6c52f8a5914ba1c9419f874114a6297c52c803b15d61f74376811b05f21a1450a817883b72bac52987dd0e821f446c68a530fba26d4376814f007a31d404b87f50ff609746ef8a5914a6297c01d8dcb18be1f740ed86ed15d61a0c5f6829103d22f640738119028603a441a816f04ee37ac70084ed0016330c2e1824b02aa0d2c2ec87411d1a046c7048cef0d0a35e46c08d950526374c6f38dfd00ca3adc50a889102f1089e0e683450185088e52e8223044d0be65308a5f14ba11140f88a5b14c2297c52e844502ee0eb2178cc5f14a6049c3fb82eb1119089e0b5809f044d0bae0a18bed19de273a113ca5d0896089c0d942e9854a2232173c127021905be66184ed02dd0b9627284de85c71b3423c42df97da31d44cf42d9939e25da16bc14317da069a0f7c1ef0b3d025e5198096859f19ec240429d8cc21fdc14e42c58fae283215dccdb0f523362157c023004207fa093c12702561fa2099c13302721fa2152c019003607fa0d4ca6113f61d3451b85310352258c3a2429d865e024214dc8d319de268a02ac5270e62015204bc933012d09f608c827d04d50a664698c7509cd0a563a0864f0f3a0742149c8f70566209c45c820b139d0a465ec80e7028603a467789a2851b234c63a84e682930d040a442818566374a13dca1b0c19010613d8dcb06963ad413d804104ff372c4ce421d8e16034201bca0b006d03ae075821c84bb09742934277898e0582132cdf3079237d212ccd8104b108966f98df5021a0f241e0822484c7234c492425d8e66015212cc14d03d5091e373803c83b7294c37681da848309dc03d423f926e0fdc49341618d66058211bc29f100d081e10387828467158c2ae8a6a814f110421980a6845f1ff4404422d8126190210ec063195e059a0c9c1930892117424d41b18362296a06cc41101b1083e6c184d2840f0b640fc42018aba14fc15b418f80e6063a0e7c1cf14a907fe3148a5883df082c43941eb82c236346ca41e781420a3c060835683a31e440e8893883b7294c4da823e83b31c4c13c40e781ce220463a823481b717b406d41bf924a201c09181bb853e05ca0d8c3f70bf9069e62f80f4834b111c18c8496833f06840d38864833323f4154417d8ace08f415f4173998621ca0b7cccd13c5035e06b888118ea267a0b1c0e918bd01fe2df807e8117002c08c85c100c6022a0b0cdb11105057e6d8895882bb36c42ea41558e520a020a6c7291b35052e3688280825b339410e412399ca22ba08fc1bb197504760f38cba8233079c65e400b83ce002a07cc6b709e903d635b857081d31adc65c40e7846613c206ec2330b71035e0a584f0819f073c4e440cb82c22982064c20114c102be0ff8a5a8103020452f40ab845a297a04bca050bf101ee1488a608093214c447804880b701ec5f6405199de06ec661805113be0794513805a80ff170403f408b91fa079203fc29303c9016e02d88fc80df052c2dc4063998613b4130405b997a33443284053837632bc0058cbb0b810146661800b0b8617042768caf1975013e08f8a52808728ec0f8892a808339642ec87a70536046201ec58914a500b620081068027004c04540178d06297c21d8009008200b452a8a530d0a1a1c150805112aa010452f800914b210ec016804314aa1a1434382a100a21d7c52989ff023a010452f800914b210ec01680c7008629540f58a5b0d0a1a1c15080510ebe28dc2a28a5313fe061c3708017048e02bc16281850fa20264181831b03da039c03f4017818e010452f800914b200b40218a5514a610ec0f58a5b0d0a1a1c15080510dc2016c0c3815f146e22443af854513fe284400b803d14aa294c004843b03d6296c2a28a3713fe14ac02783d10bfa014c1be404f94aa07ac52d8093019e097416187d102ea07b4073805300c100f605781d90fa201b4031822e802f396452f8009008229640168043087629540f58a5b03ba38246ef8dcb17da052c2dc81e7144e32f40a18c750cee2f644258cb9106a294c06386850d0e0a8402886e112f6087467788af054a220c6f58d8d0a8a35e46c08d95195e016c6618571033e374c04685190e96379c00585c10b920aa41a585dd0f4e28dc448875f13fe1bc462f820511c237f43c18e5f1cee17c4027852b031600f42d085a30b4a1dec7468016809f296452a81eb14b6024c0c389ff018e02bc0ec82c500ea1f4416081ed009e107420a83d100de296452a805314021b7415a8a6b0df60372037c477059e1b0202dc187087629640f58a5b0a8a0b541078299053a0a5c027841d082a19ec271847700a7) (ReplayFast.packedGroup 6 0x6dc1838739017602b405b803f08fd022e6e5806f18ea09bc045811900c623f40a5834b198639646ef82c51bce1e9c174851918be0bfc4e781f9111a085c2d281db01e20c4a075ca610876296c51d833b0f4608e2054c7891cbe029617c8675097a076c17e821680470304011880880bb01543a08a5914be298421d8a5b0a8a1f7419d833300ba04f40758a5b0396073c0638175026e107401c80a5028e14940548303086e15dc1dc80e3035903ae0f8837f067e23d202eca5914b6297c19d8a61087601740278a6114be35e452c8a5b0666377c19d805509da1d040328bed00de050c19a8e090fba372c0e78677019e33bc62f8bd90ff6014406b80e904fa268c0aa834b1b1a3a3462f80e91346372c13b8c75198636046ca82931ba6379c17485191cb20b143d388a114c2296c075821b0642074c7358e5f011a124c3c48209019a088406f405d83e20dfc19f88f480ab2fb452c8a5f14c2013c21d83351c121f746e58a5b146628d451d8e8d067607c46bc8ddf1b1a06440018145054a017402a837e8323363452c8a5b14be28ec6ef8a611af210ec0f8833b032229840278a5f14b228ec7468a35146613b45f6806f02860cd470481cf19de317c63a80d704fa03ac5ec8676832301541bf405d89da01bc661800b14c239640e78cef18be091c17d8c7501ae173c4cf827d05360d2c12c8d810bae18ac6ca87a70a3223dc1924055867e077c02e805481d7372c276806f1986002c17d814b0696317c45087dd14b6396407489a304b236041628d950f4e0a4c6e98de705d214641908e5f0f1237cc0868e6b0429036e0378119053220d2040c1db042d019652e80650e2609e40328e8d0e26013c52e831f1cda2fb4037814314c2297c19a8e091b96296c72c8a591af2036c1c48ddf01d6110c0408a3b0cee01446778bd90692058c08c883502de268c0a5825906960d0a040ca6102ee0202075ca5b14c2036c52f8a5914ba05dc16540df844a000c10f40db94c2297c21d8a5914ba296c04a804f14be29646bc8cc317da01bc276800b18ea3a3452e831f1cda050c19a8e091b96396467782fb01b628ec33b8bd90692058c08c80eb02de268c0a582591b020d2c6c68d951bbe086c6e98c5f0525036e530843b03e2064204ac33f0d1901965308a5f14b601941118a5880cb297403282eb14b204ec52d81c314be29841c38389028e22543a0843b0fba0cbc51d80c702ea0b241c081ed04321a1409b82b5050a149432c822701be08443488853012a036c0dc882d032a068c0cf88170b010cbe0a38a610102086416442eb94be298452d8065070e0e240a3874114ba1f7452c82cb04320b22165c3870712051c52e843b050a1c2c04085250a16194c01b42b199de268a032c74114be2974530843b0fba296c0328019003e008452c82b1126e0b2c3668303059207b4364870b01a2051c29281b301be089c108868510c2214c34842cb82761d0452f8a5b14c215143ee80450a5a0b240f683cf026d0ac619780c680cb296c52c806506060ac452f8a5b14c210ec51d833b03e223d2158cdcb009e2fb40378a5b14ba317c06b811901d6330c276800b1af21724032830701220b7c469816f02960d2c746831f1cda0cd47048e5919de19dc4d18bd918ea360412c82eb12ee374c6ef821b858a379c3d382e90679030621581b700c2017c26782ec80cb013c5f6806f14b61f745308a5f14ba1d0462f80d7023203ac66184ed0016151452c8d790b923a3418f8e6d02860cd47048dcb1cb20ee410d80890762377c1fe80c1147633bc33b88fd17b231d40a580e90696268c6c08259058a1e9c2f281f9042e076c25e8e851046146431582b11bea379c1e28dd30122019210dc52d0e822984027843b0a8a051c06382c9043214940d982270d3a084410d40c18182298421d8545067614dc0468039059207b409b813f027a19ec165434d848e000c086434981ae317a1a1c5d706850cbe52d808f02760ca4025832f026d05b6108816c86871e9c315833d8bca146445b433794ba10ac1ae8499031a06dc3b68738842b09646c082c51b2a1e9c2f281f90462076c25e8e851046146431582b11bea379c4798214866b296c530838314be16540a48a58865f07b4164432d94b6023c1e58328843710ac10d432b878a1ce2193c60b0d210c362f5830c86270c4c25e43259ba622d4190ce5905f219d425e81db04620bf617e831b8bd60bfc18f8e6a86273a14188ce5f05f1087e6f98df5019a0f241e0821e86130b146f387a70562179428c825d1046085c7428308861f1794411830d84ba3a141188309897a08b2123ca530a4e046c123424d9bfa0932182cc7d11010c061a485e885ff1d2c2f442f98e9639da174cded1c050b166f585da856337ac701400b8016170a148c00b0b81097675a85f2845b3ad42da41f99d6e17ca0eeceb70b6d076e75b85b4808728dc02141af875a298208ac11514bd06963a082c4814f10ec0534153845a296a06dc0db14a504ae0d28a5c81f303e4074c0e701d10436529810d0bda294c2198df31bea110c08680cd11da10ac095815308a2060c20882ec835304f4043419b833608220bcccc319de31d44e741539be637d429388f107e1013e0278a5e8237149c398825c809f013c08d85950161046e08d8a590076294a08dc04f14b629641a081dd0161)))) (q (q (ReplayFast.packedGroup 6 0x10c52e831f1cda39640a88ddf11aa0d5418486590466050409a405f877e29aa02ac7a71cbe179412784f2809705941088104808f08cc1de8738808706dc19583a08067372c5f6806f0286002c51b8a5f14b2296c0a4867717b20d2408c806302c605bc0288cef134605541a58e09009e1d340538a5d012a224407f831f1cda0a8c3ee8e590d921c2c0198381129204c40238d8d028204fc09e82771bbe00dc19b842b058a0c5c24787a7106e0a3c10481cf00be088408682ed0c5613a428c8233008500ce52d8a5f00161d340538a5d14b20254364803300ba022a019ce6d009e297418f8a5f14b2296c0a48e091cb233bc0a18bed001628dc33b8bd9069231d40b189a31b9601bc08c806302de363413b805102aa0d2c3a680a71bbe0b143d385e511221a1407f8cc305461f746bc8d811b2a00cc1a3885307c2062c4ff819d1d1a317c370809105920a4c4e781f3007a053c3fd8dd30eea046c6f3888d12f21b4c3c485a510462662019cd8d19de050c5f6800b146e297c52c8a5b029219dc5ec834902c6268c52e889101fe35e46c08d950e9a029c04a86c90e16377c6e5806f0232018c0b78277047e105c0198a5f14ba002c52d804f146e29646bc8e6d063e382472c8dcb17da01bc0a1867717b20d2408c806318ea058c0b7805119de268c0aa834b058a1e9c2f2874d19860a8c3ee81cf019e317c3fd82931ba6379c174851910463a1474684bd0b66085c467824f1cbe0d343c44033856a018410980890fa600ca021ce8d061d00e600b80ca805b002c50a829d0529002e341800b05aa025c0168a5b14c2151452f800b05aa00e413a81df050e01ea016ca6114b60e1c01c804f14be2964005809f005a377c16a8bed00de050c19a8e091b9639640c0850300c239ac14285250e1607fc3478c5f1af2033445080d70cee04645ec829101d220d42e48e8d19de23f40a5834b0bae1e9c2f281f9042e076c25e8e8510461464315899d1b1a203201cc04f14b6298452f8a590016027c16a843b0a8a07340e58147050a24ac2928303099e095c05a803914be073c3ee804f14b62984005809f028e0c0c21d8545039a072c49584cf08ee061c01e80b514b20a142928257051e031c1ab81250506090201cc1b7012d00b621d816b0085002e52c806517da01bc0a1804f066a38246e58a5b19861d0450d802d070225144a48d8d15d600e414a800b027619dc0288c7517b20d240b18119106a05bc15882a904ee0d2c03e81ed05a60b6c063827b026a1fa448388fb1bbe19640258e8d03a235e43cc8d811b2a23dc6e980551cfa39fc24383590226130c2f681d31372227c34c807910c501f601683810016011c063407986de071a005c065143629640168aeb00720a546c6874119862fb40378143009e0cd47048dcb06c60a743ae8ddf001607b413d867700a231d45ec85cf1d1a09bc0b1834b1af2036c0b7826904ee360436a80548017377c032804f143629640168aeb00720a543ae829d06c636341c084ed17da01bc661800b0e82050c19a8e091b9604bc32c811118ea09bc08c86771af2018c5ec85c902c6173c0b782b1069609dc6c08d9511ee374c74680559b9639641628de70f4e0ba428c82ff03f2085c0ed84bd1d0a0be472f878901e2149c2d282f0807336341c087411986296452f8bed00de050c530804f066a382452d87dd1b9639640e681cb039e19dc03c8cef00a2317c14280c706462f6463a80d702ea03a408c813d106a05bc15888a1055209dc6bc834b1b0236541498dd31d1a015453085451cb200e46ef807b0676086c26a83d506b501560a385251bbe10dc735821a805b019450d8741066a296c3ee8055011e04ec03e81ed018e0b2433b86870e1e1a141f0875b0e8a105c419802d057a0e8432c83cb04a602fa03ec7dd14c2297c52c874100aa01e409d81c30042007c00c80650876296c05d838700f902ee02a87dd14c2297c52c874100f204ec0e18021003e0064032843b14b6151403e8303008a04dc06340a9865a0e8203ec2b50d0e1f740548893111e1d6c30581c1018e03440d9852500f902a650d87410fba1a140638137010e19644188833022206e430587450e7a1b8401e40798276296c2a281cd0396033c14280c703da04dc03c805c8117008400f8019043a084a02ec1cb0042007c00c821d028d01560328a1b14b2297c5f6806f0286298402783351c12372c52d805507120e1c0a3829506c60a743ae8aeb0cee2f641a4811900c633bc14c88fd13463a346bc82591b0235e463a8cc30286372c62f89cf12fa36346e9808a80ab01943a08a5914be2fb402783351c121f7402a81ed05923a340758d7919de286c30a829d028601bc63a826f0cee2f6414c89a31b02372c08c806311fa09643ae83631b1a365447b8dd30115015602a805d027a051400d8dcb17da01bc0a183350cee2f641a4811900c6058c0b78051056205541a5806514361d04704804f1cb2317c06381791d1a04dc6c18ddf0cb205340f582c502221e9c102862b0a321abc6e98de70151017652f8a6100ba013c21d8a5b0a8a02ec5308a5f00aa0cd402e867717b22fb40a1834918ea058c158804f1af236046e5806f0232018c0b78259114201440aa834b19de330c52c843b1c12296c2a28e59099e317c74680231cd636346ca82931ba6377c10d40bb80c2) (q (ReplayFast.packedGroup 6 0xb12045c15d058902261a582c4810f27642eb407d8566057a03cc55b12fe0b8a038cc5f01f101965308543162614ca031c1a10c650186093852680bf14f42ae82b680bb169c0fe405589960ba2028c273198501063628040809f317c5298d790afe2234090866111c1012e1fc8006808f32bc62f8cc301ea294c1558254808b08a40694043995e317c0738cb714a603e412288070d8a32bc0df88070083193414e403f854a0b9a008ca611476396452f8e8d0b2a00447048622807b36344064039933a058415782a50db6201a019c9e3037604b2016c233057d008e18f87a480430aec0c4401997da050c07c4001800229640ac40119cb20292005c1ed0fa100065298683001600043438891146e1a1401c400194be002c52c801114ba296c13c804f0fba1d340538a5d03b20b5406387ed05121a1c3428001028e079c00c801b0181000652e819700020c640da80e10dc210ac092803c80331d3452e80c7014e0a2416a810b03ce028420e841502b6129c09b856101c204fc1aa880a8023002c0278a5d063e39b452f8bed00de050c51b8dcb1cb233bc02880190022110c01083eb0012382433b8bd90692058c7468119106a05bc4d18155069635e412c85d90f4e179412e8217045a12f474288230a32377c31540218022110c00c800b00a233bc0278a5d063e39b452f8a590e9a029c5f6806f0286372c52d8e59004600640058a5f009e050c5f68a5b1af20082011cd790cee3a340f886270812377c5ec8e090692058c08c883502de268c0a582590696176431587a70a32208c016830c802300640058a3700a231d4677889114b6013c07f8a151986297418f8e6d14be1d345f6806f02861f746e58e591af200441f580091c1219dc5ec834902c63a3408c883502de268c0a582591b020d2c01983eb1c1231d452e831f1cda029c6e58a5b1cb2133c0678c5f03da377c0118309028a0b646e94033852a0a746ef83091ba625dc4e78c5e8023297c52e800b14b6013c51b8a591af200640288c7519de2854661831f1cda1d340538bed00de050c6e58e5900420a5414e826f0232018c47e814b069619dc74681f10c4e10246ef8bd918be382400889cf04b236044bb8dd3061200b629582850a2a064a010ca3700a233bc50a8a5d054601bc3a688910fba07340e581cf0cee033c1428c5f051606945ec87fb0a66377c06b80e91c1227c408c883502de268c74686cf029636040a6834d008100660058a1514ba297c52c874d014e0a8c4488a370fba296c04a803300121ffc0168019003e008409d804b007e07b406387d10d0a1c3c30583e102fe05ec02a8381129223ec09a86330cb2017201fc8910fba1b2438580d1010e1a1429281b302fe0b34193402d80161d3450a8a5f006600247468a3700a231d4677804f14ba0c7c7368a5917da01bc0a187dd1b9639646bc802d14be2974005889114b6013c51b80ff14b235e43a6803300123a34053809500a231d46778cc3063e39b45f6806f02861f746e58e590396073c33b84cf019e317c3858bd903da035c0748023023220d40b789a3028a04f40a582591b02273c05c8ddf069625dc20c8dd3008500b614a802d06c609bc08c806311fa052c1a5803f0cee2f6414689a304b23604022890f1b1a38246ca88f71ba6377c1844045942a00243ff8a370d0a07b43e8860b02f61c3c1f0867717b2031c1b18a5d1122296c7468c7519de330c18f8e6d1b96396411f8045027a011c7048d8d1b2a23dc6e98ddf0611011652e8d79063e39b40a18bed1b96396402283410832240c1ad8633062e240434f40459c12377c1848dd312ee273c62f403f80161d3450a8a5f00121ffc0278a5b014e297452c8095146e1a1c44880ff0fba1b2415a870b007e06a4115817f0d0a182c02281b480bb01c43c8405594b608fc054404b819e07b402e40478682106448182cd0c66012c34f40458dc200f201fc06114ba077c52d8037036e008c2478739016e00fa021ce09061100ce005889114b628dc07f8a1514ba297c151874d0fba00cc0f680c7019e0cc41a380430702252447d8047027604d432c80450f221b3402f4047809e297c52c8a5d0016224452d8a3701fe010c1c080551b961f740198c5f17da052433b8bd919de31d466181431af20d240b189a31b0236346ca82931ba623ec4a4806f0232018c0b782590e9a07b40678331068e029c20484e90d0a1f4430582e51d1a285430a82db018e01440aa834b1c1239b41518e59005a0d8c4e7888d0b4e0ba428c882300ca297418f8e6d1b96296c0c68ddf041a0b142d280df0f4e09340234065851e06dc09a80030cb205a43c881b900e2205c163405f80e218ca02ac739062e02dc1ae40478ef617944c140438fba002c0198a5d14be1d340f680cf06620d1c053840909d20b9416d82d3112228dc52d823f0086023c19483c700bd010e3ee800b0066013c52e8a5914be1d340f680cf06620d1c52d8891146e08fc677814317da052433b8bd9069231d40b189a31af236046e5806f0232018c0b78259014e10242748c5f0d0a1f4430580d905ca3a3450a8615018e0b4c028815506963824661831f1cda39640168363139e25dc6e98d8d111a169c174851910463a1425e8043003604f402582050bb21e2402a404394b603fc01b804314ba296c177817f02a21ffc02381b68087) (ReplayFast.packedGroup 6 0x18c0328024807b35e401e402181ae039c5f68bd90cd9006e6c680991b96025c735808f1bbe35e45298cef1cb23824030801b07da1e9c2f280030142208c28c862b133a00e415781330416019200dc09914b6297c21d801b19de2a1c2a38df31bea110c1c980af01220194010880680cb03fc52f843b0036026452d8389070e317c657807314be10ec00d809914b60e241c38c5f14aa07c40728cc300ca19b2039cbed01ae295430e81f100e501965ec811080c3023c704866302c2018401f80648133297c529803b14a9025e52f843b0036026452f8345012e296c142817714a9026652f8331012e296c1c38389028e295204bca5f14a600ec52a408f811e297a04accaf034e010c33180d901d5023e0478a5b03ea2962047ca550356294a046ce5906220c6c0538002810f377c043408b854e16a43e58a870615018e33188bb1bce1e242f1890d00c617ac06580a90005021e043808f09d609fa042cdcb1bbe022202dc23500b6267a040c8e1040a0dda03fc2bb104101ee50d865480f3372c030407381ca330a018c5e5019e000e00180310129013e0278a5880db059c03f81988007000c078405394aa0004029406794aa0004657811e800708b400181da8013000c004406580060292031c00301f10186001808a806b000c04040318006025a008c003002100ae00181ae8053000c03d401b8006072200bc0030a69004e00182d0801302e4530400394be296452a800314b600ec5294003802e2954001817714b9000e5298a591122295404980610036152c3ab8a1500761a0c0048347068a1e8c19f8525050a1c2c0098677010a1964001834714b207d452a867700261e8c3418891146e024c00d854b070210541e881170252249c00b8109020e1f4c52e82c10572034415f802d0df600ac24282b509a2034a001c06d051e06dc098800303da0b6c00b8a5d040200a401a803106e20b040fd402980e623ec1ae82ef10260bcc34080628013296400b8a5d0012026421b400994aa2964004803b00ca005c52e8445033a1c940638029030a026c009402994aa002400b8a5d088a061452a8a59146e005c52e80c70702224400d854b142a090c1c480130cb2045c46a88db00f219dc06384150126152c04683ff07a200a401a837100cd02360018677018e0ed408387b107be0b0c0b64079831606da039c891142a03a2036ca1d076602dc056835c80cf0ae4016406580ca005c12d8a5c80cb29540048a590036043c14787570d061c2c0988135002e19dc0f68a5d0e4a0b2403382c3028e026c03281b680cf002400b83d714b9019601a833880c3018452e801680c3018452d817d01320e2452a82d50145018652c8a5300762952014c34705de0752005ca590016294c3ab8a6103ea296c01d8a548017002c5108a151436298452e8595088a07841f4838b071a045452a400b922a246c529806714c214cc2a18065088229543428687054200a4005803b14b1002e1f783e507d6164c1ec8a5d0d0619dc062855b1232246c48180c714a6296c0d8809300da0c1c1da800b01560b3427288610422041409e813b0d4e038c05e402994aa031c0148a5514a600ec52c40298052072c0e680728053189c52c400b8ab6072c0e781cd099e00a43fe82c3051e002c09840298ab60fdc04980b3051600a4117806d08220182039ca5b07ee0a2c52c8341020101b636688b30bf901ae331801e80cf294c52c81f514b600ec52a40618126040c430403397da0d2200fccaf003d00961fc8806803f22ec06d80ea8037000452f8a370eae024c00d854b0012031c5298677002e29740c68445011a018416182c10572009428b8033003d009652e8445031a152c095849b00d601cc25984ad047607dc2098699020a009447a4061831e044c24d403380ce01b4209401f841a0824389800a80371d5c3428687019222447368a150eae28dc342868700f23824657868317da01bc08e81430cee2f641a4816705221b64090801f0036071403285430a663964220855b1142060c5298c5f141600ec6ef8815003235e40778dcb00661724661814b01ea24b412c80890f4e179404a80f1045a0284411851900c236343314079803e006c0e289151232243c48180650a8614cc17b84410ab629740c1818d094e08bc24c807908220bbc36181570dc9044e27f851700d100d601880350b61010665789e3008200ca088c0e70c3a22b46578235000231ca086c06b0559037e11480de817310ec0e4408b933a22ec04540a7814202e405340ff80022952045c08b00aa03fa03ec8c100f9042e6c6827680fb35e403e40a58c56146441180a103b603c405285e50f4e1acc04540f984b2198c31588bb0a32379c3c4826d121a0c0407c40ff8f4e14642f2882301f3025c05081db01e308c451d821681d735e405d40e98c6e0bd2030c62b00c202d2070cddf019a22c206fc221036d036e1578133017e07ba06cc8bb017e167a060c0a1014e032c32e40819bce0ba428c826d0f120c044868080800b201c00280c0819f146441180a08197008c72c40c184c608dc0b98122817f0abc15286da816b18ac02a84eb016902ee107828081730c7c735865c810302840528080816b372c45d40a98cba029a045cddf0115029e74389d0814b3a140ee40a19d0a274204fcd830299025e74681f8812b3a3412e408f93b2))) (q (q (ReplayFast.packedGroup 5 0x20200bc005011e03fc0498547003e01a4422828503c603347048ddf002e379c3c48e590cee2f6406e8683006604641488caf02ce317c4ee80190082092c6bc814b1b960fb43d3814317da33bc02182590c561464046401799de1a0c33b80ff012600146bc8845050a078c52f8c5f0a8e01a4133814317da2f64063843b1b9632bc02180bb002e16442c68a5500420a7c6618d8d012900862cf80f519860a5c2178271009a0d5c183814101da19ec23f401781fe010c05d8c5f195e005c02880f50b3e0a7c63a8046803f39640478e090cee2f64341803301fe32bc06e811902ce09ac52a8cef052207946bc814b047a330c30e8c7505ae048c00887a71b9609640a18bed18be011c10780bb00aa146400f808d040e2964010801d01c1008604780ff1af208f46618cef02862f646e58e09004204e46ef8080804332bc105804a803f31d404780ff047a330c67781431b9632bc70481210db2001c103808c803735e405d8dcb00762962008c0111b96042c042401194be00ec52c400599de023c07f8caf18be07a408e80110492336411e8cc304c223f4529868305be2fb406b861d000a31d40a1867717b2011c04f82910496055452a8a5f1cb2382452c8d8d0076230403e8dcb003e0214027805500ba1e9c28c808c8023296467780ff1b1a01ac031868317da00440a1867717b231d46618047004100460a18bed1b1a35e467780ff018e19dc5ec8a5500860164331808f1c1201ac0128a5b1b9636346bc8cef01fe317c00d803d11fa2034030899d00aa146472c8a5f03d232bc08e829105f6052c04387a71bbe379c2a380d50b222a1c15c82c1002237cc6fa825104ca03340eb831d061601e406f8371062a39aa035c0251b9636346bc80ff18be294c6778547195e19dc5ec80c70d06039c00c8815000a01943318cc31176295406a805903fd018607f854701aa009452d8a5f00361644160806080cb32bc30e800500d5018e3418063198600940478e091b96017467780ff18be07a4657811d052235e417d803d11fa052c6c6880d1cb22fb406b861d0072021402a87a70a320232031c0251b96296c6c68a5f0036164407f82c10a8e0354030808f01fe382402e8d7919de317c01e88fd101a07a4657811d05220bec72c85cf133a021c02a87a70a320232030c1ff01160f1c04e403d81fe32bc0f4811d02ce035c0738bed17b219b2012ca5f14a600ec52a40219af232bc44680bf009d006e04780ff0132372c04b8e6b14ba377c6778c5f03d232bc08e82911af20bec52985471c1200840b388fd029600f400d8e7d1cfe04344d689ab098a2384102820b010e267431585191b1a) (ReplayFast.packedGroup 4 0x340108a5b050a294c52f81b30a4a0c0c1f9801714b9003e52f800514aa07040bb874500922972006ca5f14aa003400781cd004a296429280c2804b29640108a5f087603fc52d8093005e009c52a81cd037a294c2a38005004a16342c88029112a147c285803d007e11c4237841300ea0ebc22a80fd006e19ec24480170782255c2bd807a807f297c52a81cd004e10ec26e403d8a3e008452f8a5b01fe024c21d8547000a03ec12f847109b900a60108a5f004a164452a81cd01fe296c0138547000a00a41fe803d14be10ec002846f09b900f61dc803d08e203dc07e867b05ba01dc3a8403d94be10ec26e40298042297c52a81cd004e10ec52d8093000a210426e402594aa297c21d81cd001e0034109402194a6297c52a803b14b1000e1038002802f005c002401f816a00fc315401792aa080a001c90d0bd60304001400980720222002ca5314be001452d8a5900762952002ca59000a297c01d8a54800b19dc5ec80dd0d0600cc08c829101fe32bc0b3814317da297c04980050a8e007c1338c5f13ba0064020824b002e00a46778d7900a2010c0a580f5011e39647048dcb1af2096404287a7011e03fc002809304ce297c2a3802900a203cc004858d0b2235e467780691b96382452c8d8d0f96198c03280550a3202346ef820700fe)) (q (ReplayFast.packedGroup 3 0x29540298d7919de0bec62f8c7500b603fc657806703d20c140b386830cee2f6400c804102962fb40a18043002238240108dcb04b2297c0068a5b001e0a143438685004a05c4023801b00aa146413680171cda297421d8015005616442c680c70cca19646618ddf0486020c0498547000a004c237830708e611940488075003a011436d8007000500760108a5b14be294c00b8a5d1cda023c00280231c1200b412880348027008452d8a5f00be10ec07f85470026288452a8093000a054c1fe80270306119c2388029003a0114016805713da0b4c0cd89388053377c0028023011e38240668034804f01d431082ce804b) (ReplayFast.packedGroup 2 0x29540038687000a1a140018a5d063e0004657868317da01bc08e867717b200cc0b38e6d14be002c7048ddf028639645298d7914b2363401d8dcb19de01c447e806d101a010c01c80090cc61e9c00f80308007000c0644007800602c2002c2e100072964575808f14a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088060000880400008000000000040200040100004201000a0004000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088060000880400008000000000040200040100004201000a0004000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088060000880400008000000000040200040100004201000a0004000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [14, 29, 31, 44, 53, 58, 76, 86, 101, 110, 155, 174, 183, 187, 205, 206, 215, 219, 234] 0x400088060000880400008000000000040200040100004201000a0004000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 7 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 6) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 6 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j16.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
