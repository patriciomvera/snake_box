import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16fed829e)) (leaf 0x1622b45282d)) (.fork (leaf 0xba15422815) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc39857) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xea19431845) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea2e45a895)) (.fork (leaf 0xf61742d853) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1b235464859)) (.fork (leaf 0x11e23445883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d61b43582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10914b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4e899) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x188f0a2ac)) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c631c61883)) (.fork (leaf 0xde19c31827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de3ac678af)) (.fork (leaf 0x17a2744d81d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822e45b839)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x105139) (leaf 0x1d6394718c3)) (.fork (leaf 0x16224446889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12b826))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 61 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x153876)) (leaf 0x17e2bc5588f)) (.fork (leaf 0xb215c29817) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b235462895)) (.fork (leaf 0x1021e43b839) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca1b432845) (leaf 0xced96242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2744d893) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfa1742d855) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13e2444788b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43582d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1141f7)) (.fork (leaf 0x1822844e821) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc21642b819) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee35c63857)) (.fork (leaf 0x2022043f841) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10d1c7)) (.fork (leaf 0xe21a433849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe619c32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ca31452865)) (.fork (leaf 0x16a2744c895) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61cc31833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc568ab) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x176ee62a2)) (leaf 0x1622bc558a7)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1dc33857) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xda1a432825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b22644b889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2dc59837)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a23346288d)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f891) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2b7)) (leaf 0x1e22c457831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1be35c69897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12581a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfe17c2b81f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1a625c49883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021c43786d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x85)) (.fork (leaf 0x1d22a453889) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 56 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15587a)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1ec3985b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1a433863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfa1742a81d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1101df)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be344678c7)) (.fork (leaf 0xe21bc3582f) (leaf 0x12a824))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642a819) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1b235c6a859)) (.fork (leaf 0x18624c41803) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b232462889)) (.fork (leaf 0xe21a432829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1181e9)) (.fork (leaf 0x13e2644b893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d432855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba15429845) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc558a3) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x172ede2a0)) (leaf 0x15a2944682d)) (.fork (leaf 0x1aa1742a815) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e635469853)) (.fork (leaf 0xee1cc33857) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ca19431845) (leaf 0x120810))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d638c6586b)) (.fork (leaf 0x117197) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1722dc598a7)) (.fork (leaf 0xf616c2984b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x13a2444688b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x18c7112ae)) (leaf 0x1822c457891)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1b235c63857)) (.fork (leaf 0x104a07) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1722dc4c839)) (.fork (leaf 0xbe16c2781f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x19e32c4784f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1161a7) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 55 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x154878)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xbe1642b817) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea35462895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x17e2dc5789f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43284d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762dc59893)) (.fork (leaf 0xf21642b819) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x12622c41803) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x19231c62889)) (.fork (leaf 0xf21a433829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e26c4b81f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd619431843) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d439865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x152874)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca1a432845) (leaf 0x121892))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1722844c889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xc21742d855) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da3446684d)) (.fork (leaf 0xe21b435865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1c22844f821) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x2bf)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021fc3783f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a433865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1021842c821) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da39452865)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae15429813) (leaf 0x4f01e)) (.fork (leaf 0x1d22c454889) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x185703604)) (leaf 0x1622bc568a9)) (.fork (leaf 0xee17c2b847) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61cc3585b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023045c8b1)) (.fork (leaf 0xde1a433827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23bc758af)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2d81f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023846c8d1)) (.fork (leaf 0x12223c46889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x109159) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19224444809) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a432829) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c31823) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d42a835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x15222414809)) (.fork (leaf 0x1d62bc5588b) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x150870)) (leaf 0x1622b44682d)) (.fork (leaf 0xea1742a815) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc2b837) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1d432863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2d452895)) (.fork (leaf 0xbe16c2984b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23646a859)) (.fork (leaf 0x15623c45883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1578fe)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc33827) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2844e88d) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1722dc54839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e6394718c3)) (.fork (leaf 0x16228448889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de33c6588f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17def42a6)) (leaf 0x15e29c4782f)) (.fork (leaf 0xbe1642b847) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021e434859) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x122814))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21b43284d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14e29451883) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e62d459893)) (.fork (leaf 0xf21642b849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee35c4b857)) (.fork (leaf 0x2022043e841) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1151c7)) (.fork (leaf 0x1d21c434867) (leaf 0x12689c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1be2844f81f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17e2ec5983b)) (.fork (leaf 0xce19431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62bc568ab) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 58 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1776e72a2)) (leaf 0x1622bc5588f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235469855)) (.fork (leaf 0xfe1dc2b837) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fa2f45689d)) (.fork (leaf 0xea1a432845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1722644a889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x16e2cc4b837)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2744888d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c48821) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2bb)) (leaf 0x10e1b1)) (.fork (leaf 0xc21642b855) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f22e45a899)) (.fork (leaf 0x10aa13) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1a62cc49883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c437831) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x87)) (.fork (leaf 0x1722a452889) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 56 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x184f022aa)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xee15c29817) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1ec3583b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x118a2f)) (.fork (leaf 0xee1bc34867) (leaf 0x123896))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11719b) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d857) (leaf 0x11a804))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x116a2b)) (.fork (leaf 0x19e27c4780f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21bc3382f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0x1b21642a849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13224444809) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d234464889)) (.fork (leaf 0xf21a432829) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xd619c31823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5588b) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 60 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x173ee02a0)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa15422815) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1822f45689d)) (.fork (leaf 0xea1b434865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1422644b889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1151d9)) (.fork (leaf 0x15a2744688b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x128820))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f899) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2b3)) (leaf 0x1e22c457891)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021f43a86d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023c4768b1)) (.fork (leaf 0x17a2744a88d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1be17c2d81f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e63ac71863)) (.fork (leaf 0x12e25449883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de33c6388f)) (.fork (leaf 0x10a16f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x1622a453889) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 55 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1816fb2a8)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1ae1642b847) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1aa3144a855)) (.fork (leaf 0xfa1ec3585b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1742a84d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1942682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b819) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18622c41803) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e638c69873)) (.fork (leaf 0x1be27c4d81f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe619431843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc32835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 59 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a6ed2a4)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x102131) (leaf 0x1ba3646a895)) (.fork (leaf 0x106a0b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d436865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ee2dc53897)) (.fork (leaf 0xc21742d81d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3746689d)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3346284d)) (.fork (leaf 0xda1ac3284d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1422744c821) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21642b855) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x17a2ec598ab)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2744a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x6a054)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 57 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1568fc)) (leaf 0x1622bc56891)) (.fork (leaf 0x1ae17c2b847) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x18e31461883)) (.fork (leaf 0xee1bc33863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13a26c4681d) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc217c2b81f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16224447889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc35867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2e45a835)) (.fork (leaf 0xf617c2e85b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1c23646a859)) (.fork (leaf 0x19226444809) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61b435863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xda19431845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1a233448851)) (.fork (leaf 0x1ea1d432855) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1706d929e)) (leaf 0x17a2c45682d)) (.fork (leaf 0x1aa1742a845) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc33857) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17a2ec5689d)) (.fork (leaf 0xea19431825) (leaf 0xc758730c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea2e45a835)) (.fork (leaf 0xf61742d84b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23646a899)) (.fork (leaf 0x13623c45883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4e891) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15787e)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ae17c2b817) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1be3646b857)) (.fork (leaf 0x1f61ec3583b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a632c61883)) (.fork (leaf 0xce18c23827) (leaf 0x124818))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1422744a88d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfe17c2d857) (leaf 0x11b806))) (.fork (.fork (leaf 0x10a139) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a224446889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be33c6584f)) (.fork (leaf 0xde19c2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2bc53827) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1538f6)) (leaf 0x17e2bc5582f)) (.fork (leaf 0x1ae1642b853) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235462855)) (.fork (leaf 0x1021e43a869) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xba16c2a81d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1c237c6789f)) (.fork (leaf 0x15e2444788b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0x129822))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1161f7)) (.fork (leaf 0x1c22844e821) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21842c857) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ae31c4b857)) (.fork (leaf 0x2022043e879) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1131c7)) (.fork (leaf 0xe21a433829) (leaf 0x12681c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x14227c4b81f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17e2ec5989b)) (.fork (leaf 0xce19431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744c895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61cc29833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b45588b) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x176ee65ca)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b2354698c5)) (.fork (leaf 0xfe1dc33837) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ca1b434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x16e2cc53837)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2344580d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c22844f891) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b9)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be35c69857)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2b81f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239462865)) (.fork (leaf 0x1a626c49883) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x7)) (.fork (leaf 0x1622a452889) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 56 6 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 4 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1558fa)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xae14c23817) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1ec3585b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219c31827) (leaf 0x123816))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da394668ad)) (.fork (leaf 0x10d19b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1141df)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1de344678c7)) (.fork (leaf 0xe21bc3384f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e62ec59893)) (.fork (leaf 0xf21642a849) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1c23646b899)) (.fork (leaf 0x18628c41803) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b234464889)) (.fork (leaf 0xf21a432849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f62ec5583b)) (.fork (leaf 0xd619c31843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16e2644b893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d432835) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x18620c21803)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1736df2a0)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1aa1d42a845) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca19431825) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d638c5586b)) (.fork (leaf 0x13225c4a889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1722dc53897)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1101d9)) (.fork (leaf 0x19a2444688b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da374668cb)) (.fork (leaf 0x1d61ec35863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f899) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x18ff1862e)) (leaf 0x1822c457831)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021f43d875) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca334628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c4768d1)) (.fork (leaf 0x17a2844e81d) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f22e45b839)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be33c6384f)) (.fork (leaf 0x10116f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1171a7) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 55 6 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1548f8)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea35462855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd159b244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4d893) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14622c41803) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a232463889)) (.fork (leaf 0x1d21e434867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e638c698b3)) (.fork (leaf 0x17e27c4d81f) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619431823) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc32855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b45588b) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1528f4)) (leaf 0x17e2c45788f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ea35469855)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1822fc5b8af)) (.fork (leaf 0xea1b432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b22844c889) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xc21742d84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744680d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1b435865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822844e899) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x63e)) (leaf 0x16e2d459893)) (.fork (leaf 0xb215c2a819) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1be35c63857)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c32849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0x10218428821) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea394628a5)) (.fork (leaf 0x16a2744a893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5b036)) (.fork (leaf 0x1d22e454889) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(finish h)⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15687c)) (leaf 0x1822c4578ad)) (.fork (leaf 0xbe15c23817) (leaf 0xba15426845))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61cc3583b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2b84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023846c8a1)) (.fork (leaf 0x14224447889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be3446784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xbe1742d84b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1c23646a899)) (.fork (leaf 0x15226444809) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12789e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0xea1b432863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e234466891)) (.fork (leaf 0xea1942a835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x19222424809)) (.fork (leaf 0x1d62bc5582b) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1508f0)) (leaf 0x1da2c45682d)) (.fork (leaf 0x1aa1d42e855) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xca18c22825) (leaf 0xc8589310))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x114197) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf617c2d84b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1b23544c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x18bf102ae)) (leaf 0x1622bc54831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ae31c2b847))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1b235c63897)) (.fork (leaf 0x102a03) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca324628c3)) (.fork (leaf 0xde19c23827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x114a27)) (.fork (leaf 0x1422744681d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a228448889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de33c6584f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1131a7) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [35, 43, 99, 107] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e6f52a6)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xee17c2c857) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021e42c839) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762744d893) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba16c2681d) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be35c6789f)) (.fork (leaf 0x15e27c4888f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b43282d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21642b849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2022043c871) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1181c7)) (.fork (leaf 0xf21a433849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1be27c4d897) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d439865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1776e75cc)) (leaf 0x1622bc5388f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba35469855)) (.fork (leaf 0xee19c2b837) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219422825) (leaf 0x121812))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da3446688d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f821) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x2bd)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a849) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021fc3b83f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842e859) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c434831) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x4e01c)) (.fork (leaf 0x1722c454889) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1857032aa)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023045e8b1)) (.fork (leaf 0xde1a433847) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422744d81d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d84f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023846f8d9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1a233c6384f)) (.fork (leaf 0xfe1bc35867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1171b3)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23646b899)) (.fork (leaf 0x15224444809) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619c31843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d432835) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 60 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(bitC h 24 1 5 (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x151872)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa1d42a815) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e635c69853)) (.fork (leaf 0xee1cc2b837) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x17a2d45689d)) (.fork (leaf 0xda1a432845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1722644b889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1722dc53837)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1181d9)) (.fork (leaf 0x19a2744688b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2b5)) (leaf 0x1622bc48831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021f43685d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1aa334648c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4748d1)) (.fork (leaf 0x13a2544681d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1822e45a899)) (.fork (leaf 0xbe15c2781f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da39471865)) (.fork (leaf 0x16625449883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de37c6784f)) (.fork (leaf 0x10c16f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x5)) (.fork (leaf 0x1722a453889) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(start h 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x181efc2a8)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xee1642b817) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x19e27c4788b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc35867) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023e4748b9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21642a849) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1b235c6a899)) (.fork (leaf 0x14624c41803) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1a232462889)) (.fork (leaf 0x1d21a433829) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe619431823) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x10e195) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c234467891)) (.fork (leaf 0xea1cc2a835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12620c09803)) (.fork (leaf 0x1d62b45588b) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 59 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17aeee2a4)) (leaf 0x15e2ac5382f)) (.fork (leaf 0xb215c29847) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x104131) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021e43b869) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1822fc5789f)) (.fork (leaf 0xda19422825) (leaf 0xce595242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x16e29c4b837)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x10f18d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3746684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227448821) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1762d459893)) (.fork (leaf 0xc21642b849) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be35c4b857)) (.fork (leaf 0x2022043f879) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1d21a433865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63dc798e3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619c32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea39452865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61d439863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb615429813) (leaf 0x6d05a)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 57 7 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1887092ac)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xee17c2b817) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b235c69897)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a631c61883)) (.fork (leaf 0xde19c31847) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822e45b899)) (.fork (leaf 0xc217c2781f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1a224447889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xba16c2984b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1922a444809) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61b43584b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10314b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ca1b432863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d432835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 61 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f7a199c147040d0c865c98b9717d50c7e2948c3f0a5506160c28206863b275464c89d286370f4c24943198a9e31142a84315965e1f94189cb41062325f458b430f849218a2186c97b12922692185c36706c207da04ac0950dd62f72184c5250a5a02142ad8204860f2f6c5cd88a4860b088c43187af0f4d0c0e4318b8916e10c0611187af0fd21e9a179c45b08ae0812178c2f117d2084c0fd882c85e307fc10c882c85d724244888bea85cb279c4f0820685c71a5c4f389a885c329ac537820685bf0424085820485b72f745198185146d0b661ef83db03ed0b5e5ef836b04f10b56825905a84e309c476242d384e23b0a168c2711d810b3e1388ebe859709c475e425784ae376a163c2571bb10b1612b8dd68587095c6ea42c184ae374a130c2611b990afe1308dca855f09846e442ad84c2371a155c2611b8909961328dae855309946d642a584ca36aa151c2651b510a5e1328da6852b002c6cf426f84de3532149c26f1a950a461378d48851f09bc6a3411f823e34b2134c2691a390a2e1348d1a84d709ac687425f84d6343212cccff04b2097c678428984b233b2143cbd10d390a165c486e7110d0a0e05584cf01f90a065048bdf098a122a13cc49f091909d641a8c73106509ce1f381f680f301e40fb42719d72000475d403b81fa00ec080426d95922b2c10142679a4a349c04bc6e9012e2f72132cda304463692130cdc11b8605b63e1816d17b5096e6d88c1b1b65066e6ee819b1bbd095e6e7823b1ba1094e6c78d8d1ac630546b2400b9aa2002c131826f1b12094c69e8d4d1aba002c137811f1b12094c6c58d711ae6358c6b28d591a9609c469d42539af634cc6088d34801709cc13a826f1a9e098c6a0826d1a6209a4691826704ae096c130826504a6002c82c90571965002e0058cc084a7094c667426584ca3362130c26119cd096e12d8cf684af095c683426784ce345213acd511ac109ce1378263023e35d46bb8d631aca35446ae8d4d1a7e09c66968d251812349a12cc25919b6082466e425984b2337a137cd43044e3512131c11f04da34ba08fc26f04e2098c12f82591a02340c67d8cef19e233ac66f811f19b909c61358d1084df09a468f426d84da09ac1338d1284db09a4690426b9a12000c68542699a2e087c68c426784ae098c682425784b6095c67a425b84c2096c672426184ca098466b426584ca099c82b90551961099e0058cbe84cb094c666426384ae097c679425784b6095c671425b84c2096c66a426184c2098c82a9053195d098e0058cbc84c3094c665425f84ae0964670425784b6095c669425b84b6097c82990511959097e0058cba84b7094c664425984ae334412c825b209e4134654425b801632da12cc2531989095e12b825920a2413c6554259801632e212bccc704a72f4c661400b979e32d2004c00918ce002a126c00918ca002a124c00918c6002a123c00918c2002a120c00918b6002a003c0091872002a002c00517f6001a11dc00517f2001a113c00517ee001a001c00517ea001a000c00117e6000a111c00117e2000a10fc00117de000a104c00117da000a103cbd517a22f9a102cbd3179e2f92101cbd117aa2f8a0fbcbcf17a62f820f8c00b179a00220f7cbc7001507b65e1800a83d72ebc00541e9975a002a0f1cbab001507565d2800a837f2d3c00541bb9572002a0dccab7001506de4ba8006836b25cc003418592e2001a0c1c96f000d06064b6800682ff25ac003417d92d2001a0bdc939001505e649b800a82ef1f6c00341758fb2001a0b9c7d7000d05c63ea800682df1f4c00341698fa2001a0b2c7cf000d057e3e6800682971e9400141498e3a001a0a3c71b000d051638c800682871c5c00341418e2a001a09fc711000d04f6387800682771c3400341398e16001a09bc6d3000504d6364800682671b1400341318d86001a097c6c1000d04b635f800682531af400341278d76001a091c685000504863418002823f1a040014119800e19fc0024115800e19f40024113800e19ec00240f5800e19e400240f1800e19dc00240eb800e19d400240e9800619cc00040db800619c400040d9800619bc00040d5800619b400040d1800619ac00040cd800619a400040cb8012197c00540c98cb20022063c6570011031632780088187175400440c18ba2002205fc4d7001102f61ae800481770d6c00240b986b2001205bc357000902d61aa800481670d4c00240b186a20012057c321000102a618f8000814b0c74000409f8636000204ec30d0011026e0c280048133060c002408983020012042c17f0009020e0bd8004810305e4002407f82ea001203ec173000901ee0a1800080f305040004077827a000203ac139000101ce064800480e3031c002406f818a0012036c0c1000901ae05f800480d302f4002406781760012032c0b90009018e05b800480c301ec000405f80ee000202ec0710009016e037800480b301b4002405780d60012026c0690009012e033800480830194002403b80c6001201cc061000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x123c133828b04be0a2426645e5807e2f5a27ccf6f1ee210e427c450d894614322efc4a317ba2e1428645dd97ba1b8c53d8a368bb3087c36c86d68baf2f7c1f484c509b517561268bb31789174e5ef849f09cd17465978310888b087c22243f78aba0fda2e7c24114f62af21acc00906b10f7e5eb872707bd173610f838c8b8b1134622844e8b7b0194038844a81771144607844a816702cc05d8528830f08ec2ae816103f2054c0c345b1926600245a18aab179516a64568bda8b4b22a45ed459991562f6a2cac8a717b5001e003893a8827104c5ee459380022512123c24716a1164600289788b1f093432840e381c62f5a249c49317bd12462488bde8b1b1d5c5eb458b8eaa2f5a2c2c2270e3d15d651c8bdc8ae728d45ee432380020c8a2b8ca3717b915be00186ca8adb090455e441188222f7220ac41517b9105e20b8bdc8837106c5ee44dd848213722b4c23b0fb903960728bd681bf037c5eb40e181c22f5a2b3c2090059159611187a6851b0a345ed4317800e0c5a2b1c24d1789158610f86d6854b002432e429197b622d41a4426b854a0a446cb8d8f1b1a15841488d9704a636346c78d990f1235ec6bf8d691aa209aa2b0cbd702210a4614885610ac60a446a8826b1ad6354c147848f04ce0a2c12f84cd051233a45ff8cea8ac70a446b28d691aa209aa2b0cd631ad2354413545558c2e05ac216454789560cd22a2ce111082384a20ec3d305e61072275c4eb03ed150e104897f0d621a1a2a0cbd7021e038229dca7b15062faa28fcb1b19362c4a266c4cd19f90df61be901e8a370df480e429185223612133c2671a51123e2478d3686df0dac1b78b41162514465ee8955153628ca286cbdd0956255451d43c59e560f1479645099cc622ec73245079ede29c47b84505909e085c10380050409140e74f82fb1d3914067388e731cc6399472b8c371c9d13f679589e91e5913e653e8bea89ef22945ed448b89162f7a278cb0116062dc2277cb2908ed13b63728a9b09070b94241820689cf0f4c24844db8922312424544d99682106458944d7865e17ec29244d58656156c29444d197b61c041834459930a1a444d2423f8fd21fbc101423d847e08f40fb44558ffa1ffc101442d8b8610b214ac2090d0d09963fc87f30405098e2ac831e84c325f459389ac84b701ec05781f684af03fc6078104823f116422a8be88017096c268825704c209a46df82650016354408f8d59052a094c6b6400b852a094c1318d711b0e002c6d044d1833637a212dcdfb1bf2134412d8dea89a309a46dd82bf058e0aa60cd8de684d30aa426882911b0e09a41318d7289a336741488d831af6366c6c78c171b190a461348d6f1aa209ae12c8d5484d3096408f8d5a84b30a4426884d504d209ac266825889ab099c69544d1891e34e2266ccf90d6e33ea263ceab000e3ab225fcee7000a3ba225ecef513023bda25dcf9d09a63e6a258cff316623fd2149d03b049a40f2137d04300124112131c11f1abe09bc24782631a79047e14984b104ce047a258c48f1a75099e692826717ae024c69344ad9db60d3476c449589be0c2215ece63057a3992247cd33015a34d2246cd8d1b1e1e7c3ce820689133c9479b8f391e563cb478f8c4f1e2d121e34789a48907253c4d64481952e2a445f5447d916e22d4172447980020da423c447393d611ca23cc327064511de58d8c9d162911d6370888688e727bc103446f96522c62229cbdd0dca2a1c21f4445940e1b7436b444392fa2c9c58c44419fb215947ed4135905e057c09a8206887f2f7421e8c9f147110f65188bdc887708645f4415f9056057c41744399ede3dc41d68a8517b910de10b81c088632dbc64f8b7684e70f8c139442f962a321c58e40b1888e02c4226442d86961522214c1990b460712213cac11586080a212cbdf0992123a20fcbdf091d10664c389890405103e2cf84e90a49103627185270817156c2ae8204881327dc4fe8206880b2f7451b8c95147110065198bdc87ff024406f43fd85c211241fdca81150e081a1fbc153063d0fd62ae81530a510fce2ae81530a550fc61a0855b07db154c610854c87d71e843d18bea87bf1b743ab437da032406c1be8b8b17b90f5e810861920450f564638bea877f2f5c1df8349027204ec3aa43d185ca26a21e7c98313490f3670b8e2c8793398c1508e64878f1bd445543c3929e081a1e0ca3b17b90d5e5ca8356877f2f5c0a281410ea90ef65d98336876f0cdc4d343afa00a091c80343ad9ede11747b843ab972a2e6419b43a997be123c629848a874f3d247ad43a58fca2d044be838287473e9c1208fa887432d0458f4391a04a0e421cfc2f501fd0e5e5ef83e509150e4e4578bda86c30d84817439186c240b21c4c38917b90e3e4e289bd134d06160a18185040d0e3639086d6871712345ef4185830a06d44d14389882e30fc20c4185828606121c3cb41162d0e1641d883287072c646538b16870320ec41f8bea86ff3f642af8fda86fb40642fe901a86cf277463989da86cb269464c89a286c340a4124902a86bf2cbc4be87ed162d0d764c5899313ad0d6e439887104050d3e506834e86b32edc5e5435797322faa1aac86f10da080a1a9cc5509190d463f28b1e869f282c101434997b622bc64688a6868720ac641882c867b122c5ef433793c627945f54335891e) (ReplayFast.packedGroup 6 0x2d045ed8b9b06b21d2c3a987bf0dfe16a40f188bd02e620cc1328ac912ba2dbc1de89dc8e271564389475996be2c623abc7a90ac91d4e3a983068eab2e6c38084d10ea705942cc474b96ea329c5b947198c66192c31a8f870c6e0b3c38c4749869a111c22880ad00d213dc205816d0a991cbe459872e8e8f253c4d681b507811d161038483129e1d0663689aa8e7f060410386e50ae22a1c1a684508303253c0c083c084c325541304095812a1b9c06f473985be041a39bc56504051cd61a383ec85ef0bdc2e082a48e67080c3d585648e630bd407e472f91722faa0adcf671ef104d679b8fc51e8e3eec7ab82cf1ece3de47c3412d9b66056c6d840f581ea03ac09681348e430b3c7dd471f80a619a238ec2e5040e256c4ee471b89460e2a38cc63b1f761c5438bcfc51fa23f7a38ac4bf09760d8428182bf07221802389c55717d11c4645b82068e1f0bdc5f4423d86ee0dcc11e470d97be1244625838a8e171f7c3f182028e13390472b47078dee325c38247038d2e1c0a382c6ab16822762381cb2f0dfb269c64889a88def1aac5a089d68de322dc2cc46ef85ca081c4a882608ddb155c2da85508dd722dc37c85988dd31b6c2b046d797be128c24846d58d160a52369cbdb0f7e22d42d446d1964e1b3e4aa8131934a04c44d646cd85c2081c4a785748d972f744aa8b9108011b2634c8b3313491b1e37e85608d8b2f5c54c869917ae1b9c487858c8d870bd408046c192061a4a35fc2ef01f91af65ee8b910a211aee101867f05291ae65ed85a90b321efc37a82e48d6b182430c8b6e8d4f0d3453084468d3b23f4349c7e111ed1a1e0e28c1903951a165ee832d08ae106a0d5c1ab035a09ca327c2e51186193a341c6f50f021dfa340c68f052919fe3fa87f1040506560ca81f68cfb2cec41f882e8cf7274c4eb817f0269051e0a38149000d19e634882948cef139427181f68ceb00c41ff46738fee2d04589467191fa19be3f688f68cdb08ac335c2290ca9025e04b8bd689d713a427543ff87fe2f5a26bc1570b5a0cbc26b8c5d0a4519a6018818d0acd199e1a383228ccb054c0e446638b5a055c330c1c1184a070a32fc1f903fa081232ec0910825196e3f68b2f08ed13be3f684ee8cb32e1455f8b708caf1cac2b044b389662a6c5ee465586f20dec0fb465381222f72328cac5158e080a327c337117a0b92326cac512ba164a325cf791ef60eb47b18f4d1ea5192615d825c8c8f2f5c0728c0701c119167a88f648c873d447b046419e5e3d0a145c28b1e3518167838f1a898f3c1c79044bd898e12f22face691cf917be7348e828bd338f472944ad9c7a3962160c2c11c590b2e6f78e068337066c70042ad9bde3802145c4ad05160ab41658ece895b12b4784428b8bce0a2c2fa8e928bcf13342f78e7e899b12c42f48e6a89630c2c2f38e5486170c2c2668e3e86170b042588e2e85830aac1608e188557066c1558e0283370a5c0cd8df0805b003c006820900a20c2c016450589a62aba247c847041e14121c6ca0d0db6087c43286fd07190936488824d152e2cd45c78bc4875f2ad454642d597822ac210ec6470439096612c860484cf09646bf8267091e365214bc259052e0b546c0437d875e0df225fc4bf06f918fe7ea8fe48c7b3f5c7f1463b9faa3f8a31ccfbd1f9518de7de8fc88c6b3e2c16846339eda3dfa318cf6b1efd18be7b68f7c8c5b3dac7be462b9e923d72314cf4b1eb5189e7938f3a8c4b3ca479d46239e4e3cf2310cf291e79187e1628f1284e33a24138461d9d1609c230dce611ce9184e72f8e748c1f398473b460d9c6a3922305ce371c950a261448e248c0f0a24711400b9c46002c70646059afe0a5a12cc60504b2355a302cd531ad509be819826e8c0340c413742c7a06640da15fd031206d09a61348e0a855309a4704428984d2002c707426b851237ca134c60105520b1c15f826b04d236f2300c2891bed146e1448df484df40d41374361a04e0d821bed01506f9140e808851a875f3fc41d744bf9fde0eba169cfed05a512ee7f582d285a33e6416842cf9f2e0b3a1d1cf95074612ec7d043a387463eb2162ced705890b0e76a82c2855f3b4415744bd9d9a0ab2256c2cb097a12fc76584ad1db912fe25f8eea897b12f477c42719d3609c2151ce9905450a3e74a828e898f3a4414542cb8bea0b2c2638e8f0a063a82263c4c71d5d17d673d85ef9cce17a672885e79c76133671584b19c2a0b066ff82ab833637b214bcd9304cd066e247819b05820aac6da8d91052d066e0cd8de0891f35f416acd531acd097e675825e852733a412f426f85aa09bc149904084df09bc82442d585aa123c149903e891f09bc82343af875e400c2588ffa875f0ebc80642d385a640042588ff885a70ebc80542d185a212ec7d242d187463ec2167c2cf09763e8a167c3a31f5d0b1616282cf095a3b92167c4bf1de50b1625e8f0085870b0c16284ad1dc50b1625f8ef0858712f477f42af855e0b0c2568ee0858712fc77742af897a3bf2156c2ad055e12b476f42af897e3bb2156c4bd1df509c613882ad0a063aa2156c4c71d6d0a8e16982a30a063a9a151c4c71d690a3e168828f0a063a92147c4c71d650a2e167828b0a063a8a145c4c71d610a2614482c504d636e4157428983363792133c26705860ab41518db684cf066c6f1425f851e))) (q (ReplayFast.packedGroup 6 0x33c3b582f4819f1aac38284c5069a1a9c2288069081615340b6882d105604bc42787fb134e2cc40e4406193ce1c0a005cbdf094e12cc2518bdd02f63d7c7a0806109a60cf400581e3170a08b4114822b0bfe403c32a8785050e2f7c2518bdd16821d4c0568b890bfe2df45c084d317b6033c5558aa30eb5033e09687bf0b5223140b98157105a097435b80ce850f0fec2418b4117b61e2c7f38bdf09462f745c48e8d170a3efc71c90230eba129c27e875f1e9a3c0c7268f171f6638a47c08e791ffa1e3409641e380161e1a096c18b00530bd416e400b97be0184269833d09462f740058b5316aa2e14114822b0bfe19543c2842e80172d045ef817b00c2002c2b684a317ba0fec5ed83d71732134c19e875d094e13f4259875f1e9a3c0c7af8f171c523e047a0802903160b7417a40299bfa08a41158655074a37ac096826b055238141448e211c66182c01481710efe3f9c116900f1d1a3ff47df8e4d1f6639e473283490c2609c430f8627074e18b431a86370ece3f147dd82cf1f0e3de47b38f571e8e3cdc7918f0f05860a8c7428e711cb639147238e391c62094470d87851c2620443ac41818efe0e4a014cbdf094e12cc2518bdd05ca081c4a7818105b60f044d589d90e9e06e401f86b30d620a1c28282d50d3d002e5a08bdf094e128c5ee823b17b61864269833d0eba13f4259875f1e9a3c0c7af8e4d1e2e3ecc7148f811e8239e4746822d045208ac80786551fce002c1148bdf09a60cf411586550c3212a424e818b05ee0b7417387130e6a1dc401383a50b9d002e6fe8769074a002c6f5812d04d60aa47028e1f1c3638cc718860b1c8e396c30782710c3e189c1d38291015a1a9c0588447026a02940f1877100510a465ed87bf1ffa0f5c3ae84fd1e06393478b85fd05220d244dc8e39118a09847208e631f7e395c7388e6d1d0a3a04151828f05860abc7878f0b1e3e12247a38720805300a416f81028b9f076434341e398e21bec132815e826b2b240f1406197be129c25984a317ba05ec7af8f410efa0cf42e78bdf0efa0cf42518bdd00c22d4c5aa8b85045208ac2ff86550f0a10ba030cbdf0efa0cf425384b30ebe3c0c251817b1f6638a47c08e7900c215b47df813503160b7417a41359bfa2d04746822d045208ac8078655074a37ac096826b055238141448e211c66182c09a45cf8f0e2e141168229045617fc80787850caa173c5a08753015a2e242ff8b7d17020d645ed87bf0eb616a44f188c502ae275c12e86b70d66033a2e7c3fb09062d045ed878b1fce2f7c2518bdd17123a345c28fbf1c72408c3ae84a709fa1d7c7a68f031c9a3c5c7d98e291f0239e47fe878d03160b7417a4145828a22fc19b85cf17d51e366fe83a51bd604b413582a91c0a0a24710860d1c66391472d860f04e2187c31383a70c5a18d431b8e711d0a0a8c1618f0f1e463cdc7a38f571ece3de47c382cf1f763f143b3478b9cc6232473240cf819e040a3c3c22d0e951e165978b3102ae149404f877100561cfe01381c2826b1e145ee83fb1fce3ff45ed83d70eba13f47a68f5f1c9a3c5c7a0888d0e7e399471c81348f0b1e145ee82e5040e06044ee43fb9ede0fec7b8473f8c322f7439f89dd13a60b9440e86e50eb2263c200478582e20d243bfc13f027215c20b8c149028215c2030cbdb07ae2f7c19e84a317ba1d7425384fd0ebe3d347818f5f1c9a3c5c7d98e291f023d0473c823b00c2062c16e82f480c337f45a087690f7e3ff4005877f015a018411683930522403c0b888c502e605dc71c8db31cc609d474682290c1a0aa43f286550c26387c6f58fe704e238cc135861f1c8a38143138e5b1c360e9c7388e311d0a39041518e57058639b47878e811e460a3c79b82af1e8e3c2c7ab8f1f1ece3ccc3198f450c6a192c7c382cf1f7618e43b38fc51f7e2afc4aa8b2715c51dfe30c80b10d4e274c35b86b302060b7a390cf571e663d9c7a286330c9618d4390477d97be13123bdc1570a551d4e2cc816509ed0d6659e83588daf2cbc58a45fd97b61efc1c981731059177e1e08143080115b625384b309461bbc2ef81430a2110ae1a38548848f1efc14841e39292164a0bdcbdb17362f7c2158bdb17362f7c0bd8bdf098905ee19e86d70922312424e84a90966078c52f8a5b154e290c55285990ea6177c1238b8116fa17fc0bd82f50ed505ee5a081570ada156c2ae82df0abe0b7412b87fb0d6e2764417817b066d15b6293852b12ae2cc42ba81410905091e116874a83c712cc5ed8b9b0bfa2e145c08b7d045a17fc0f182f50ed5078e0f18b4105c21c741ac86f902ae0c1c2cc8145028222fc2ba833712ae1dbc2b685250a4e205c5f58b31048d17f65ed8b9b045a1d2a215cbdd0dae128c215822d0e9617f404884168abf0ba417c8712848f157c12347798c0615642a647218c6e3e1c3b387211f891dde1bb837303ed1dd611a823703ed1dce17482dc8ee308a411581f68edf275c64b89d88edb1aa44eb476b83160b721d2cb2f07491da670888471c2504d63098e4504e2396c30f8e710c4e3a141d382a30c5a0b0c31a8f0f0c6e3c8c09a87679f9a0dfc31d8fd11fbe1c523b2cec706623b223b1c32903ed1d7e7c784b31f211d7676389571d911d663ac8b168eb72f6c5a081130f7e16a445e817302ee193c5f58b23048d0ef60a4859883c7) (q (ReplayFast.packedGroup 6 0x1f465eb8d650fa1207e30f8e850c4e0a8c1d382c30c5a3c3c28d8f230c6e3cdc31d8f47097e3d5c1b08f67103e3de41c88f870a060b3c25d871791621c5a497c0ff0cbd19d65eb84a30cea2f5a41cc8390f7e20ca496cbdb0dfe21bc1834371835a00341b88033123912562fd832d0929140673985011c9a395a48fc4f30ccd24762b381f68fc71ac43f1868d8d1a0a5248bc7870f16081a2b5c56b17d10856235830e8423084410a8be8922322c47e2490b9876105a482c5bb0aa123ce5cd8b7a91df1b744a6820288372f7420d8c07082916361968204812f23fc373858c8127024c04b48eb8006119c10248e985be095a472cb2f163d238e17d85a8838f016402581c691bf23f40e240ff81fe019407e48dd89fa3cca1f0cbdf09460f8438641b5935a04c40da82068ca712cc07080e71532194a46dc1090142040246cc0df00d6038246bce111c26083c10b820491ab02ac22348d38386020c0e248d182da1532466c10d021e2fa2465c0bd0409230e492869c918301bc035825c917b055c45dc0350fd7065c0e147d1852e1f823e7cbdf05b21c6a3b3c72d0fd61abc33c441197ba024420885fb18a2104a3b2c23b040d1d7e5ee8b890fa11d6e19888670b251c665ee87cf0ae50a4e149875f0eca3ce47a38f330e311c5614987668c6b0a4c38a451b8ebe18d21d1c75f074513363ad851a897b1d7425e42af8eba0aba12fc75b04be133474142c38eba0b0a30fc75d0c3d0aa63ad82a884d71d6c13542698eb609a2145c25f0eb61d7414544b18eb6097c258419b84be1d6c0cd45e78eb6097c2f348b984be1d6c2668e7c85831d6c12f82c085571d6c12f82aa852f1d6c12f829684a71d6c12f825286171d6c12f830b1cb11836144860c8c170a2430544bf852612fa1bec29306f90b4e14982d289770a4c25d46398eca18e231bc7650c6d0b3e3af82ce85a31d7c7c682d091671d947dc48b18eca3eea457c7270e52080a2b1ca9d0ac522b65eb849d01c50cc64ab833117b922ae5eb810b006e0392454c7270e5209b22c0c58116620e0a453c1f704e60d1c22348a591fe2212451c1c3009a072244cc19f034607da44ac58116620e0a449cbdd040622044a4840091231c8c3fc8680911f0f24738488d89820cf2444c1990385221649287f711ed220e2b98c910ae122065028a07040521fe23480b50409198e01e866287132f741e982f3071121f673182bb1cc911a6230846917d121ee1b4836d03ed10465ee80910bf6104243cc86b17362dba35ac6b50c2e21ac5ed44e797be128c2734877977619ca26dc4db17bd1e266c787891b1921d65ee8f4f075a099a439cbdb0c2e05ac14648718122024c20043c5878a3c7c7818f0a86372f7c251831a90cf25ec4bf820290ab2a645eb8bdf18aa151a429c97d163120fe5ef836b106b129c1a9c3530669208e5938b1c8c0f134c1d442898eb6181c14487071bf90a2615482888ecb3ecc5668fb48eb736c40ac8db285272d047fe425f84be1d6c5eb869b05251d763ae876517b91d7e7c88f8f0ebe208654f8bd6903f40e413746cd8d9a2f7240dc2f50ed5018e032806301c5205e2a4854d01921c4a40ac1970fb116e60cc85b90b2d20365eb803101bd202e2a28dea8ffb00c42cf87f182ae070a3f7c7bf108e20ca3f4c1970fad011e023802f0acd171e2e385bb162d19960fc86648e0b279c38247e78b8e16ec58e44578682115c05d47e19b1e04446c647dd8946125a3edc34b098211423a3c74717b91bae3758bda8fb301443ebc0310acd1c6e38d8bde8fab2e6c3a547d39736186422846f197b61bd437847d197ba255c37384008f9f31dc1e04045805e01142b347cd8b76165a148cb2705211f2e4d589ad0d362cc40e140c58a4e149406287128b9b1bec2e641a5834a1f2617a82dc8f8f2cc44d347c59216244c19b45d59656175213dc54f04f6154a1a2c32906891f0e5a086b313a5060e4d3818313491ebe34d81970acd141610182650f7614121a2c34506451eae01a856682cb059441647a988160c623d3c19905b91e96260848a8f47180c18747a1813208123ccc8390f7e09d23a2c2e50e891c667a28f591ece1c623cbc2e5040e25444d6479582da09d23a0c74113590d665cb83588f2720e4103479186fe3f7a005cbdf00161244262478f9f9e3f723c6c1610aba0c623c3ce63118a39923c2c7130be20c3a1e3c16d0691099e7a98f631ee909665ed82e508fa0f1a129c25904a6099a3bfc03f0d32037a3bec36d06d21dc23adc293007e097a3accf0b1e3d1d260c586a68e670cdc37e472196222c2c5b847079c22080470946f79ede11b47b846a7840a197c34fc0370d0d173e38e856d93ce1c1a282c26d0e65002e0058220848f07dc04f85248017002c5ef82290456091a1ebc8c9040d0b56045840a85232cc43bd424789821ddc19e417b9c22213c709412f8c3218243a5412d9c723902067cbdb0f7e20cc0b98392818f091c5ed400b82f6002c5a08bdf09462f745c284a713ce055c2ff8bdb096612a424e80cf025a1aac38386f70e0a134c19e87850e06000c09889a712ae00fc09785250a4e20bc2d387fb0e920b743438559018e02745f4428797b61efc2d48173106505ee5a0817a83c700c4343417b97b62f7c0058157019e1d2c11640cf89462f7425389e70e0612cc0018b9b0c32) (ReplayFast.packedGroup 6 0x8c6292852f0cb2178c119823103ee14dc1914a85845e2eec5424a8b8bfe17b45b841fb83f607221d0c7f7164e2eec55f897d07412a163fb88f7124208845ed46cb95321b2a541c2e50edd2a06021856694ef132419e4711916a1c42016c035005929d601a883694e72a9c3e14a71898a0e5a537c3c91c9929b67378e390bd129ae5c2809117b90ace1598be88dab1acc5a0882e8d431a8436a45ef8bde0a3a530c03d14c129a65988b1494cb2e1c4b44a61829a29762d681c281732c9c55f8b14813702f404d820480b701c402d80b8810b026404281ca927f24fc78b4a5ba0421864811460b94a638cc3054a5989921afc02887748997102c07f84b909961c4a15bc2bb056e0812529c22f1c51223e5ed8e4f1cb6223a527cbdf094e0e2a4fbcf2b13ee3cb2526c52d183a14a2523c059040928e654c8a38833b24447e84195833a0652521c5f5097912be6a888d7022e0aaa197c4af065d29065ef84c909250a5e6a882970fa127567218e5713a9260e4ab8f228ef7167c3bd4789930626141014297852e094c3c48d7a94772f7419a833d153625e41e04a398d1e26aa477c093012215ca202cbdd0e3223bc20244b797be12dc208c49d06690cbe5ee832f08211fae01887ea8ecb119c5408764808300dc02081c0946f185c097835517b528d601f803d135528ce102832d061128c65eb810b13fd235630b88d4945f18441524a2d88b602842e24a25851e39b474046298bde17d414784bd12e63c3431284890c51288e355884f0add26be4d78446936b0fdc31a49af98a211222f2c9ab0f96179243ac875074518d61798457089a028410246299e8e18a47ab862d1ece146c7bc89af0e290a8e5ee86e714310a3e746828e84e33a343078e5d04e239c430f8e850c4e0a8c1d389570c5a3c8c28d8f370c763d1c4da8634897b3a3425e4a219d1a0a8a30ece8d0c392876746827085173a341454a1b8bf6055c2918c5d0a4928665ee8b890801285e11a8bda941f07dc0a68a0e942b185c051844a8ecb1d941024a0f8cee102c18f433986720c8a03ec07f00fa072241bc04f0acd1eee3dd856502de20da504c037042e07124ffcbd7006e191a49acb411269207e7468e470c1e396c138812d103d01a62288069088d27ee304861916ed27e613981f70caa199a029c0530f5d1c5e7858f25091218847a386291eae18b47b3851b1ef218ec16787170c6927d602a873093e31c9447f88f681b303a406c86b313311ece56187b293df05542ae852a8a03141c7af412d9ce21404284812c91c70b744cf88e293d721ac5dc8b9916e9050e0a18a21143a06d24efcb31159e2b34292494d8d562532143cbdb019e31ec14349db9e5627c479649d5879239b241ec6ab107a20ba461c005040d219643088c28f63022c07340818102154a14fc0d101b21f7c3d887c10e6d0a6614f829917d1218e43188650405274e3e0856493a325e45b749cf8bfe17ac5bb49cd81561314223475d929e29e42ba42698eba09a44e58e0484d309a470f49cb9c22384c6168dfc938b3d044bc8f3e93871ca434047378ca21cda4e0c5ff170a105a2edc5ff0bb62dda4dfc091185e0972396c03f039500e6020803903950cee19d83228e571cac396820283ff07fc0fd8be8937b1b742b0403b898a00ea4dcc42d0b860d2c62e854a936b3d5c7ef8f671fa226ce7bc89af859e24424d0cdeb0596386c70e87071bfa0ab24cfcc3105b926765ef84c90eee0ea2107c151041e07224ccc265105519be5dd89230e4a19ba4c9c72511ed26467ba8f770a0e3d7c321498d96820d424c5cc5517bd25e61f48bde92ef1a6c4d249758bfe22c2463ce63056e399230dcb851161183e30d860f1cc6399472d8e4f186e3932458cb71191a2de231cc72b0e5a09b231bcbdf07c622320a2c8c70289013629481c90386013420542d185a218e2157c2d10c6d0a3e14782ae85530aa470f475d84d2388231cc8b10c710b164588fc685870b0c3ae82c51e2925ce1618f1092af0b0c7874849875a2f741fd884d109213e2213c42712ad164e06d85928eb703a4564875a914b1c94452434586e60f6c1a249639532258a32ecbdd0bf619723aac75517b504d64c1813492e30cc456a81570bfe1492326ca0b0c99250e42f86df0cad22464c288908ad7013c4a144419fb23f6c220856a9107220c5ee4359954a0d6223cc4e307c60d1c23c42cb899a0b2a3edc3d30fb525be4aa8b27134925b6269849092d72e245ba44f597362dd2279c4f309ea07da4b4c86116e1259e19181f692c71b9c4b149658d2a26aa4b1c955172228f24b0c15704b9257e490886b0d810b3e7c382ce86072b2c181495b8346014c2b34957840609943e088590f6519ee490867a92a728045c4895190ba1f52479ca0111e51ece3d9856491231ab4448494d907a20c24a3c051020523ce13688f28eaf1eec3ab48f39712217447946898d120a52364c9550d9125160808c030205146e28d8636928706343eb42ab85560b041e687071bf922ce7ba83a391663e141d1439f80aa0e7a3c9c83d0f25250649188f6822f363c6c681168b27109c4a68592927f3cac6278f2c927b1acc4eb493b92fa2cc458e493997b61be446485a58b3232042d249378326065c0fb493584ca2c4a095c713024a04ac20540b981720812499cbdb1c9a1424498ce571cd9)))) (q (q (ReplayFast.packedGroup 6 0xe6c45d481586ee20525e0cf031cf237ac13582690c16178c723860f143a187c54c8f5f1fce014402388150f5e1bf40c189e7172229b4740828f1e16122479282330c4218ac7ab8f670c66146c5478911059e2c847bc4bbf8e2604ae09582d5893a0b525c7c891166f2b241aa85cd04d925d64ba8b3695d72d145668aeb171d2ef61368bb984ca147a0fec5370a6a15740fe4bb58082095a5d8c1570a52228c5c683f50a6e07f25d7c5ad11752eb67428a208ccf08a43b882730ccd2eae5ef84c504e6136a5d4c77d06a52e9e23484488ecb055c5c68a1b171e2ad452d88b1171609b436e857088db11b43b24ba59c360c8a5d0cb1719462c4a5cec17b122d2e5e2d688bd08f21dc25c8cd6317ae37ac1e682ab0ed212325c7cacd0a6222c42ff8522971b14f429a8a4c8c372afc30d4b8b814211b42244b6b891e384a5b2cf3315092d7e045825c906b0d8c41a45d98de617625abc6a705be2b925a8c2530fa217346bd42719c8609c23d2c7a517bd2d3e01f803d13492d363c386a50e2d2d2e7b78f71121a11ac23182109693029c223473395321cca5a3c8690b990a36617828c8aef15dc7ed4b43898a136a59ec3cd1c852cee28f8b3993be2c5a59bc823163a2cc42924b3587ce24da596c3cd0bd12c965368e6d079a21f446b4b219ede3dc437b87649637131426d4765950e1d9258aca9905ca081c4a787ca96173ccc5428f528187030406181c8873b16b41ce81c287973cac1e58f2c8d472e143514b058b062c0e00289169603384470988d715f3089c3444af19ebe396c0968e851442255c72b8e6d0c4a3c8c7408f37051e08cc785862b1e3e0a4a536ce431c9a24cc72b8a6c95df3a041474aed803e008c46388d71cda232e1e68e431cad07f622880691195015e0fe805703892bae5988b1c8bcf179c25e4579814e03f22bbc5770af20812399c2e50e652b9e34a89a694b7055c02642d581c22f5c01b82d501c50d4e1a98bde932325545c285de91bf3d547b1899114b63dd2124c8f91202237c5f5824903fd2b9605089448d5f1cac10186af05292b7e3f688e495bb129c5938b910d7a143436f878902852b56254858e959f12a45f44181916e0602563c68904352b163028640882312d42084969971225a2560c3a9110521965dd886495732b0462a8ab895872df43a548e592fa2392337c86b0cdd15963e08564937b21a44de48039bfa200a24dc4b909360cd2560ca9f07151ece3f987c10f6526f637f89bc9007066c4014abd8d620a5255cca9f06691b2e37386ca956f1eac2b38ab38d3627e654c89551349245626985c4921b1bdc10288eb9ede119c7b84803879a202c15546e395320b9413046a59ede3dc437b88eb07f5173636e85cc8d47255420041338d4604ca344c847109e081a2c1ce63056e3992199c6a5026711543448202824f049c099882e84632f7c2bd8583156a08b411885870b122d1411782810e422adc54c83330dba1b8c0ab822b05ba088411481a515660bec5ed8abb13f20b94104826d16e22bf4399c6fd0d2a120a199c22f045a15ec2c18ab50b0e0a042c482310666267c5ed84c505ba0bd417d8721168a055c55d88030b0608b42c482310666267c5ed822b0af62ad42c38281045e08a44fc8b450e420b7417a82fb02ae2aec55984c50e962e545cc8ab70d6e1aac3d78ab9165e24544868732900720bc40181c9109e2ae62c382811532160c2bd8589138a0ea428882db15720132199c231045a15ec2c18ab50b0e0a0411787210b121dcc5a2815704560b741108229034a0bec5ed89f90faa13140978abb157a2a6414086b70d561fa43d7858b07520ccc4414abd905605b44e283a90a22149429485f70a6e205c05f8449014203cc205802f0acd0cce16d833295771fbc41c81c89573089c1034ab796122c3c5b84ab3845e1c842c1857b0b0e16245a2822b05ba08a40d282fb13f21eac55986b7105d2ad60ab8a529567055c45e803510820732558caa313ad05ce1e982d682cb05cc0b24aaf84e60cf2446c97911192ab6448889295532a644494a81805e2a02145c28b0c812a960a68888946b28d40e149d993b231c44ee4aa18d6220aa54ecf551ec52a5634a820695271abc340485b90b61732538c9ed040d296e1d68f4c8a071ac434043918a060e42118c57b0b06055c529858704620a044548bbb14b62dc45388bde94b723b41184a538bfe2e1429249c597be131420f42318462161c14044af94a612ba314ca5b138a3f9c25685e91cda18a23e8cd510fa11c5e4e28a5b0e2d207e4e28a5b103d1c5652d82c50e290aae5298d51055509c64e28a5b04e12a3e52d87148527271452d8292951b296c38a4641938a190212fcd5114a6097a315c9c50c550e9e4e283a685173544529828a8963354452984b0833735440cd45e79aa2294c2f348b99aa2294c45c42c19aa2294c16042539aa2094a1e6ca5307990c2e5298d5106151836529860c8513294c1448e351c950d8652d83608723296c1c84a85938a3d122f1ca531c650c8e5298e30846727147a3423197be055c2bd8589150a240c0e188fb120e2eec2c18a990d3608bc11885ff0bda1c845ba8b710cb22c2457b85290a6a08cc2a187d5172a27ac1368337043e111426286fd045202b401a88a68463160c2bd85870a4a08c44aa8b27006a0d92119c22117b5) (q (ReplayFast.packedGroup 6 0x30e32f81ff096a01a201ccb4500721fec0cb81930316030c0938e7917be08b4807827302ae0dfc7df8deb04d637f470282690bc6182c7f38f8112fa22542928529171a3f3429b855b098a03ec46a84db00d20cf43bb8e4d1e06235c78b8e1b09fa0c8c723824504a2183c7318e390251050e5eb81570b7e13040fe80370382084402c82d482532874720828481b31f0406c41278072065c0c9853f0a7a19dc5ef827301f713145a440c3957e110a01cce790072267c16e822f045a08a472682fb019207cc8078bdf02523efc5cb837f02ae3c0c0938f1712fa13f41788e7902523efc4cf8bdf045a403c1bf815701860b7401c822f1f9a2e5c7818f81098a049c27e897d1e2e07cc0648e4d04523d7c6f5826b04d2178c3058b451fce03ec59885ab0706050c3fc8ca704da2d443b989a102960c8c7a68215103d050e0ab897d045a25d47c08a9909fa3f34781837f1f7e403c4cf8e4d045e0b7473c8deb04d609a42f1860b1fce0e0c3b9814b1e9a050c34d830d0dfa060c13289e7122e2d4430989a1055a0a4c50e83230ed2187c0c2414389fa3c0c0ab837f1c9a1a1c0e1839b02ae070c2d586870fe61fe45d98bb7153213f44be8f0306fe0bec72680f70d6617341208949026a0c343e589b102863d3413882971ac61d3c39e88930d062d4c32786b8873716ac6bd825304e103ee0ab837f1f7e07cc50d88a303862ec47a68a8f04e6009c07d42f197ae1f447c0800b07a609cc7a680310fd61a1c2d58270850b187c57842159ede3dc4231846b17d106167238b3d15e1052e1e985fb09221264062414387a6047c2e2412780722f7c11582290eee199c0a18e7917be00e411582290eee199c0948b971e0608b48078fbf133e0b740f9822f12fa1f644d083231c9a37ac13582690bc6391c72d812d1d0a28844ab82ad0412170c260834b05f62d1454c8f8107523d341dc87af024e329c5c78d7b0eca2cc45e0412782ae3efc80789750e2e2bec5988a5b03922aec11382e5162a049c5114143978a2f5a094cbdf045a403c16e80c905f608a4117899f007239e45a28b2712aa196455f8b85176e2ecc0ab812f16e6030c5ca839b028625545c28157073608bc097822904562d141a585c309821ddc1a9866707520cf442a8a3b132208541168b85098208ac114877707520d4c288895514760cf442a8b27157e055c11786590dba0a145938b0d0f12274c0a587ad105620cc35b81290f5e0612142cbc3134a2adc3df869b0d6e1124416421597ae12dc3f484a90fd600c435b851d0a261a1c468882d05e2123c15c8214828725f40a184fd12fa3c5c7818b2712aa055c7c08deb04d607cc70282fb1c9a3d7c13485e30c163f9c54c87cb06ca04c44f083370d36245c34386131096287470984c50c3e386c31383231c8e396c0968e851442255c7918f37046618ac23489e112aa2a6409889630e221f1414281470f6e06d2234ce391c82395c7368e81051e3c2c78f8f33150a3d647b386330c960b3c16887150746237c3208605097a17d42f483cd055a0a5c6b1874f09ce1a8a0a1cbd700160f4c13987eb006216ac28e85130d0e075c04e85c90b9608740a184ab0ca620344668243042a23ba0a1cbd7170a255443886a313220f043a388ab02861a2411d821a8893211c343439b8efa0d4c1cd8666879700f452e424186aa173413240399cf214c47ec8bdf045a403c4bb8fbf02ae138c272899f05ba1dc41158e4d019207cc5d78f031f0213145e38a9917be08b44bb81571cf214c47ec900f1f7e138c4cf877105ba07cc5d78f0312fa3e0410480c905f6393411780c30a7a14fc5668b4500722f7c116897702ae39e42988fd9201e3efc27184e5133e1dc416e81f3175e3c0c4be8aeb1f022ecc5db80c91c9a08ac11780c31f9a2b347af8deb04d609a42f1860b168a3f9c3bb80470fb20d4c1d489a1055a3d341918e470c1e396c50e812d0c3e3a14510895707960ee43d7871716622c8c29181c90bfe17dc2f9824504a202745b98be91cc638e45ca8241017e39045f58f6f109627dc31440399e2e13f401c80270d0e070c0eb809d166216ac58c87f313fa3d34138829704a62d446b18d7b04061acc07b8949026a0c3422487cb0e7a11a44d886830e66123c5764bc797ae1f4433a87eb00623d342d58687178a3c5c27e8270978b1ddc1dc87e895db1efc41642719f9a3d7c6f5826b04d2178c3058fe713420ab454782930646006c3b487871c8e2d2c13849fd87a6047c22840399f02055c5d78f0307523d3401c8a8f01f70a5c1298d631af603ec3f44039805e00e42b349f79c260f3238bcf031cf21f644d083231c9a37ac13582690bc6391c72d812d1d0a28844ab8a9916320c3413285cd1af62f021e5cf5f1e563cb44fb83cb13fa2c041e68a6d1d020a3c5908716951f37ac13582690bc626841918e47055a3f347af860b1fce0a4c11d87690f0e2434138c3cd04e11f6614b87d91ac50a4e7e68f5f1bd609ac13485e30c163f9c4d082ad0646391c3078e5b143a04b430f8e850c4e28841d389571e463cdc14982331e3e3d5c7858f67051e18cc740851b15da2a3c35289b292ef25f40ab822b178a08ac593895502ae2a6427f8677117625dc0e14bc597ae13fc3f5867683e707cc6fe4bc3845208ac5c289550eee0d4c31b83a90ee2264451d81b50737) (ReplayFast.packedGroup 6 0x178c317851b151a24441678f791ed23d4c3d988dd0fbe090202ec22f17be13842c48bdb120e14c40f98b9b16621d2c2ff82930aba156c5a2897d05be0e0c3fd82dd05f6157c005849d09720cd40548771004e1a1c073808b0816017421184dc8a632f6c5c287d5045d138649984e117b61624499853112ea055c29185ff0faa08ba4bacb850faa08ba499c9330459259e3fb8bbb10ee23fc45485f492672f6c2c48ab50faa08ba489c19304e5241e1168c5f0af62ad43ea822e91f7131427348958a36225246fcb1d07061fe413648b9880228f41e988b891a306643fe87708d131a244684589807208c45eb8bdf0b12161c262833d07c61ff43b848dd9af6033a41ace71025a21f441a4583922e000c2c148d18f7e15a2467c0a70b890a8e54c82a2917311742e243938bee2b52163c6f5072509be163826e912b26cc54648938142040a34fc90d16961a7a122c5ef048a097a438c901066d21b635889c288a30d3452484508dd71bac422485b82da2a820dac5df036a0f020b2c1650b51211e4b98f228da72f6c3df88b50da52116172871d0d561dba300cb4f03850fae63d8392819f39345ed8e391bfa37ac6b18297055a033c5eb411d9b1e0fac6c640cf819e17a408e42bf857e180241ac8d71749208e36e84008da70e4c63d86d28f0f24cc5774767908621145f5409797ae2a643478096823b290c3c3887d0ece363c6c6848d023a00142c1481f914220aa40bc25305592036791875d9e6e178a0a5c14b164a39b41e6800517391af64c3841913921d72323cf030f65038607280e10c8e024c35e44ad9c723904256814a8fbf257409a47d99ed23de23e8c04908151ede2b58966842738441098e128f67131c27e8b64897b38e42588a4314de12f215ec72713790ace7318e65057a0aca3b3cdeb148612f43c5876596d638423aec7c113311d6e70886891c2501b60368bd686671ca40668332847b2f7c11e4723802a00343b8466f920619ba30ec97f0e462a4a14fcbdd15221d72074c0e910da0a7a1b8c011001e0dc2161c61d058518ae50e82c28c3f187430f4361943a187a163c361058d0afe1b082be846708cc315475784663d622f1c2331ead0aa615485e284d309a42f1473d9d0e2882191ce1d064506060c08bda8e2f2d0c5ef450590c61412212c42517bd050e0a18bde882310445ef417382e62f7a24dc49b17bd1c564c88bdc8b2703542c940db81b61d6a24ac021003a125236dc4df031e167c3e646cb90b21eca351c6db10b51a0e3658bdc8ccf1f7c3ab434589c60d12319c97f0ecd04d65028134851f0a3c536409b80e6026a016c197005918a622a8789162d182e4668100831b0db43054189831a06240fb44bd917212f2305c18d14e915de2bb8fd88beb248442b88f6895f39b42f7428f895e275212fc25f051d17b64678206812f025c5eb45dd9356326c4d145bd879a12b2212c363084916d65d98b8116f1158e088825680db2f6c6188775078621cc018806f00da039229cc97d08aa1abc4cb85c68a5b3cd4542452787661e9228ec2df12891446136826689972b342708266896f064c53044af848a39b2235c149147911a641a8bde872f25f4005838305f60e5a231c0d9155911265d98b2b1226158a1e1c18b07e21a9a1cdc87b0f550e5e3fd82dc81b324a406c4317898a03dc22342f188160a4a16acd8f023a3632166cabf10450a4e2968c190a4d0a1637d894284e3253c4f089aa84cf2eec4b4423d898208f41cb42458a12393a108c4c50925075e05582fd01f9061613383a2828713142484133858a3f42095cb1b17bd033e6b18deb17220f3400284ae817f3cac79689db14e1012e46e8a8480833c7c5b2403980722f6c110403980722eec0948157030a075c0f9821117be01042da85c112fa171c5988529171a14dc05f803902522d140ab8211177601044be81850b8e2cc4294851f17be07cc02540bf97ae04ac0c4818d03ca309413981c1006e07f420584b50b7a2fa41588316808300e41088bdf019e091402083e707c624da020cbbb10d62f5c5a2851f15922b2c0948157030a07cc0eb897d07062cec44a8b2b164617fc2f68529171a0fd44f5874b0a6e14e42ad814302661cac26280bb05be07f424880bf008200dc12b81c1013a205a099c55b168a22545dd886b124223dc1668133098a0b7c5da81fc848b00e45dd821117be033c0c2824517ae2d141388b3112fa2c5a138c3e302ae1fac3b8424582520912099cb950daa1acc0bc8357066e2ac2067c03912422d145dd82110a3e2f7c0948157030a21ac54c88a911ee08b448388fb098a04cc0c9819704e625f41c18b3b112a2c8c2ff85fb0a522e343a5853703fa03ec45383570fa6273400180ad0bba29f406783c30e3104ce01c8b451776084428f8acb15922f7c49084c50252055c0c2822d11522a6412283d312fa0e0c59d8b310bfe14a45c68a5b157614dc1138b8b0eca1c640668133078509162628b45176225f4598838284231fdc01c41f382ae16ac2fb852483af17cc2ac8526830b2d1456687f70a3d04ae5eb8157039207ec09581fe809725f45dd85c71662055c4548185098a075c0c4818d03ca30940f382730382095c02581fc83af055c45181c903f6075c0ed84ca830b25f45498b36829729b41e48e6c82532eec5a28abf0fee147a093c03103ed))) (q (ReplayFast.packedGroup 6 0x23c4b0475582ae070a39fc86b16dd17be34388d3148d12f65ef84a307a60e2a20dc2f3083512b633b83ec87bb0f744e843cd9aca2f5c6bd87e10979097e14b84cd1c0a2e9415683cd095a38e4258825f14de17ba39bc59f0b71164e3c4859304051cce59983ee867f102c19f85528b3709b456f43938b360e4a1dbc97d076d192604586488cff248c435867e8e1f0e9c31647018dca221a173c2e70e1d1b2654c86c881af035c12e46b995321a641b2467f9206264a320c2fd17b513d643584f48c530824136462390c225aa2e5c2b504b906a67e6837f0f1d06860d481a0856b0ae415a82048b93043c26e45b582c224122c4c08b01c914fe4988aee834306840fb453d80aa13244f483ba8a6325e43d245279e2e189c3118f2b1e5a276c79189ed12ae245c244ce6d0e790ade46288c3056d0ac65668b1283fb255c406405980b208b20f9c7bd0f5a1cda04bcbd70e52025a094c7010b31030e5dd88f280b3122402c8527177607cc5038a0508aa030c598897d0b8d030e02c8b450912149c0f989791402281c5028bdf01862f5c22a8bbb12fa147c436826c8187055c2e0845517762d144be851f0252108c5668b8d0be617dc29483f10a6e030c0e0803703fa13120f9cb4509122eec5ed886b00b200e430d85c112a61f5443c85ff159a2b2456581570526277c0f98bdf0aba156c4be8b3b0c52064415e8bd70d4e2304045825d056222b438945278b76016227dc9810705138600d8019003a1a9a25ccf3704650b364be82cc891301640c587c8888f19dc139800a88472ce458943ef92aa26921dccf1709fa2b121cbc157039109063c5821b90fa1d920a5cbdf093a12e424840a994a2211202cc0a900b2281c502867f0436052a10ec49d0a81086e5a28acd18be214c64d8876842f1274389414b815201645038b45140a2eec5ed897d04362ef4358867f13862f5c490882f11be2cc41d0814b006e085c0ab81c08437161c140414b80b228045ef8979098a07f452641458b3e055c44440c195321a3c1b240a9845e08b402c8bdf140228144bc8a07168a02a4566853f18be14f427184e504ca214c598828101f624dc0fb81570e7d02a602c80c112f2149c78b80a909fa28145038dfd1bd6359414b82ad168a09944be81451fce0e0c598814a828b01640608bd712f2161c48f88d0815301645a280a90b0e0a02060c059168a03041188a07140a2db45b48bb88153281c50282650151030602c8b450462030429f853d159a281c5028265140225e428f8b6109c62f7c5ed84c501f6111c33b8937015a082410187c109ee0bec16e40c180b22f7c06083b3111903061188fe700b2281c502826501822d146f58dfd17b63c5c4be84fd07062cc40a28d7b04a60ab40a5c059140225e40958f031cf237ac1358dfd1c0a0c8c5ed8e4d04d2391c72d812d175a255c144860f06c20fd47df837f1ebe3e04807814b02ae1494128414b9c72052c7e68a1b1c822bbc7a68b4d15e10516448811b81b2080a060c059140a281c5a2823104ca02a655f844280b30164116405d92fa1cca02cc4e117b616245ef890700ba2b346f5826b04d20a245ed89531c7239143078e4d1cb6403c5cd8b311fce3e042838dfd1c0a25d427184e50b5a13ec781822f0e9610c45dd8e790152030459885ad028a2f6c4a9900f173608bc3a58e791f022d141158771126e00c416e86870192027401882091e0637ac1358269051238e4722860f06c22a640ab8e4d1cb63f9c2838dfd1c0a2f6c4be84fd10a620543f98f170ada172431385cb043a046c25180911456097407389ad1272022402c89e1158d046e7a683a704362eb44ab8f231e6e178c08d8f5316ca3c7c7858aef02960ab41298b511af60904101414597b6254c5cd85b5201e1d2c2188bb71cf23e045a2822b0ee224dc16e82fb153216b45ed8b9b16623f9c4be8853028a0ecc1dc87af0f8e269418689b71376287c1f78264828b13f44be8f031c9a37ac13582691c72391472d8bdb1bfa38146b18297055a0c8c0968bad12ae052c5778f0b09120a2430783611e4a18841198b9b0a0e3c5c2b68f1f16ca1d5c08d8f531eaa3d343208a2b0c0a26b446e89e113ca1ae43aa8aa7028a081a054c36117ae359405482971e9a0ab4191814b025a2bbc5d68f0b12ae122479285e30c4208cc08d8f530ee213f45b28f1f1e2e0ecc1dc87e880bb2f6c2c484e11662241c5a2822f00ba1fdc5dd897d162d0176270858917be2f6c483853100ba07cc5cd8b310e9617fc1498b45072e2f5c0cb803105ba1a1c064809d177d0e5e1148bd704e60e5a1f7c6ff14cd09064ae8a72829738e47268bdb06461c240a5421b9ce22c0c41a411b9f7e18bc7b4889481532f5c2518675144e28ac3e783ff13022d3a02ec58917b62e6c2708b31120e2d1402e886b0fee2eec15e8b6f162e2614136405d845e13842c48bdf17b6241c29885ad00ba07cc7df8b9b166203043a585ff052615745be8b811e0639e47268deb04d609a45ed89531c72391472d8dfd1c0a358c14b82ad064604b45d689571c82395c0a58aef1e161224144860f06c23c94310823302ae403c7f38f81168a141c4be83830ff61fe416e877305f603242af822b04520d6405484b9153228ac4ce849906ca1f2c2e484910d3627a419b85cb07de1a1c425821d09ba046c10d40a99e9a) (q (ReplayFast.packedGroup 6 0x5dc10386e508d502564aa8b870f722afc571845303d2024c5eb803f012a1dfc0dd850d17bd02565c381ed12aa1ee455f8ae3036e114c0f486e5040e2ba40df8beb0dbe2f5c070809505d6114c4aa8b870f722afc57181b7040e05a41808593022229145b9822c82232e1c55f87b912aa2b8c0db820708a624245eb817515d208ec1168b730222119c16f411195120ebc5d188c30222246c00342eb97ae14345ef41ef957e2edc5bd81ef06a107b612681ed0ba907a60df8a3d110e07a40dd82ea8acb059c18c4453940a114c5038abf12fa08fc5948b411631114e5008bdf140a25e450384c502560cf4248898106f60de42558b3312aa0b8c364873317ae1a4427388810ca2218c11181f7014e171422986670f2d0ffe435894087bb065c4cf42f3829a139429442d797ba128c1c4425f85f6248416e41f386f20f8c19e413784be04dc3948bdf17ae128c16b82f3026e08243948bd7050e2f6c5cd81370e522f5c5ef84a3045a23b447a81f3194a2dd44bc814285af167c26f83f7092a0232143cbdf046a08dc32a87ce83e72f7c5eb83dd0cda1c6a09bc22d05e623b447388f111ea08845ed8b9b17be0a1c43c81f3026e25e41a7865105ae088c3e088c90aca13dc5688ad715b61be452a8a3f04561954172871b071616445eb84ab13910a1e179822117b62e6c12f88ed11ea167c26f83f707fe273c4f4822105e62f7c39b83ff0e4a239c47688f116820a1c113897d108a0b94269876f0d6e03fc16449cf946622a44e743ff97be137c2cf83f704be2f5c251808d065a156c52642f393a22f7c26283d306f60de412f859f09be0e8451683f7141e0bcc467425f84be2f5c01b8bdf09460ffa12fc19917be097c4fbc37b1501097e1158bdf04be0de44e8425f8b3e0664393872911ea07dc0a6825f114527d6251808c8bd70fdc2e744f58bfe17ac27a49ed8dfa11f42d449e997be1b6c1bd83790ee1277e024825693b70dec2b549d58caa0d4a4e9cc93135527465ef83a90989272654a83648f5307e40a981cc8edb279c3b6471989be1ea22b9c5730e32024c06f45e1845e17823eec3d30fb917862f08b6e8b9f081420585ce938f05b40b584f693871a6c1cc89aa937b1adc3d549bb977609b436b40bd816a02f429149858b3e0fda046cbd705be023410249778caa0cf24bac97713590a9626182a492d7054c0fc81c8926322044b447cd831e1f3238bcbdf04e61c5a35dc3c90f162f6a356c2030d5a1aea177c6b70d660bbc07e42a985523844134826b1bd630ac70948c38c322e7a0b1c10902c52226253888890432b745ee425f92fa24c2122c24504bd166e5dd859a8bcb1d042f247cb8e821f2a160c45511850a3e160828e8343068441046bd938e1af2199c0d50665229643088a490db03344c247ad92ea2f721bac96b17bd07c60f887ac81730dd405c475592061d523fac7f510d90a8e1518bdc91932ddc6508b708b4b16945ed43eb97b60fac2d4471f86ee1c7a15bc8c9056d11265c18448857b280c15e49b3803a006446b49b18046007c46b446f8fca11ba4d4c8d90cbd268e30b83f0871f14ac1c781c884f70d042a64163881609ec18c834102c60b7a4d0c37306ee1dd2499cb2f0fca0e0a03ccabf126500ae057802b00f1266649b88a2807702ac01d4991957e2992472cb4111c922965dd88a4881f17ec194840e931b0cc414940a981522f6c1104961924e0d623d0c9e70add1c4e250849903fd1a0625084990e25173e196829285370a6c0c3429d853a26321c7c8a30f410c7620c86ba8153295c054430797be258213ac7290d021a3c1c741f3941a282c0f9834e82df137c389831e8153173c4c8831d069e28341368a0b06aa09942b28bdf1fce28045ee80a906ea13041d440a985f61f045058a0d04ca25f45a0827502de0bbc05483068e6f137c1ba873692c30dd44b0499396822a0a2e7ca0117ba2f7c4c98991063a0d3c506826d14160d5413285650f820ea426989a30df213044cc897d05ba2d0449089a10b9d268e3e0899905ba24841838220934305bc419499983323f9a4c9c31d069e088c5ef8fe70caa08aa4c8cbdf1fce264418e834f0446195411540a98df202a24c8cfe70db51bbe172897d15ce1bba4c6c08f04b925de63589a8863b28045ee897912ee25841d484d3063926164c28455138525de7f38bdf06f208243b8431d8d622d0418e48cd85be0a9c46641c182ae1fc461281c092eb023c22d841692d7128c520487989ea329443c49659776221236bc7ed0dad258653b8bde92672c9c21740818102152219fc33f04090c26102832b061124c61368b2f1319247e43e88d68b6b081420585b487473ddc1d1490b97ae07e432f82df011b023407148938212224a207c157081d241e2cf8aa4920b01c4032844c90b321642b248f397ba242c20a48d59c82223c72e812c91a7007c00c80a105e61132468cb31165e0722461c4190d5d22fe260834b00d102e64c080b88b9717cc2e5430b93f603ea147c297099a38145d28e4306160a3c12f485f868e23522b0c85f0ac122b626489f4912b04e409f888291132a6c25181b490a71314139848a8963279c4b242458962091241ac10915c920860fb8655106d20366bd87e103351ef65eb8a9907bd1ece26f840b0ef51eb645f864e87733c0c1dc44ab895620823c7c8ff0bf6) (ReplayFast.packedGroup 6 0x14ce6fe8591033614ca2f1c22d08610f163ae83c50bc50f261e48a248b132f5c08485889323141c7af8f6292e727bc519495b921238e446a494b9e1621b21efc8ff07bd22b635b89728277162c09d85a48a3b131428e48998caa1b6a411c99117b91f1e2558334898f3c3426347b185562cb408b87648c9b252c32647138b3e228a021c043020511c625c87390465105e5ee81ff0e2611c420b4741852e1d046f545919bfa16423d5c75d0bc61ce649f8f1e8d6b3d345138f4e85070144141468f8d1e25322aacbdd140e208a29ec73717bd10de2cf84368a672cf440582ca886b09b443b442d8216277a191c4df149903fe5ed80ab185e21ca029c9810dad00be1f183e7005e226417a82dc805f170c1a583e900aa133c01782f500a603fc01783e900a60f4c5ee83e907ce0f8c566842d0aaa10d45ed88ad166e082411481f681ff2b345eb878d0a9e26e42ad84350e71014e5dd86b5137100be1f381670eee01540b3827303461eac0b3827312b600bc17a820907d20f940b58bdb06a221ac0b08bbb06960f4c5ee8055099e014c458812f0cd22b34136816917ae2d1c07f405397ba17fc4ad85c300aa14f44be866917ae2a6402986250bba1f1c1918a29143e14cc3d843239532014c3e381570a450a5e14b8ba50646272c156430987e60c224dfcb2d095d26f652188d7165926ae2de8a2510d226561e486849323128c32e497f85fa02ac08344658bf626fa22fc65f08be11940ff497380aa20aa4abc53b0f251a167268b2c87132f6c49084f680d72f741e983890d0a01ac102453f967a14fa4a6caa917b9251656c8ae106c9094e1298ba50646272c40b45918b22381419187411bd6205a399c60d0e651b963d586e48bc73ce42f147579e721d5a119cf390465250679b875684fb25cc13e48f392e63c92447c95704f921b64ab8f248e7b39bc39e48699cde2bba154c2a91c8920de1548e4685130aa4144426984d23912410c2691c8d17a6134828885570aac2f442cb8556390a14bc2970595133614b84cc84a7094c16541638216058a407c4a310411ed608987b48e5723cc44745db83ba176a1bac37517bd1ab61b689bc851f1cac3564245851e09123e8c83717bd1e8e11687a2875f1f445ef401380262f7a199cb85075d07ce0f98bde81a3034419945cd940e173232bc6fb10d2195a2f0cacd0bc1035606a886c8feb25fc3fa47b58f261ed440743ff977618e41ff48f5977626420ebc4c503ad1cce3078732910f25f443b48658c722192315c8871cf223d4723862b175a088448447338e6618aa42bcb41088513565668abf09a920de1b5841e806700cc0d1836d106d164612984cc89df2eec55f84ee860b2eec47e88570b221fb44548727060a1362497c16b137124265ed8e4d0a12114a47ac2891c8e183a3d4c5ad0f51083616f80e684172d2c105820d042923c65eb84b301c523b62cf81950b2d23162d381c8827304e40a08598918725ac16f45ed85ca274c2f6489797be131427347d5871e02dc292433b89be0de4192833a8f4708bc11087d517b518261bc837b0ee1181630c860916e509e605089051289004e009800d05b209e2296cb650a5a24fc3024327864e1492268cbdb12521f0426845cd90de17322f8c5f10f45223e20b841509560cc44d545f98bf212842c748878552206c6fe483d907a32044a643058f820c1243cc8c505422f6a438cf6f14fa3dc2433ca010c45218e0c587c8908b042c01b80e69063089c3d94803866226923ebc3dd0ee904a65cd81288fa313141f1833c8f9f01642cb47b197ba10fc2b8833115691e5e5ca8ac28eff04243d847618332267a3a0cdfd0a8a1752399c8d5175904b6447812d1cb6088472643cf964e252c1e7472589fe1fc2372c7d70ace2acc5eb46d197b60882364cbdf09561c32363c55b0aba0b7c262825711b61f42349c5af0b6e2fa2327c4df07e9189619889c28c43200c2f443d5888a080a13ec6210c4a24fc791427784ee09f407e42ad852e0ab20f8c9e513c607c41ea864e8ccf25f4422465192fa1c7230ec50f0a2e07222f7c1090142041a2f6c2e515ce1e5a20dc023003a106c5ee45db83b224ba2eace051749164649086928ae72f741e08a9b0ae50dd63bb8374842f12a410b450d91f221c2235c3470a99119e4178897106111665dd873e88a7396c738444d85aa2c12020cf1709fa0102209c06700e611321f7ce111c26212c4288bea87bf1b9c3b043cb90d62dda1d7c5ff14d6104a1a8c3d307ca0fa45ee8bbb0c350ce6566857d14d10cbe0ab88a2860318642ed42eb82ae0f2a171c7ff0c39093e565826d069e1b1a11fcbdd07a61a120f7c1f90d0d07b62ce82310b2d07ae347896e83d30c9419c41d58bfe04ba0dfc3df04d906ee10188670fe906de30b88a682ef2f5c00c801d006e17bc4ff408d87ee17ac010808c82eb0cbc5ee416987e2081209ec92505f624841418bda822316a409e84f6812b08bc4be86c917ae025454d8169012a2e1c22986c903de255455f82e312aa1ee457181bf132a06dc5488a9715362f5c08881750f721b94443890917d607545b9822c82eb081c574817509022424443880f01261b7c06f823f006200043b841698dfa1dfc1274111837e06dc0f581770bda120204acb8708a61b240f789550f722afc57186d107de1d0422c81b7012a))))) (q (q (q (ReplayFast.packedGroup 6 0x2eec0558b2f12fa171c5ef878d0a3900ce01988a517ae2f740198bdf005e185c5dd82fd0156131401e887300a625e45028a0710be1714058841308aa197c01d807b1392015402f81b7031200c40e24055915608140c5896a807713140b58055098a00ec254849080ab25fc024809b040a0c640f389ce80a700bc5ee8033007a2f7c26280ab17ae185c265818b142e08dc0db8011006207bc036403d97be131401780ab17ae185c5dd817500a625e4502885f016211540c5897d06720b7c4bf803c80a705d45ef8bd7098a00bc17e861702d604845dd84cb031608e44b483030a2218e420c82090ffe0a5419c803f07861a1c2f781db08561dd201ec04f0ee900ee30b816b0dda268c16f88cd0b821e32019c02f02420bf45ef803301fe131405582fd17ba2e2430b8bbb04920784058829b007609e2019cbdf098a00bc5ee8bd703ae013c019897910be1dd2019c2fd0d8e02ac26281010c2e05ac265803d13461bb418c88c30a3a17042d58187054e182a017c08700662f6c02d8053010e1fb45ed8861177600bc597847711522484338402f8066016c17a84cf00aa170c5eb80fd014e2f7c01786c702d20dd2029c7ed11fa21845dd892313e20ffc5eb8bdf00a6130418d40d581aa26ea0b4c4e50ac9016e043803317b604844308bdd171205a43378bdf00aa0bd402d81c682d32f745c487ed11fa2f6c5dd816907fe2f7c02981e10982122a0b4cbd717ba2e241a585c30fda21845dd8055099e0bd407e80ad014210b42058b2f08ee2b3456583ed0632186409789c71102239c4be867880b72eec3378055005e13041a585c31152014c2f189fb073e0eec3e989b902c2016a043c08711fe2f6c5dd88871152059e3fb85f4810f2f5c0c580331776015426782f517be1c7c2f78167032225f451887f70ce62d045668acb157e18e458b8b31068a0ce40b48087141d06460b38bd70066015426782f50bde2f7c5ee8191159a2b2c31c816882cf2f5c0198055099e0bd42f78bdf005e15e438f85c30d8e19dc18c878d02ce1d243bb81e903ed0646017871f17120d2c2e18861177627ec4dc80fb117e05840b38777095a19dc19f87b70a2e0642185cacb04da1064346403397b600cc4be8966849322a4565886117ba2e243738bdf086e03544a68881043e111409780ad0cc2013c11488a680672f6c5dd8033049223f43f683ff0cb509261248bdd17ae2eec0c584e112fa2f7c3fb833901220b5a124c03317b62eec12488fd0fda0ffc32d424997b600cc0ba8bdf17ae04845dd818b12fa0c2c3fb86731682237c21a83ff159a18e41888b230a8600fc4cb868711b227644eb81df03a612a424e834d15562a8c2a4861104910c2e0908bdb006625f45eb818b09c205d45c4892310c22eec205830b159a2b2c564863904da115435083390e920f0c0028619025e1c444bc85a90b3205b40568319168a016429c89d7016a2452185c97d177619ca0f0c3e507d222c20baca07050905a65ef84c512fa062c2708b8917b6248c4308bbb08161fdc19c8749078600141a08619025e25e444086a10e2216a42cc816d015a0c6422780b500b100ce0198bdf17ae2f741e98823045208ac33a87628067062c019403d898a20d45c48861025e132c0f083f100920e22019cb89006625f45eb8bdb024221845dd8bdf098a20d417a842d0d8e00f43f68b2f0cb6171c5668acb0f1a0c640b4816d0c3204bc44086790d22239c4f6403d97ae2f7c17a86c7085a131441a897d1776055c3fb867316820ce45668311040a07241a081df03a6153a019cbd717be00cc01e819f0e2d00f65eb817517be2f5c262883508360bd4363842d10c22eec5c48033007a16b41028341065629341798acd0cee09cc185441b89de198a1c4c1e70f1a081201ec03d0f510a2e27e828a860b0f4c262863482431acc09042578682156c2a5412182421fdc5ef84c50d6e21845dd81d705ea03f4056897d10522c4c5b18388810f021c16b41218d6e048412b8bdf0d7e0c145ed425782421fb435b886117762f5c5ef84c505ea095c20d86b717ae0bd443087ed1776095c5c4812f09960fc416f878d168a174220dcbdd07a6128c20d82df0926260459786d70b8e2b343c6412190c22eec4bd882711fe04843fb88f70e4e25f421a497b831621845eb89d117ba2f7c1e9841b098a1adc5dd87f70636260419c82df12f50ce64b58b310672171c3c6441b97ba0cb422b81d5083527465eb86b710c22eec5c484cb025e2f7c26281e111261fdc4e783c283cb399443c8e6283c321845c484cb025e0fc44e881890e6a1b1c0f281e10855274626280a70af214740f2878c939f25ac3c68b450621198e3318bd6904b13f43ae42c7916e0b1a091c3df02b50486091812111ed0e26412838884f309e4102497b85ea095a296c52d1ea524be111877688eb1c4423a82068e632d943ab434f869e2dd2380c7ed165e2eec58b43c5908e0f121efcf0b07bd16f659e85bc8d8b185c49746bf898a02ac35f45638eee1e921efc8f30f55071e34c8a990d8a158c1ef406b838e01aa330c0ad0e6105c65ee81710e0110de2628bde832300dc21b8037003a006c00c86a70cc2063c0c88b3108ed10de44387f7124a10dc36a464d92f619324e4cacd0afa2cc423b431196620c420cac1f7032a1ff24e1cb310b3e10ba191c40b0645) (q (ReplayFast.packedGroup 6 0xdfc0d442ab89be17ec0cd811705aa167c4b9424592aa2ccc35c40cb806a10a204dc0cb0742026a10dcd6317ae086c596416986b61b0208ac48910fa0aaa089ce391ac60c247208e5717ae091408981150d7605a2122ce390612390472b8dfd055a1d943d8824482d312340b44245848a113425742ab89121cf43c587651659086e3b482ab0f62045424641fd973216c207cce391bfa12bc10d82448197032c5ee801397be1df45ef849f066a004c1c583db0ee224dc11481fd01f20b72145cfcd08820e6a121cf170515032e04d842d16822c9c4be83830ff6267c216809b0e462f5c4be8b2716820e0c3fd83a502ae0b743b982f901961a6c0e185130a42169c2d58bdf17ba17ec1e98439023e1264225841481972d04166897d164e0e0c3fd82dd05f20e943b98bdb045e2ecc5db8bdd01962a7c21c40cb879e269c4a2836504ca07c41988ad301961efc2b488e310860eaa065c5ed086e169c2d5822f17b62f7c5ee85fb0de60f4c21c811f0b4a126420a861917d2090c06544378ff6055c2fd81c311460e5c5ed8bb3176e25f459389a7128a060c1b281f106622b4c22d8bdf044e102c2978677004e0f4c21b445b8d121bba225cbe9048617c221ccbdf07a6012221bc4c5067910b65ef8bdd0e4608a432a84c50751106e115866b075105260a485a48137026c117441387920f9204dc09b17ba17ec26b409b813608821f9c7f516822eec2cd87270d81026e04d8bdd020a2f5a1f5c62f1166146c1624105881e167c50d8331020a1a64597836517be12ac3b8837b06a504162fd84df0ef6167c24a8723081e055c0cc81c3071e1dc4113808f004e097415d806700e6137c5ed825f11da14d429b810512fa2d045ed856d0c0e0fac3df8650820b26bc4c5844a813708845ed897d16822f742fd8bd7074a055c39184130fee1fd44908bbb10ee0ac458b81ef084610d4454829107e60ca45ef88f7133224dc3aa85cf15761a6c113808f0f1e2304164877105ca026c03380250c4a1cac082875112f2195a209cdfd1ac60e946f582ad17ba3f9c7a784fd1e2e3c0c2668e3904d20a2418488d50c3e189c1d38e411cf22eb41f280ff01623d4c1bf8fcd1f7e08b47c083ed875a0bb21f2ce4d1cae2f6c512824113550c26266874085ff12dc43d42d39ebe0eb418441218242206a13bcfcd04ed0afe355856e84ef3efc1bf82fe82d72a9c0b542499e2e3c0c4c180b1073d06a67e08fdf035209dc1698249057d0f161bb827287873f9c16543bb898a20d21cfcf0b0146021c185439b82660b2a184c62d06110b667818f5f01623c2c1be8471010e0a9c16c426f849209ba1c8c4d309cd0e267f384ba80c325f40304387894e21ec24b437d89fa25021bac4fd09710c2628d837485fb16b418442d9855e0b62176c62f0fb20c2a165c63f05f90b167e082c505961e4413c82ec86eb056c16c434f84920afa19ccf1709fa189a020cf0300810c6e1538f630a360a6c16cc63b059e09e40ce826f1fbe0b62188c15b0617146c16782ff8c76067417ec2791fbe0bb615f82d989760922162c2c50c790b5e488863c859724447e942c79ed23dea153cf670c610a6e7b38f7a852b17a4309428d8c1a184a144c5e90c1d0a1e144860e84f3403c25f4277a01e0df2124d00f072108e625584908197032c3c24211801e1dc20fec00d0735046608c87b482031854080404980922f7a0fac2c717b507be2cf831083d31f944724095965202520f3c5a10bf103464c480d083af0f1401941c7852e0b2a090c1c70d8a25f45ef802f03ae2a9c0e3822d1776218409081e70c722b2c3fb86b3110a25845a088f912020e0c49e8997066e0a545c98b7f069d079e4be8876824308d426f8121002a06420ebc0a7038e08b45ef802f12a62f7411a81d705b215ac027848504ed075e0eb89db050d075e0e3822d005e254c4be83a512ce2f745ef84a30cba062c19683291216078c3ba41c797be00bc1168bdb12a62f7425183d3028506de4be820705ca1c0a0c8c59f0caa1f320c3c3a70c5d02c678180b082eb06f44d4416b8eda1c72020cf0b00823d4a042c031010905a615584ae82c72f7c1bc83ae82431b6c1bd8774805f00bc4f4410185fe0a9207fcf031e2e13f40fe40d581220b5a058cf0b0081029e32080fe810f3d7c32580871ecd028e7af86310c5a3d9c1d68f4d07bd021e4a087390ead0066010801f003227d45eb4053887221c4029406d9b1e1e7c6c6405f8fee2d045d0405b8fee0e1a02acd8f1b1a0b543cf8b2080a71d9c4244049898a1242019cf17108e2092017c0330d8a00ba01ec3e507d2196201dc21117bd00ce5dd8315007622944be803b006600bc5ef83d3007a028c22d8a150b8a0d3426987c2807b2eec01787f712fa01245eb818b0079012630b816b04ae268c5a28acd0a3d00f619c86a6807700cc5ef802f0c2e2eec35f8049060a07d43c68acd12fa19ca019cbdd006600ec01e866f0da100ee0198bdd0076281c029897d0c6626ea029c03b17be00bc4bc84c510be075c0278774807b04845dd8053140e00f432d405397be1fb45dd802f11fa131405582fd0242132c34c8b2f12fa03543de85c70202058a01ec7ed11520c2a01dc0330fda23f45ee802f0c2e05ac5dd803b05da196c4be863307fe26ec4a180ad051900ee017803317ba132c4d18bd70fda) (ReplayFast.packedGroup 6 0x20ac3e08881002620bc4278bbb0742055c0f781c90332221c0788b371af5036e5ed82208067001c1d08bd70136001c074803301b6173407540db97ae026c00380e90066036c5ef84c5115221ac6bd80f10d6e1ac41368445015a03f416440f1800e2f5c04d80eb057a001c3fb8b41124220ac7f38bd701362f7c1168dfd1ac62eec454895f1bd60ab40f7815706fe21ac7e68fbf1e2e38e41848e41099a09a446a828901d6111444f888b1c9a399472b821b022a3e0425782c30672211c16c8479035103ae5658ac90375036e3fb8bbb168222a44af81ef02ae21ac4908acb17be2c2457b81991576140c13688810bb2017423c81a880672f5c074800710d624845dd87f71682026c019867f0b9a036426c815703de06640e180f3023900ce003888701d2001c5dd809b10d62f5c5ef822d08622e6c7af8e391ac60c2472080eb1c9a395c6bd89210fee2d0478b84cd04d223541448dfd01b623844818deb02ae07bc0cc82ad15761c4c0e1821b022a0fec582869b05860ce4257884706ea18b4079814f0d6e1ac40b48b4103de3d7c7e6822d086218641bf8fbf041e0c147a6803302b60abc31d8fcd045a3efc7c08163059e03c40ce80b1020905a641987c1113a0f520a7c86b12421fdc5a0882b0f822274222831c81b72f5c00380e9124221ac3fb809b17be13140758bbb168223dc39481f301b61adc0788a9912fa0fcc58f8b3102ae066455d871303861a6c1388207044e0efc3d987c111022a2a06dcbd7000e1fdc074892110d62eec47b87270e52137c04d822d168220ac41787c1083222bc4408b1f151622c4598880702ae2ad43bd81990e26036c205839712b22be208ec69b058103ce0e1871309be2814545811d0a4903c626f84c506de1f4409581ab03da0e542b3877081d72f7c435892117761fdc5a084c5015608b4177881f086103a65ed822081970bbc415404b97762b2458488a90fc605a2009cb410fca20f2003c0eb029e032c5d98bb700962afc5a08bd701362e140098007029e032c5eb809b01d62ecc5db804b0026066c5ef8abf16822e1407487e508de10644c0821f140e1b7426283af15722b0449b877105b6097c356882f0cfa20ec4ab400788862a644aa8b2712fa1fec3f987f912de09842aa822d04be08bc440868f0e9a1d0c4f189e503e21e5c3a581b50ece001c1ab40eb97b6032c0258abf1682110c3fd899e8197053c04d8bd701e606e435580eb01e22d0457e8b1100ba20f4588819904be08a44178bab109e032a079c09b0026012c0a78bdf01e606645eb8b0f15fa091404d804b029e2f7c00980f30b46090a122c9f90d36055c2cf81c2848708a41158479117a07da0dcc199133e2f6a079cbd701e606644cf40f397b62c445db8bb3161e2bf45a080e9048a0dac0cc8b85045e08b414087970e96097c16e82290c321e6438b84c51572082437286ad080a03cc233867d07fa20ec1c0834d0a7611cc0dc8366829f012c0a78b410599053e04d804b029e2f7c116822b04521954140861a829f2f6c110411b835a0b72025c11b1cf238e46b183091c8237f4025814f04922f5c5a0809b0442090c5ed42499bd60ab41f28220829f004c7a68d63099a38e4134830911aa39e45d6873306720e9c5eb809b0236012c0a742439252173406c8419019d053e5a08fe704422f6c49485cd01b21064067814f0337055c2d688bb0461033e5a087e50daa201c1c1404b9cf238e46b183091c8237f45eb8d7b04422f6c7268e57033608846bd81571f02046c7f38fbf1ac6133471c8269061239e439988d5175a0ce40098f4d074e026c1d280cf009616b445d82308337066c1f2423197be11e43b8404b9e1a3c5c78f804b1ea600cc78183b906fe191416382cf045a08c428383ea84633d7c05186430a360e8c16241a991761dc20cdc19b144a0616036844c829f3f340198f17108e3e047df8f0301620cd47a985070c5e1f6428d82cf045a09da08dc14f09be2f7c04d8bd7030a137c5ef809b17ae058c08d8a990d322cbc4be89a506621dc4115823106f623b20c2c1990b3e055c117825f045608a419781c30caa0a042cb811d0461053e1108bda823b0cc434d81570b3e2d0454c897d0732269413884b115fe2bf457b8abb151620c4103411b97be131426f859d06d6126c09587d10356129416e81ed0b2e157c17482f9065616bc34986030be627bc295814f0e2e27dc15a887f061d04160c281a88027041408d8abf045a3e045ef809b170a2d047f38d63099a38e413483091cf21ccc46a8bad06723c5c7208dfd17ae004c082811b157e2d044be846e802737ac00982ad1e0613f42218a99164e25f4166898309721fec3f987f904c21b3c5db8bb305ba267c3b9888113c2279417c8bdb1c9a0f9411787a3122e3c2c05887971ebe028c04383ad087213141e98605023a0b3c1fc8499094228b42e2845705a20a2c07b88d7116635ec1218a9c82373f347c0811b020a0e9208dc1050bf6135c1bf8fbf1fce39e411682211ac6133471c8269061223545d68f171e06260c399833909fa12e46fe8deb055a2d0404d8e4117ae2f6c1f280b104920df43ef83ed1eaa0ee446e88910b9a046a19acf8106fe3efc116839e820b05cc5eb809b020a09140cc8a990b3e055c4be81c30d3625ba082c22117ae08bc08242d597be131420d41a99f7e))) (q (ReplayFast.packedGroup 6 0x11743ed4133859e0b4409982ca83532f7c2608aae8337358c6fe82ab01d105f65ed885d12fa2d046538449112207f4494826d03521a8c37d87bf16c6166412c89d9127a2a8c3978b2312ea05f43888695109a066a0d4cbdb10ba224413686a30df62d8c27b4191838e395a094cd63099a0c244108909175a03fc27e8f171e0639345ed8509052a0d8431383a71bfa3f9c1d283ed1bd63d4c1568129016103c65a08bdd0dce2e24078415997b621743598bd711222d045ee86e717121734078894d03161fcc3e088590f7607d40ac81a8831f2f74440868281fb22445c386e7110203f44b1894d0c0a1174228418d87b2233a08fcabf0c9a047a0b7c33d075225e4341414f970e2544505842682772f6c42e86e10f021bd445b86f10b0a11743e9406780ce2202094c0e90f0d047e132885681872f5c04b82bd0185045e1c6897d112229cc4ae850482032a7c21c40f997b61be445b85a481e32f7454c85cd08c503a66b1830917ae14cc59e8d8f1b1a045c3ce8764817f2f6c5eb86e1116e04ea053c3ad0fb1023e1d6862e80e712bc35d80f880d721e41eb40678f1207aa02bc86d0f55012e1fd862d1f7e0dfc05f80e88067012c0198bdf031a11e43b8404b8442029c035804b17ae00cc5ed85cd12fa0b8c21a8bdf09be08a40c8822a8097019c01980a717ba012c02b897d00e62b3443b4073844a053a033c0a7009625f40338acd10ed019e019806b17be029c0c58bdd0096015c0ab85fb00e62cc414886651146156c0c284a100cd01ce0538bbb009625f402d405797760c52025c0a7006601ac5eb8bdf02ae2f742fd84df0b76063c2cf81e70ef6261424a804b03f6019c080816f096a015a033c15717ba098c2fd8bdb124621ac1c781c9011e097403382bb00e603c41e9841709861712078c12917b5012e5dd8925009607a2053c03310c502862608777075101ae0dc806b12fa02845668876814302840df81f30066029c0dc806b01e2047c5eb8bdf098a2a644358bbb03160e5c10080210bb508060c583970bfe055c026865f06620fc41928555060218a43b840a1837e07cc01981b900d6047c5ef81570a56156c262815703160e3c05088c10d8506fe0dc806b177625f4598805a81e306e403581f3023e00cc4be8bbb01e22f7c26283d3145a06fc598805a83e700cc0dc806b01e22f7c1d28bdd07a613145168bbb12fa06fc598805a837f062c332832f0b1a286a078c03301e2029a08fcbd715322eec34c89030fda196c0f981be81e301ac08f81b901e22f5a0f9c97d0e022cbc13a414f8bf6055c5dd897d0fee2d040f78423065a0ca414e814e823f2f7c2628bdd0bf600cc0ab806b03722eec4be818b0fee2d041c1842311a20cb42ed406b80662f7c36d837906f61dc202bc55717ba17ec0fd8681023e05bc035818500ae13720ddc3d3098a08ac4bb41b98066218a0d4ca9912fa017417288d10f9608044a7899b040e066e3c186a90f4106262ce8322830b2f741e985fb0f5a08fc10241699ec613f4585414f83120e3a091c793105d045626483a8806700cc29e80068227249c48c84f8806700cc11640f192fa0af43fa843480670e940038bdf099205a4003814f0066141c7e68d63099a38e4134830911aa0a2472082211c9a395c0898dfd1bd60ab408a82c317ae3f9c0038f4d01e200cc500811317ae2e6c22c82bd15922b2c0dd40f19cf2033c13e83a701e2048c46e416997ba0ea41a283770ee1053e5ef84c907520d141bb8770824722442e6822f09a21f7c10140f19f020dfc7df8f0d11e61eac1768f5301e2191a08ec2fb1159044e5ed8220820b08ac3b88677064d03ce1d6811d17b903ae71c86f711d604744de40e98eba0c42067ce39061239046fe8deb055a0f92051cb01137d01562d682428067001c02a800717ae08845ed80330b9a24a435e80cf000e08845ed803312522f5c2e686bd1682036471c8d63061239047268e57099a09a446a82891bfa37ac15681150586028c3fa8434814739e4209827d02ae1acc116837f1f022d047af8fe71f7e066c0898f0b1532224407e88f308e2080c4db80a3129226b47e684b10f962cc418587fb020a057c7a683fb024501565ee8723133a08a2019c3a5044208b41bf8fe70066358c2668e3904d20c2446a828904422f6c7268d7b01d20b0c00381570226223c0758f0b11e611c4116837f16823f9c6fe87f7177607bc7e681051e9a055c0898f811ebe3efc6b18bd707be028c185815b023a01546f58d7b1f023d7c7df82a705a60c6c1858f4d1ea6056c37b88eb11ae179c78680f2806739e47e68dfd1ac637ac1568157099a38e4134830911aa0a245ed8e4d1af603a41618e411cae3e040038fbf0826237413e8f0d11e611c4079803281e300b411840eb9c7235ec7268dfd1ac637ac15680eb0612390472b8bdb17ae12bc078878b00da03e208ec1e5118e1a92089cbdf1e0610940958baf12260e72082c0d1087103f64488135040500ce1be803281e72f7c3238363084a04ac1d78b35073903c671c8deb1bfa358c156821b0612390472b84af10fa044a075cb2d1016086a074ce391ac60c247208e57099a09a446a8bd709121cf40c2862081b712244ca873c81a3100c50d409b90960eaa043c4c5117100ce7af8087054e0c2a003cbd7000e00cc068809b01b61fdc5a086ab1242) (q (ReplayFast.packedGroup 6 0xa1a063c837050d03162de80c387921a1443440c1859e056c14d80eb018102a628d80c280eb01d4280808e812f067416b8097015209ba061c15b0c760b3c04b819d01520d3a060c4c70a5a3d8a05fc4fd1615001e11680068163122412080da802f005c10840a99fbe0e22050cf0d11e5025e7f38278811f08cc1534087874e0a9a03ac2330c5d01b617e820080cf2eec3e4405585860ce2023c733067100ce7088e13042610ea003cbdf00ea00bc003806d00662f5c0238bbb0fee23fc2fa87270e5214442eb4047800e00cc42e802f08f201b45c485d70e96011c2d688bd0ee1011e01785ad02ae1f9409583e7126e2d040238771006a1ab40e6802d9082119a003cbdf00da019c0038abf10ee26245dd898706b600f4017812a800f021c0168007005e175c5eb84c50ba601b43738b8509b60f8c1f38937045e218c3b8825f06da2ae416d805516821f9448787b9107a20e423a400790c6001a043c22117b500b601784c509b60f8c016877080eb2f6c110406797be01d4036808700ce00bc1b58281011e00bc1b58bd715720a04262875f09b606ac26f81ec811f00cc003861b17760692043c02f06d60c1c1f385a3005a13cc2dc4075805e05ca036c02f17ba2f7c24f843880cf2f6c11040478f92067c5d581a30f9100be110822d005e07cc02381eb17b6011c0f98bd7037625f44b3404b9776059a017c22d008e2f5c0f982c904422f6c01788a516821fdc4be8bbb0fea23fc0b3896712422f7c09b88a9098a2f7413389310502088c3e0865510561adc2bc4047845a088402381f30096254c5ed404784422f5c11781f3008e012c033806d00ea3f3427e8f171cf23c0c6b184cd074a37ac14b882105120d84313895b175a260c25c8d7b1fce218c6fe82ad01d21e1c058833480eb2f6c4be844917be2e243738a9912aa01e41308b27157e215c36580c1176e11f4440874b0f2e258c04383ab0f8a02b448d80c706921b8c408814680db08840238bd700962d044be822f03e62f7c5ed817d1252131407e815907a610e41fc85c501ee034416e87fb0b01019e5eb81f300962f7c2628a9904a2092c114822b0caa0a040b782d50ebe167c26f85248097012c5ef40578d621412025c22100ae3efc7a780471cf207cc5ed804b17362f741178bd71f0203e41bf886300ce015c5eb81f3008e012c5ed8f811f7e3d3c27e8f171cf23c0c7268d63099a142414a83610c4e0e9c5ee822f10c60c24410895b175a03fc047851b16822e6c03686d3022e22d448d892b1af616940cd878701623d4c05382cf17ae07cc023804b12fa112413b80a912a22dfc19b8a5f14c62772036c1f3008e012c5ed8bdd045e2e6c07c8b410cce181c1bc837b0ee1019e0338d7b1f9a04a2033cb4112fa045c0b5405783e62e1c5ed804b12a2283408f804b03e62e1c5ed8951141a011c4be8b9b045e06640a780f90d62264c12f86d2809708845ee83ad1ebe3d3c02384fd1e2e39e47818d63099a012c6f5829710420a241b08627074e18b44ad8bad01fe056c02b8fbf055e019c7f38f81059e09da033cbdd05a9015e5ee83d3098a012c6f58abf1f020dfc16a8fe710ae1fec5ee83ad1ebe011c7a78e791ac60a5c266882112b62eb407f815b17b613f478b8f0305120d8431383a70c5a07cc5eb8fcd145a04cc43a80b10f0e1f2412f8dfd055a2cf407488d70eca35ec1a0813a809708845ed81f317ae243c34c8bdd045e2cbc22487e512fa046408089a705ca1b8405f858b0f360eaa023c23d03fa012c50081f3008e025c5eb86e7045e030c5ef81eb04ce14445ed88a9049e15841a280ad14b1012e0fe81f3008e025c5eb823d17be0b2411788a5009608d411b82830eee06a2025cbbb171223fc5ed81670e4e22a44fd834b0a2224c40f080fb125e0a02023c22103e62f6c02381fd045a254a023c23d17be1cdc73c80a11af60314025804680a3014c27c891b1065012e6b184cd061220844ad8bad1bfa07cc781886d1e160e943c38deb055a03a2023ce791e0639346b184cd03e62f6c284829506c20314184882112b62eb444781fd17ae08bc03380a10e6e35ec03a8f4d074e3e046fe8fcd1fce3d7c0238f0b0f0e14cc0748d8f1b1a01b4156879d009604546f540479cf23c0c7268d63099a07cc5ed8509052a0d8406283091042256c5d6888f03fa2f5c117806701421cdc03a8f4d074e3e047e68fbf1fce0dfc22484c117123d7c02b82a70616056c7b78f71045208ac3bb888d067a18dc0d480510e96108449b80470f5e251c5cc846d00a61e7c4f382be822b1a644878b2f0fca0462033cb890d96019c09786830372258a062c18b0f9102860f98bdb03fa2f5c2e6889104da24a411581bf02b101d62608345022a10e41bb83f908061264203818d0fb624dc050825b0c221dcc03a80c481fb1734448826d0d9603f41e9818e80cf2a645038066840317ac2058b3110060a4a0fecbdf17ba08a411580a083eb3d7c1d6815a83772f7c11481ba83e700cc1d081f280a301440d441f383e6001c43141f392fa00cc55f8b2704522f7c115877703ea25f40198b2704522f7c1158777033207ca0fac8570ff607ce08a81a917ba014437241c7838e2dba0f5c86117762f5c5ee8b890dce025c4338a011192220c13688a914961ba20f3c22b0ca9071e6528b74837f2f7c11480a08373) (ReplayFast.packedGroup 6 0xa5c38480191c7103ee53c8a7b0eb503e6045810901c503d62fd87b281c3137c38c85b50f2901de26283d3146201da065c4691e05031e262833c81570eac37e40a583ae24fc3ae408d8eb204ba03dc07f02ba049c3434077856207bc0cd4063913602aa025cb31165e1faa00cc22d12fa012c4bc8bdf00321e941bb83730ee101663bc805917d1015e7b883fb142604c43458af301ea1772025cbdf0032015c260812100962f6c42e84e717ba2e243a586190696018c3fb8bbb124223d44b48303159a1cdc03b8193029a01ec5648bdb17762f740b98285051e00fc0e18b311682237a03dc07b03261fdc052816d02ba2d04499838301f220cc5988a09018d01ee2a380cb02da06045a0838301f20384419407780320d2c30c8bdf0119018e00c805700962f6c5ef84c109ce2f745c4834b10ba1d2c30c873701f6064c03d814d05ba01dc02c8b410a9a1524499855b0b7e00e419885190a2a143c30e82a3071e027410b858f00c62e9a07dc01900ae012c5ed8bdf0982139c5ee8b89069621743a586190119038624788d0819705340c987f7168215342a482c912660e0c2ad803911b62cc428a838e818f0ecc19f40a5869615342a482c90aba156c1d888e8812b1c341e28352811b2054030c273035203ec3bb40598b66155c18c405780962f6c4a98bdd17be006425183d30e19012e5ef8019046a012c139881480971e944d0403d86fe02a200cc22d02422d0478b8bdf1bfa063c284803d12421fdc5dd84fd12fa0e840f780191ebe012c5ee8f4d037e20dc06384c500c20d7c44382b11bd62b2456580951f020384781808d050225e450388810922052c02b82090d6212a4415816d025a187c313805910be1dd202cc7711c9a0dfc7e68fbf014a027c3bc83f500b21a9421580a90c2203fc01988cb091102365ef803d02420e8400c818f00962f745a08bbb00c20d7c3fb897d110e016c5918b2b01c23c0c7c08deb012a259c6b284c50fc20dfc7e68dfd037e031c41b8b891e9a3d7c7df892110ba1424311879713d602ac0288e4d1212023430f84890a4e0632046c121022e232c31c83ef154625f45a089650a1a24f2030cbdf098a00f40c7804b17ba2e2409087f716822eec0f7897d1242066426f883f02c602341f483e703c2188c5648af7019600f40c78bbb02422f7c0258bdd171202340f08af707d227ac42e879707ce20fc07e84ab00c103f61a986550451032e065819917ba2e244be812116822f7c1bd85870caa1dd40a689070e262aec01f86fd08fa0b941138895078e1c62065c5470b2e02ac02c8331143206d436f8056815702ac45080ca811b2f7c0b184c5067a0dec3b8406197ba25f43fb892111fa093403087990e8a05c427688011012220c0a383b680972f7c2518438803300f43fb8b4117760e840f7897d031e2f7c4a98bdd094602345ef818f12a62f7401e8121074204dc02588ff003206643fb8b41177607bc490885d0d3a05dc2518b9b12fa137c2f5840b187e13d41798979141628340b4865512da015c11b86ea811b259c1588a310bf60232070c12b07ce054a01ec18f10ba3c5c5ef81211bfa39e427e803d0fca1fec3fc87f305ba1dcc17c889717ba3d340df89531712220441b862b025a3d7c390874b1f9a189c5d686191f0203f41f183e706fe054c07f81010b56169c10a80a91f7e1a0c5ef83e7098a148427f85130072154c18c8341086601dc45380310d0e067407040fd9f0239e40908dfd031e225c0df8837007a1fec0968bad09fa3c5c31586270ff21fcc5ee8fcd110221745c4872112a63d7c7a68bdf04be131416e82f90ee61f944be81430296136c00584a90956110407f8acd11622bec0788fbf0152082c07e869e833b01fc16f4153894e0bfc1a940fd842a054c46240f192aa142c27f8600807b25f45a08bdf007a24cc1c18b3101e20f8c08040f186fe25f40908b41007a0e0c5938fbf1f02063c44b8bdd12a63d7c27e8f17037e18ac3138f4d1cf22f7c0d58dfd106e24245d684c509b603fc78189331bd602545958b231c9a14240788bb700a23f3405440f1810e146c78b80971f9a0b3c054829b1ede3dc437b8f63150e1d9407e8b0a80a30144640819e812b37f415680f1102d00f60c7889717be2f74262897d168206643d3883f02c6097c3b982f903760fa401e8afd03aa0d4c2a3859f09be085c0ce8bdf02421b2c4aa8095038a203a01ec18f112e2f740cc8bdf037621743d382f90ee6058c01e84df03aa0d4c10b819c838b2d3c3f781c483ab0dec3b841bf86121644078cd6501e235ea0ddcbdf02c6131419e837b0ee106e65a0826d10b60c620d5c7d704fe0ebc1f180a51399067e02880530f7e20bc35583fa833b09443bd419b87ee28b44da81d51465015e5a0805702bd064655f88570c11063e5ed8220831b03fc054417d874205f43fd899e82fb2afc5a083a10ec2110a054c70f015105ce4328bbb0dad05be7e68fbf06fe06741e1416b96e605a64bc871a82cf1c3c0acc3df0a36056c0a7c2cf012f3f341bf809682770cc42ef41338df21652097cf5f1e9a05a414d412982da1c6208fc8d10e5a1bf208ec40b131904662cf81570faa1dea08bcd7b0b2237f440681911016232a08ac6210fc1040612587eb0ee103f629f875881f3224c08e88da81d7246c1c240e98fb2264416340d18552)))) (q (q (ReplayFast.packedGroup 6 0x3e41f783cd0186028426380c10e62023c7a6851b01e9014e00380191c720e941108e4d0e121fdc73c87fb12fa01e40ab8fbf1e062d047af80731c72088472687090fee39e43f987f911021fec03c8fbf1e063d7c0038619159a2d5457a805302ae131404884a307a617ec469825d108a0c1403680890e59014e7a6874700a501ce49d87eb0386005c01f8f4d04e2014a031cbdd0122128c1e985fb04ba21140c2802d0112065c0f140538182031451286bb0eb500f67c08f03000e006471c8dfd01a20aa400f83a51bd6000c6bd825311aa187c40b8b9b168213140318e4d0e1202c44478f5f173225f41c18b2b1646014403c81ef02ae1fac00b8f4d0e1e147c5aa8b6305623efc1168c8d007a2a6428d8097059e056c1ef80530662253c526855b0b06028a01ecf031c7237f406882a9074a37ac12988d50c3e223c384897d00f23efc00387e116823d7c6b28077022a3d3401e4053880215543a7873b157a09b200bc017143500f6387807302b100b65ee8823002f0ca43b84003968203644948007003e0e946f5897d09fa3c0c00c8e391bfa0aa4068822d17363d7c646802d15460e447c08bdd1e9a000c03c8fbf02ae005c114822b010a158a00bcf17002e1fe43fd87f71102267c114822b1cf239341b08627088e1fac4e18b371aca0a5c15680cf11aa1c2401e4017803e0e94003897d02ae24a43598b41191a147c0f782b10706119c5b187eb16462cac1ab801702f209cc1ff800a807b02c40604003800608a411585630109000e7818007003238e46fe80d1177639e41b082a9003e0e946f5826b173200b45518b9517660fbc2ea88d5175a223c5cd83911e9a2f747c08b41045a3d7c7e680ff00062c9c5918afb1f7e014401e4003803e25f45a08383000e08ac1148b61177624a400f83a512fa32340ab807d000e00641148bbb003e0e943fd82dd1e0638e46fe80d11cf20d841548deb04d62e640168aa3172a2ecc1f785d511aa2eb44478b6117360e445ee8f8112521acc4be8b41045a3d7c64686190b56000c7df84ff0a261484005803904e615442a9803102da0d34343882d01362762001c15706fe3d3407f8bdd12521acc4be8b41000e3f3405480530dee23ac001870513ce102c102834d023e01fc10580c90a9501f63f58446805b24a43598007003e0e944be84fd1e06006471c8dfd055203445a0822d17363d7c7e68b99005a3efc1bf815701323c5c3e1893d0eda05fc48b807d12fa2d0449e86b3003e001c43b8bbb0fee2d8c5aa805b0cf60d744c788970bbd01f673c807d06c20f9c1f183d30c4e24dc3b88bdd1e9a267c3f58e4d1662114c5d680ff013a2ecc7c08052813b2d0449486b312fa007c1168b9b1ebe3f3464688df1f021bec05485fd07f501f64be8929000e323403e8acd16c6002a03ec97d003e2e6c03e8b410c3202747c084fd01323c5c00380191c7237f40688f031cf20d84313897d168224f44f1876d003e0e94016837f1f7e2e6c49486b31bd609ac154822d1ebe3f345cc8b9517660fbc2ea88d5175a014c44b409d96261fec16e831680a72f747a680ff01520fec0298aec813302143d2837706e61dc2042c3e3000e1dc440a402d800e007c1d2897d168201e455f83a117662d845a984430ff60b74114802d18aa0f4c1398bdd006225543438573102a25f403e89290d662d0430c893d0eda0eac425882d0f7e0ff407b402d800e2d0400f8abf088608ac1d083a50ff625f403c8b61164e24a4646800b005a1c6c1a98bdd095603c203ec34d06961f0a016c25b00621c92011cbdd094608a41a981e6803f2f7c0038117097a08ac00f859f000e06640ab8b9b0452186403e80070452008c36d859f0332137c2cb8b45177608b46468adf16aa00b419e84c480fb0654451834707c60cec10280690989008e003819904561b6c12f859f09be165c5a2897d045208b4646802316c62d54016800a8047001c0cc822b05ba008c2cf84df0b2e0e4c0ab82291736186403e85ff16a61dec0f485590a6e06540e4811907c6027403484b50d2501f6003819904561b6c12f859f09be165c5a28bdd12fa08a41168c8d005a002c140402d82ae167c0cc83e907c609cc390819500621fa40e686b70059008e003897d033208b46468bdf00462f7c003810080472f745c28955164e055c011837b06f21dc2011c35300460fa41a8872109e2222416e859f0db60bec55d4023867a131200fc0ab0b3e193c198807d0fca001c00f801b0f6617fc0428bdd004608ec0cc8b99172a18645ef883f04be25f4597809916c606d44448a91152e0d4c1c0858701c1026603e8007107e2cbc4be80ab0332097c2cf864f06621f945a0801f00361ecc2ff84df010a2f7411d8c8d163e02645dd8b610e3206d4005858710a902ae0428bdd00fa001c11d8b2712aa25f45ef8b85157e1f940f4819116c222241a9409982da05845a087e504be07a40758833176620140554085800e08a41158bdf09462752040c57d0af60c6203ec619000e05440cc808500fa01fc2be857b039602040188126810b001c1158151033202640cc80070afa15ec2158551010a1dc204cc7eb039213cc3b8809908d5049e1a387708243022412e411786f60de43b8410187a6128c02440c192960294043851b0182025a07acfbf146207d407a814e815725f459780aa81fb) (q (ReplayFast.packedGroup 6 0x9ea032c13f0291018618f852b0a5217fc09d404d936600640ab80210116172c03e807f045a002401c8b01129e08845ed80031c221da45ef8061009a019403888c10bfe17dc1178b75006625e426185c4809b38443b4854500fa01fc00480211602253c01c81570116089c036804d00d6089c172406b8bba00fc0e180e516620172030cbdf0116089c0ab849d096a1184092841101c61374036804d130210243e5404d97be08ac045822702ae1fec0c98197036206cc49b827301ca0004271834712fa2d04172851f018e131451c8acb013e01a44408a53146d0026030807d140205ec3b482e102ae00647098e1110962144648809d00c201f454c8a9b0012022c03780e28013018403e8a971c263844428884b045a2a441908a0100fe05ec46b848f000a01ac05188d7009a02dc7098e11091e018403e8851109608b404d8219152e2a441908a0101322b3454b8a9106422a6454d81570bfe2df45ae852b090224e40de85ab0012150414c409996ea08ba026c06100fa2a5c7098e1110a2212c1168a910642324454c8a9b140205ec3b482e1013601fc2a289b3009a022c477825511ae123c5be8005090201ac59f80990a3e2b34178404d9402055c07180df00de06f40d8804d14a61782026cb79159a0132051cb7916fa120459f851f0131027604e88ef16fa08842408bdb12560d6204ec25d0bfe1e8a04cc8111026088404c4061813a01f4500817b0ed20b8404d815700fe01842b883c10662253c4a4820716021b6413280a300fe2d0428f40a38ab62b342948b31062501862ff85450136055c0308baf0b5a0412030c5ff0136055c05180ab0a8a055c05187eb045a01f42ff809d02f61da4170801913660cc421f809304ba08bc11080830ee22f6c5658b55064a0adc46b8b010b4a1bfc3c4806104e102ae2928c5d0a45028e2ff809d02f601f43b482e102ae08b400c89b31c2206f459880a3066210fc049825d045e08840418bdb15962d5415b89390b4a1d9437f88c104da1e2424380e4814701f42ff809d1402026c03f801912fa2cc470881bd02ae1da40bd89b3085e2b34149840b0ab6089c04588c116021b34072874f03050276116807d1402026c0ab801902f626c44d98e11012211942fd822f01061e8c5ed825d159a2d5415b85cf0b4a230437f826d0412005c5ef81bd0946039a04dc07f16820b3204cc13317b50256158829080ff15143b4807d045208ac03f8bdf0caa0a0203fc22d04422f6c0018083159a08bc0cc807f16ea17fc1758157028a167c08c8a53007e089c4be833115ee0f42047c9c1016a0cca03fc22d00fd023620782290e46065203ec00700fa2f7a03fc22f044201fc0e3408997be0d4c208808509520b9c26185c1145d02165ef835308222b3a041c22f044210c403fc00317b501f64d889b301aa2f7203cc00300f101ee435800316e901e61aa8b7480ef003400a877080e72d044be8b1880d70a840358bda80db2a644784063807e1d3c0724061807e1d3c2c440538e9e1772028c0030e7d012600183ca808b2eb413e81668087020c09040278382055c0138677048d00f67a68f5f010e3f347df837f0a3602a40b780f3059e2894046401f84d22354229891f0ba9000e00f83a51f022f7c5cd8f5f045a007c0018deb04d6001c00c8e3904d20a240c58fcd0c3208a411582211c9a010c25584a7094625f47818bdd1e9a0dfc01e84e1007e00c406e896f04e21dc413980490cee35947df85830e6a03f422984890aba102c30f888f121a22fc0c6403d800600f45ef8043000e25f4254822b0452062c30c80450d0e014c0108341038201241f88b31159a1f9c12b81cf03a219a423d82a500a1014e5cd800303162f7c02186870c3208a411580450cbe014c0038bdf0086000c10486191736007c01e8229045601142518bdd12fa197c04583bb00c211ec0348905069a039409a85cd04da24d2030c00703ba19a2029c771068e01a4262405188be1f4a022c007093a12a40c5801918aa0f8c139847f05ee247402281570d0e07e40ff81db03a217cc12b8749056a2d7a024c67707e1010e1148bdf0086014402440438086007c443405180062b3430c83f1000e055c0c58c5507a609cc5ee820900621fac136868703f205d42e68b568087000c40d403d8316019a01ccbdf094e2ea2001c00700062f7c25383530ef9000e5ef801f074a25f45a08b9b191a1864001803d17762d846538b5300a2110c3fc87fb0fe608a4115825f000e225c5ee895502ae1314223801100621fac27f85130a42002c01c83190aa601ec1a6834108660b7c2c980430ca608142aa858880a33c0c00380191c7237f406882a9003e0e946f580031af6094c46a861f007a2eec73c8bad111e2e6c44b8f4d17ba3e045b08bb312fa2d041168f5f1f9a2e6464686191f7e0dfc02987fb0326065c1c18b2300a202a407f834b00c1014e7df837f00c612a444b8f4d1f02097c16e822904560be42238031102a1a1c07f805280c7055c44b8f4d1f02131424883e707c624dc16e82290ee20be404a80310fd603fc34385ab00a7082c054403d800e007c1d2801902ae018c4be801f00f23efc7818007003238e46fe80d105520e946f580031af6094c46a861f102e13f41168b9b1ebe2e645ca803d0fee088473c8e4d175a1c244478f8100a612ac5488a99152e) (ReplayFast.packedGroup 6 0x62c014404597ba0114016405f8fee0c4a02bc8fb17bd00b602f800700ae00b45ef405f800e2f74048805700622f7c2518823065a065c10680190bf6055c003809100860e940e5405797be0f4c5ee4053812a2c5a026c0070216043416f8109021e1c6402686030d250136010801d00d5011e2238bde8047008c5ef4045811a001a01ec00308b100ee4be8b2f070500ce44885cd0405006600c800680572f7c139803a803f2f6c3df8164802f00ac5008007008a25f45028a07006609945a0838316623c5c00f8e79003238e46fe82a91f0208b4004801712fa2814503826516822cbc1c140179bd61fac13585d511aa011c5d680391e062c9c00b8f4d01fe00f43848e4d044101165ef853106ee0dcc3b8401f808a001c5ef84690a6225e436483e11e9a1c34254849d14022f7c1a58bbb140a281c13280b91f7e0ddc1b989811e06001c00c8e391bfa03447c08f5f045a00241da83b3168219cc21a8315027a0ac435887f51bd6057c41581b91aca1dd4135805702da155c2ad8309055a39342a4801f0b7a036c59686110c3e223c0b382b3095d01165dd8a01000e006471c8dfd055203445028a0704ca3e047af822d001225f45a0867300b610d402f8fcd166208243588fbf06fe175c18a8b2316561fd46f58d65002e0c241568f4d11aa16f406d805501fe02a47b881131422057c02b40338056281450380331776001c5ef897d0ce62b2c02d8b3108aa2d0415883150382062c01f88d10d5e07640ef81d30d8e0c62019c02b140e28144be826516820e941c18b310ed6062c0ec839680570a045ef837b06f21dc2004cbdf001208ac0158655045100ae0158765000e2f7c0198979003238443ad8157011600141098e13043226cc24584c30b960212019c1570a8a00ac3b28bdf0456001c00481990116084c7098e110432006401985ff0cda097415c87fd0b3e13ac04285b70b2d00ce116822117b6000c117874a8013001c0048bdf09ce1312004c0451e06272c00380191c7203441168009177639e41b08ca7176e2ecc0158765011621f43ad82a91c222f747a6894f00c6065c0d881af04422f6c726800308a62eb4447803317ba253c5db8bb31c26384442588510bfe2d645be88c107de120407289f300a60a7a019c03301f60182019c57316ce25e45008771068e01343b2808b0dee1d6c0028f8117be26cc7df837f0b9601f4248806909521274308803280c700ac3ad804517ba253c7a68f031396001c00c8e3901a208b40048bbb1cf20d846538bb7176615143b2808b10fa1bdc7098e11109621443b482a9133e08bc5ed8e4d0006114c5d6888f009a3efc0ab837f00c62f7c6538f8112f228045028a0704ca25f45a0807d163208e41728b311469018e3a587970bfe0fbc24088c113e60a7c03185dc809b2c9c5c2807f16e500ae015822711ae2f7c2a280070bf62f7402681990ffa167c110822904561dc432a84eb064a1f3a026c02b0bf62f742ff822d1c263844425885100122eec5d98bb70a7601344aa8b2700e21c542b984810362020a026cfbf008a3c0c4e58007003238e40688bdf045a00245dd8e7906c205ec3b4802b0bf62f741fd8f4d1366089c2bb81570bfe235c35d8f81055208bc1108bdb1c9a000c229874b175a25e45008071111e2cc4025807d0ee20cf419280af009a2932015c22711ae2f7c00389b1136601bc0158545000e06643fe811909d21dc2015c02b0122128c196841c805726cc113806f02ae02640158e131c22212c116800917662f744288bb70a762eec11388d706620c94047877116b62d4c5be819707ba120416e857505f604e204cc0991c2600246538bbb02ae001c0cb83dd00960b745ed822f05f6000c0888811103225f458c4099881a1dc203ecf5f00f900ae0228f031396001c00c8e3901a22f7c1168009177639e41b08e131c22212c5d98bdd10a22edc29d817b0ed20fec7a689b3044e01bc2bb8fbf11ae1aec7c082a916c22d9c4bc8a011ebe01c459882211c9a114c5d6888f068201f45ed854500de055c11388d7017a2f7c003817b003226cc11c84910916113c05685a5056e050406b843f04561fc4198802b0a4901f62608fcd031901c60048ca700fd01be0378071013201c45ee895500de0664117822900fa2f7c32a822a80fb01f41104099845a00246538b2717ba05f45ed800300fe1d2c117408f97ba177c2b984810362020e4cf822f0f2e2f6a03fca05140e0994039407d97ba2f6c001825f02720d4c54d843d027e0ef2038c06f045201c4004800717be08bc1168b0717761d8403b8bdb0caa000c0b5407180122c9c65380710ff6215a038c22d0012329c5dd80071c26267c16e822f17b60bec001811102d6204440c84fa80df089c46b8bdf000e2e145358bdd09460f4c047406194fe0fba026c9b30815011600380388013001c4d9804d013608b403f806f08162b34383854517be3e047098e11091e1aec46b80091ebe055c4e580191c720aa4068817b0ed201f41fd822117b639340018453008a25f45a08341159a055c4bc8a0711be2cc414880b30a5217cc2fb80b50176184401984b5093a1722022c0711662012c26a80171e063d3430f8bdb02ae3efc598829100c217fc54c807b1aca39e4067804480e32f6c4be8b4111be0c4c437881110260442037c22d00fa020a035cacd0816))) (q (q (ReplayFast.packedGroup 5 0x205c6b285cd1af500760038023002e2f6c002806f002a2f7c4be89c315922d040f787f900f22e042ff80191662017c3fd82dd05f238e46fe82a9001237ac13585d512b639e45d680d10b5a3c0c30f8acb003e09f4114877304be237c10f822f159a16ac2d381571f7e000c10a801d004a225c00340259e9a00a400c8e390552002413585d512b62eb40688f030c3e09f402d8bdb002e01bc7df8e4d0b9a0174012402980563d7c37f892d06b216940b6881d0c9207c4014876f043a0d2c02c402b803238e4154800904d617544ad8bad01a2187c13e8bdb002e01bc7df8e4d1f0201fa012c4c701060abc03a8f81059d007e72680191c7200246fe8deb04d617543848bdb0186033c40b8d65006635ea00ec0071e0612cc35a8f8107be016c28d8075059e018c0208777102a00aa00ac00517b6018440d4011808201a2007c007098a09cc3b88015070d001600281630ee100360b18770800b001400e8bdf000e0044007800d06f6068406989c4803b001c00281ad17be0dec00e800501da046c5dd8007000a2f7c1bd80ef083e12a40d680ed02361adc5ed825f002e01445a087fd068605b4026401d8ace034c4e2400597be001c0d687fd00462f6c1178017000600145c2806a800b001c01f8025035a27dc00284a7003a1dfc1024005800e00fc0278bdb035a097c35b802306f613145a0834302da08bc001801f004a1f744fb80170f8e2cbc00281ad13ee0cc44a78065044e06da032c40b01020c8a002c6b906ca03942c48697012608142ba800500ca081a01fc1ad17b6097c0038371004613141bd87c7035a159c01f8b2f06ca25545ed8003061a253c19889f7045e2d040438753036e089c010857b0645021e5ed80ad0206041c37d86f50d660bd43858122805b01dc32a8bde8047001c02b8bdc802f008c0168157002d008e0118157002d008e011800680930124013406180920182042c83f000d00865ed8003044e04a4088401d804200741958188810702fc05080a500c50126116804880f708b403d4079845a01e203fc22d018101f611680a880eb08b404b4071845a05ba01ec22d00790146116805080df08b430d406b845a1d2a01ac22d16dd00c65ba822c805f00c401a802e80d30b3c031c0e9014e2f7202ecd7b1c72205c5968a43079a079435d805c80c30e9401340558586223c0658054809300b45dd8abf170a012202dc3df030d01163988074806f021c28081868053001c01b811d169d009e5ef822d008a055c00b802904422f6c5dd807b0bfe0144566805b0456062c114800702ae2cc4148802703f615642ab808880b700a44be8229177608ac44c805a8053) (ReplayFast.packedGroup 4 0x2cc44be85c70f1900760d28bdb002e005403783a5004d00560008bdb1776019c0d280150456068c0d3803b168a15740b0867706310056024881a801f001c40a8770800b001c5ef83e306d2293a000c00700022cc40118157009600140ab822b0cee294c5ef82290ee2027c429400597b6000c00b806b045d0006003800500022eec73c80191c7200546fe82a90012003c6f5826b0baa256c5d68f8117be329c7e680d10046005c5ed800312fa225c03980551e9a1fec3f9822f00ee097c16e8229007201ac17c8b851f7e0dfc0ab8047005e1fac40a86870b5603fc105803700fa146c7af80710fbe0b3c00f804100c5003e00283a4800300141d2800717be055c00e87eb0002009425b800e804b2f6c00b80030062001c002801516822f7c0158bb9159a0994011801d004a25f45ed801700de055c2ff897114a608ac0144031806208ba000c0010ee100ae0038023000a00545ef801d004a2f6c00b806f02ae1fac4be8b410006087c066886f0cee01e401a85ff12e2294c57a802980a602dc16f8029000e055c3f58193126e027c429402984be2aec00381570fe20e3c113808b05ca01b42f24025800e2f6c00b81570fd625f45a0805f0626237c3fd822f043e097c1148046803b00144be8deb17b6008c00a8b411bfa2cc446f801d055a)) (q (ReplayFast.packedGroup 3 0x97c73c807700d628942ff894b001607dc007802f1e2e1a1c3ac8043008a1cc4048851b1e9a004200ec0070002004c00d81510fd6007427183f5013e214a00ec0070002004c0a887eb0ee1004600880708017001c00b83e309c6002a002c151000a2ebc3b8401b802e2f6c0018b8500d608ba009c007000208ec00b897d165e0e94114802d00262e144aa888906a5004e00d83a517b6000400b8003045e01ac2ff84df002627ba00dc0850749004e2628015074a2cbc4be8bdb00261f945a08001003608ec2c0857f0af6097c3e3822f0042120a00ac001002e2f6c00a806f02aa007401e807b159a17fc2ae87f70a56) (ReplayFast.packedGroup 2 0x11080070002015c5ee400197be004c0008145005e0032000c229000e3e0400a80010026006c27e897d1f7e393400c8e39118e0a346fe82a908a600246f5826b0baa1c2424482c31682005c5ed8003000a3c0c447801d16620e0c3fd87f7045e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808400400a0000000800000000000040000a0008000001828200084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808400400a0000000800000000000040000a0008000001828200084000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808400400a0000000800000000000040000a0008000001828200084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 45, 51, 53, 59, 60, 87, 101, 103, 122, 175, 205, 207, 218, 230, 235, 243] 0x808400400a0000000800000000000040000a0008000001828200084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ false
    have hv : Q7.OrbitH7.ext p d 25 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
