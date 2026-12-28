import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14e86c)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xe61ac31823) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023846f8d9)) (.fork (leaf 0x13225c4a889) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21dc39867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1d22a452889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18e31461883)) (.fork (leaf 0xda1ac2682d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d239c64869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c6a899)) (.fork (leaf 0x15626c45883) (leaf 0x128820))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x181efc2a8)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe21a433865) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da39462865)) (.fork (leaf 0x1422744d88d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1aa34c62895)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12581a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a232462889)) (.fork (leaf 0x1e61ec3a873) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227448821) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1a22c448889) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1518f2)) (leaf 0x1722d454839)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1d639c71863)) (.fork (leaf 0x1762744d893) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43a869) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762bc5588b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xde19c2782f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x15e27c4888f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x85)) (.fork (leaf 0x1e22c457831) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2b5)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d61bc35863) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x14622c41803) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1de2fc588af) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a2b452825) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xbe15c0f817)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16fed829e)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xda1a432845) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22844c889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e234466851)) (.fork (leaf 0xee1cc33837) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d62bc568ab) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21bc3584f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2744888d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622bc56831) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1887092ac)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xf21a432829) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2844e895) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2c4578ab) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c62cc51883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2644a893) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722d452895) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 54 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17aeee2a4)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ce1dc34867) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b627c4d893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622b45288d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1021c437831) (leaf 0x11b806))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14227c4e821) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f636c6985b)) (.fork (leaf 0x14224447889) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x6a054)) (.fork (leaf 0x1762d4598a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d897) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c63857)) (.fork (leaf 0x15226444809) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1de2bc5388f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19a3144684d)) (.fork (leaf 0xf21d439855) (leaf 0xc758730c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 57 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16ced229c)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ca1b432863) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x202384688a1)) (.fork (leaf 0x1422644a889) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc2b837) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1b43284d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x10e1e9)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b899)) (.fork (leaf 0x15a2744688b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023f4768dd)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1857032aa)) (leaf 0x1822f45689d)) (.fork (leaf 0x1d21a433865) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ba2744d895) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea35462855)) (.fork (leaf 0x1021fc3d86f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d234464889)) (.fork (leaf 0xf61dc39863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15629451883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a625c49883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12222408809)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 53 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1776e75cc)) (leaf 0x1762cc5583b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae324638c3)) (.fork (leaf 0x10c16f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1d638c5586b)) (.fork (leaf 0x14227c4e899) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c4d85b)) (.fork (leaf 0x10d18f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x5602c)) (.fork (leaf 0x16e2d4598a3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2bd)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61ec35863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c4b857)) (.fork (leaf 0x18628c41803) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2bc5582f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a23344684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e27c4c897) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x172ede2a0)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ca1d436865) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d6394718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ee1dc33857) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b45582b) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2744680d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023e470881)) (.fork (leaf 0x1822c457891) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18bf102ae)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422744681d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be3646b8c7)) (.fork (leaf 0x2022043f841) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x112a23)) (.fork (leaf 0x17e2c4578a7) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea2d452895) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b2354698c5)) (.fork (leaf 0xf61cc2d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2c45682d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19231c62889)) (.fork (leaf 0xee1d439833) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c22844e899) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2cc51833) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2023045e8a1)) (.fork (leaf 0xfa1b435865) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2844f88f) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623445883) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2bc4782f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ea1d439865) (leaf 0x120890))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722a453889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x15a29416825)) (.fork (leaf 0x16e2cc53897) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16bed029c)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd219431825) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846c8d1)) (.fork (leaf 0x1722644b889) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc39837) (leaf 0x121812))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22c454889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1a631461883)) (.fork (leaf 0xe21b43282d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x13a2444688b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023f47d8ed)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1558fa)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c32849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744d81d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea35469855)) (.fork (leaf 0x104a07) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1d232462889)) (.fork (leaf 0xea1cc29833) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844e821) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16625449883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc59893) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x176ee65ca)) (leaf 0x1722d44c839)) (.fork (leaf 0x390360680ca18822024) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6354698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x123896))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762bc5582b) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xfe1bc2782f) (leaf 0xb4561234))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63ac7186b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x15e27c4780f) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x87)) (.fork (leaf 0x10e1b1) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2b9)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c63857)) (.fork (leaf 0x14624c41803) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x2023e4748d9)) (.fork (leaf 0x15e2ac5382f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a23346288d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3546689d)) (.fork (leaf 0x13e2644b893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xee15c1b817)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x150870)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xd219422825) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x122894))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1e634c59873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc2782f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63b47586b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2023fc70881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15787e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21a432849) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1422744a81d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043f879) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b63346588b)) (.fork (leaf 0xf61cc31833) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744a893) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xda1341680d)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1538f6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ce1bc33863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3a472865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61cc3583b) (leaf 0x124898))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1da2c45688d) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1131c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb8569236))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c22844f899) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045f8b1)) (.fork (leaf 0xe21b435865) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be2844f897) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be35c4b857)) (.fork (leaf 0x1922a444809) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1de2fc5788f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1d439855) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x2023c4748b1)) (.fork (leaf 0x15229c52889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14f8ee)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ca19431825) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b22644a889) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234466851)) (.fork (leaf 0xfe1dc39837) (leaf 0xce595242))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762bc568ab) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a632c61883)) (.fork (leaf 0xda1942682d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13e25c4781f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44688b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622bc56891) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15687c)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d21c434865) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c71867)) (.fork (leaf 0x13a26c4681d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1cc31833) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c629451883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a62cc49883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x15222414809)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1528f4)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xde1a433827) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62744d81b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021c437869) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1822844f89d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b634c6585b)) (.fork (leaf 0x11318f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x5d03a)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x63e)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x15224444809) (leaf 0x12789e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1de2bc5582f) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3346288d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(finish h)⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x173ee02a0)) (leaf 0x1822e45b899)) (.fork (leaf 0x1ca1d432825) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b6354698c3)) (.fork (leaf 0x106a0b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762bc558a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1de1bc3584f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x13e2444788b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x20238460881)) (.fork (leaf 0x1e22c457891) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18ff1862e)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3646b897)) (.fork (leaf 0x2022043c841) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d636c6584b)) (.fork (leaf 0x1e61cc31833) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x13a2540e815)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1548f8)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1bc33827) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239452865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ba35469895)) (.fork (leaf 0x1f61ec3983b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15a2944682d) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b232463889)) (.fork (leaf 0xf61d439863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1822844e891) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16228448889) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc598a3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x202304588a1)) (.fork (leaf 0xda1ac3282d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13623c45883) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1d432855) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f63d479873)) (.fork (leaf 0x1622a452889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1141df)) (.fork (leaf 0x114197) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ee2dc59897) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14e8ec)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xda1a432863) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023846f8a1)) (.fork (leaf 0x1422644b889) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21dc39857) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x19631461883)) (.fork (leaf 0xe21b43284d) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c54869)) (.fork (leaf 0x1be27c4d897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15587a)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xf21a433865) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea39462865)) (.fork (leaf 0x17a2844e89b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1aa34c62855)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12589a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b232462889)) (.fork (leaf 0xea1cc31833) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844e821) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x340580a012223846010) (leaf 0x12c828))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x176ee62a2)) (leaf 0x1f22e45a899)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635469853)) (.fork (leaf 0x1021e434859) (leaf 0x123816))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d62ec578ab) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa33462845)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11a804))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be36c6985b)) (.fork (leaf 0x15e27c4788b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2b7)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c63897)) (.fork (leaf 0x18622c41803) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15e2ac5388f) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da344668c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2744a815) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1706d929e)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xea1a432825) (leaf 0xda19426845))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233448851)) (.fork (leaf 0xee1cc2b837) (leaf 0x122814))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b45582b) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44888d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c4578a9) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d21e434865) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ba2844e895) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043f87d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622bc5588f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61cc31853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da394668ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x153876)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ce1a433827) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc3585b) (leaf 0x124818))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10d1c7)) (.fork (leaf 0x1021c434831) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1822844f899) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16224447889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x79072)) (.fork (leaf 0x1762d459893) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x118a2f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4b88f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x19226444809) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1f63cc758db)) (.fork (leaf 0x15e29c4782f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1d439865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1422741081d)) (.fork (leaf 0x17e2dc598a7) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14f86e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xca18c22825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644a889) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc39857) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1b43282d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x185703604)) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21a432829) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x10613d) (leaf 0x1d239c718c7)) (.fork (leaf 0x17a2744d88d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b86f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d236464889)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16629451883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16626c49883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1322240c809)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 54 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x152874)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc34867) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x1762744d81b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec3983b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021c43786d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14227c4e891) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b634c6589b)) (.fork (leaf 0x11218f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x5a034)) (.fork (leaf 0x16e2d459893) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2bf)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae34c63857)) (.fork (leaf 0x13224444809) (leaf 0x12781e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e2ac4782f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1da374668c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc658523e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce19431843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1736df2a0)) (leaf 0x1722dc5a839)) (.fork (leaf 0xea19422825) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xae15429813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d62b45588b) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be3746d8cb)) (.fork (leaf 0x19a2b44680d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023c470881)) (.fork (leaf 0x1822c457831) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18c7112ae)) (leaf 0x1822fc5789f)) (.fork (leaf 0x10c169) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2844e81d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x2022043c861) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1622bc5388f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d636c6588b)) (.fork (leaf 0xe618c29833) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xba1540e815)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x154878)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ce1bc33847) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239462865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1f61ec3985b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45288d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a232463889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422744c821) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1a224446889) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62d459893) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023045c8b1)) (.fork (leaf 0xda1ac3284d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4781f) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15623445883) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21d432855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d22a453889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x111197) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2cc53837) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16c6d129c)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xda19431845) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22644b889) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc33857) (leaf 0x121892))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1d22e454889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1c631461883)) (.fork (leaf 0xe21b42682d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x13e26c4781f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2444688b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x184f022aa)) (leaf 0x1822f45a89d)) (.fork (leaf 0xd219c32829) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17a2744d895) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3646a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b234464889)) (.fork (leaf 0x1e61d439833) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14e29451883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a625449883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x18620c21803)) (.fork (leaf 0x17a2d4598a5) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 53 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1776e72a2)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62744d88b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10e1c5)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1d638c6586b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x4f01e)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2bb)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3646b857)) (.fork (leaf 0x18624c41803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2bc5588f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da3446688d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11f80e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3746689d)) (.fork (leaf 0x16e2644b893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1508f0)) (leaf 0x1722dc5a899)) (.fork (leaf 0xea1b432845) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d6394718c3)) (.fork (leaf 0x13e2744d893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae354698c3)) (.fork (leaf 0xee19c2b837) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xae15429843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62ec568ab) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1be27c4781f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23646a859)) (.fork (leaf 0x15a2744680d) (leaf 0x129822))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x2023e478881)) (.fork (leaf 0x1622bc54831) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1578fe)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21a432829) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ce38c63867)) (.fork (leaf 0x17a2844e88d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043f861) (leaf 0x12681c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc5582f) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d63346588b)) (.fork (leaf 0x1e61ec39863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744a893) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17def42a6)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ce19c31827) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3a472865)) (.fork (leaf 0x17627c4d81b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c69893)) (.fork (leaf 0x1f61ec3986b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622b44682d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1181c7)) (.fork (leaf 0xf61dc3a873) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1822844e899) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224446889) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023045f8a1)) (.fork (leaf 0xe21b43582d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14227c4b81f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x11e23445883) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f63cc7587b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1cc32855) (leaf 0x120810))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023c4688b1)) (.fork (leaf 0x1622a453889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c4f85f)) (.fork (leaf 0x16e27c4b817) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xda19416825)) (.fork (leaf 0x17e2dc59837) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16f6d729e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea1b434865) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1e639c728e3)) (.fork (leaf 0x1722844c889) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc33857) (leaf 0xced96242))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f63cc71873)) (.fork (leaf 0x15e2b45588b) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c634c61883)) (.fork (leaf 0xfa1b42682d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1be2fc4f897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23646a859)) (.fork (leaf 0x15a2744888d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1568fc)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xf21a432849) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17a2744d81d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622bc558a7) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1662ac51883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x19222424809)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17a6ed2a4)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1bc34867) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x17627c4d893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1ec3983b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1021c437851) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f636c6989b)) (.fork (leaf 0x12223c46889) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x6704e)) (.fork (leaf 0x16e2d459833) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c63897)) (.fork (leaf 0x19224444809) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e2bc5382f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da3346284d)) (.fork (leaf 0xf21d439865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16e27c4b893) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2e45b837) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x151872)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d639c718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1d62bc558a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3384f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x5)) (.fork (leaf 0x1622bc48831) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b3)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744681d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3646b857)) (.fork (leaf 0x12622c41803) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17e2c45788f) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a2334658c5)) (.fork (leaf 0x1e61cc29833) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1816fb2a8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1422744d895) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea354698c5)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1da2b45282d) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d232463889)) (.fork (leaf 0xf61d439853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844e891) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a228448889) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc59893) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43582d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2844f81f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15623c45883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ea1d432855) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722a452889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1181df)) (.fork (leaf 0x117197) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x325455a43558f161e3c5df43539fca11247f3434797521d7c3b38744868b26245df4341a076073481e433d96961bc4402433b8c46199219bc71115790416082813d03650cd63bd8c650ef90cce4258baa8663041c0d9432997521d0c632874085ff109460a842682db05b40d942b985722ec217ac93503450bbe5d782ed18320bea176c2ff175d0bae44b88f885d32ea42ca8acd0e850b9e16182bd03410b965d485930f1a1d2a16fc1b90f6e1b5c36942dd8dda1dea165c1b90dae1c5436942c986fe0dec0d842c7944628940d142c5832608a215dc3e909d90ade4be82b68573057c4a882b7930206ca15ac11d023e06c2159cb3b165a13a2158c51309c10abe48b891b03450ab627082ab865a0cac0d0415f976225340af895085530c8c19081a0854f4174836420b84163aea151c20b1d710a861058eb68533082c75a429584163aca080c1011b9d0a4e0808dcc851704046e5427b8202372213cc1011b8d07560ea8dc084ef07546df427583aa36f2139c1d51b7509c60ea8db883b307646d1426f83b23682136c1d91b3d09ae0ec8d9c84d307646cd42678016364a12ec1f91a79093e0fc8d3a848f07e469c424383f234da119c1eb1a3507c60f88d0a844f07c468441f383e633f20fdc1f319f5076e67681fb03b6337a112c1fb19b5088e5d288b084432e84452421f974a169a10ecba70132086e1e9810e84330ca40d042178dce1e0a10ac7890db61d22109c1b70bb224842e7421182262e9a107cecd1d9e08361538bae84173abc0008eb0841336943708da6840f204c40a8817103206cc485890f177d08165d38baf00ae0bfc0168112840309843788806804b2e9c0878025022907fe03f807883eb289c51481a283df2dcc55841ed9a2634540f4c5e3175507666cb81b91b3107566da86f31b6d074e6d28bf91b4d07466e88dd3030f061c3898ba88203370c0de8dc4814b360c6c08bf31aad002e0058d7d1ad9002e0ff80a503f234fc0fb8d3103ea34840f88d110202074c0ea81d903d20744005906b20d23282005c00b195d07460e88cbc83d307b466341d983d233520eac1d919c9074e0e98cf4820307bc68140a583f207dc0f581f103e6354c6aa8d411a8634f46968d2f1a4634746858cfd0202076c0ea8cdd19be336466680a5199504066768ce702022e9a0ffc1f903ee07ac6b38d691aae07f46a78d3d1a5e346c6898bdd1a2907f66ab8d4117d6350a0fdc1fb199206d466541fb83aa33320fccd33037634d20fbc1eb03ea347a0f5c1f703f207ac0ed81d519de33c46748cdd19be336466680a3199507e60f98cfe83ef07c468641f583ea07cc0f78d0083eb07c468741f399ee000c67c41f19a0a06dc68341ef83a607ac67941d383b2074c67141d983d2076466941e983da07a466241ed83da07bc8349067193d07be0058cac83db074465d41eb83a6076c67041d383b2074c66841d983d2076466141e983d207ac8339065193907ae0058caa83d3074465c41db83a6075466741d383b2074c66041d983b2076c83290631935076e0058ca883b3074465b41d583a632fc0ea81d920c2417c64b41d9801632920eac1d11965074e0e981d520c6418464c41d58016329a0e9ccb503a32e8c658400b973e328a004c0091876002a0e7c0091872002a0e6c009186e002a0e3c009186a002a0e1c0091852002a003c009181e002a002c005179e001a0dec005179a001a0ddc0051796001a001c0051792001a000c001178e000a0dcc001178a000a0dbc0011786000a0dac0011782000a0d9cba517422eea0d8cba3173e2ee20d1cba1174a2eda0d0cb9f17462ed20cfc00b172e00220c0cb91001505f657a800a82f328240054173940a002a0b8ca03001505be500800a82db232c003416b9192001a0b4c8c7000d057e461800682b323040034157917e001a0a6c8b9000d05264478002828f222400141459102000a0a1c707000d05063828006827f1c04003413d8dfe001a09dc6fd000d049e37d8006821b1be4003410b8dee001a084c613000d041e3088006820b183c00341038c1a001a07ec609000d03e6303800681eb181400340f38c06001a075c601000d03762e4800281b7170400340d98b7e001a06bc5bd000d03562dd800681a716e400340c98b6e001a05ec5b5000d02de2d98006815b16c400340ab8b5e001a054c5810005029e2be8002814b15e400140a38aee000a050c0070aea001204fc0070ae6001204ec0070ae20012046c0070ade0012045c0070ada0012044c0070ad60012042c0030ad20002040c0030aca000203ec0030ac6000203dc0030ac2000203bc0030abe000203ac54f001101ce2a6800880e3152c004406f8a460022036c521001101ae28f800880d312b4004406789560022032c3e30011018e15a800480b30aac002405384ea0022027c271001101361378008809305cc002404782e20012022c16f000900f609f8000807702a40024039814e001201bc0a5000900ce05180048063027c002402f80e60012016c071000900ae0378004805301ac002402780d20012012c0650009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x9d41078ed284eb1334770427389963bba105c20b04e613e474f427389a23ab2135c2a304d613e474e426b89a23aaa121c2a1048613e474d424389a23aa2113c299044e13e474c422789a23a9a112c225051607cc6d68274844b07446ec41fb83f609ec139826b1b5507ee0e88dd683db090c25e81ed044e07ec11284d28873265c21c42ad8a1e0ab22b7c5130559137e7b88f730912137a2b6c18505f915ae0db85d30b9d12be3c484ae89bb2cac5988b2d09ba10a2259c0010965052e0dc83ed02a2052a258cba90f1a12c2049c1b7015e024c03c44d996561362228c31909ee13aa223c1b7012e01e221bc447086d113e5358a6d08a2113a2b4c1b9031605940a5456795822b5c55b4215842a2ea2100c25704010cbe19782b08acb0dc460d83728ac70dd45f0836e8ac308ac5ff822e8abf2eac3f28c490fc5044e089811685bf289416f455d8fc22eaa2adc7df175515663f28baa800f001c43f45578e962ea21a4c3491761151e0008890839b07345b341cf839e151a2aac1bb0c29154e4a98bb084fb000413e455181362e942fc454f92a22ec22a6c0030b85152e0dc814a86970d2c5d8434d869a2ec21a8c35117610f960e183e48a9306f43844545836e01e22a1c1b5006906be0d78ba8835306a45d441ab83562ea20d6c1ad175115060dc86d285f30be45d7453f8e8e2ea229ec741175114ee3a48ba88a731d0c5d44537839e2e2a180c301175d0bde17b8bae801300245c945358fba2eaa088c111174d043e0878ba68a6706dc2e7426d80121542123cba90e222b343a341f384da091c6c580a51b1a2e9c6b68d711ab607cc6a080cd1a85091e1238d6c8a63095c11a452f9756178459686e10fb9069e0d38ba8859f0b3c16a81a08a5b21042f086688a5738143c88e068a5300242a84115822a2e9a10bc789042d149e4c68995177d0bee5d782f705f60a5c01681b08a4b2b7c291cab919022ac2269c4d319d5091e1238d74898b13148184521898a40ba0f6c1ed1a2d12f625e8d268a3f2eac2ef851b9756205c3f04519893e124c5de4511a0162b84806430b9e3e0c2c79042219cae206c72c414d97620a440a2814d044114267b889831ee5141e20989bd11aa068a280c8dd05a226f227dc79f03ca06cc00281b089f33a541308e9289cb399472b8c0b1cb1137e4c78bbe893b12745d744dd851e2ec226dcb27164a2efa26ccb2d16622ec4147842089af25fc4bd8bbe82f7126c0bd847289ab235c1bec58d11f10c4e38a871b034509861308ba685fb08ec1154267847608aa127c6f10ef508ce06480d911ed07f617e8bae83f30fbc23d842083ef06d42c141eb8e4e1c7c0d141d997561f9462e87e083ab248448e81a282332e9c1088be10231074e1be83791779040678f83131e41002e0e984d5020207540f88db303b2093c119800b03d607dc0fc8d931b2a07f41338d431b0618fc68a42679a3634bc1338d411b02348c07d8ba684cf34f46958d3b1aa2358c6b68d78846708cc6a58267014a357a127c267014a093c6b18d7b0016365226ac1d11bb9074e6f88def09aa377c0e98de089ab07c46d78277052609be0e88dda83e309bc26a82471af607c41278d6489ab36441238d751ad9091e0f88d611abe07f40f9c1db1a8d07c60ed82331a99076e12384d509ae07c40f984d303b5135e0f68d1889ab12f469444d3974e339c0308ce889a33a840038ea2899b3b6c0028edc89973ba446e8eea89933e841c98fa2898f40045679002898b40b427c902a898741340e7904e84bb41540049056849f08cc6a8825d097a07dc6964233849e130c0f68232898712f469544c197562cac36f87dc897f1bc442e880c897b348c04d8d24897336046c186c10d7606ca25bc8d50b1623e225ac1bb036112ce14e82cf04f912c62c7874a895f1b9c3c044ad89f22bec27544ab8fc62eaa254cfe5089a3f9a253c94b1761128e3ed8baa812302440d844899ee23dcc1c08997176108661928218890f2acc6358aba80b30dac02c8370890b285c50c81a289071d145d4447f80b60bda222c445088e06c223cc0b901760682237c40107fe0682235c909122606ca234cbb112a231ec4a94463845608d4606883c88b725345d8445989ee0fbc27644518d7a1afc5df444f94e229b45358a6f03661adc35c8bbe88973f945398fe68887264c4cc81b28883288455844399326263c4cc81b30f322efa21bc15305fd10b612d81770459069639c81ab17fa0692062cba7012a031408a436186320d82030c061175d107636186c5177d0bd649b82f48833233c0d14413926a233c4de44118c4624dc4de440f94ea29ec5df440b943e28740d1440785f62eba1f9ce0b1c410fae44b895287c722740d94117822e2e9a1f0c95517610f7e1f4836687bb114c5de41c7a02a071c80b416d81f205b212ac25504510e067b883811ee50f6e7f28fe715022a0c0d943d9836622744aa43d590d608421e2c31909cd044e5d38bdf02250efe3888ab68137026c5d343bd9e863d621ddcfad03863eba1cbd037072d0ed65d3825b02250e761fc84e08737308c274439987de138a1a0c34120810e5e1a0903e869f0d3c5d8439594da29ac5df439387aa2eba16fc70b0dda0b7a1c4c8d311f10d9e27b84ea82772ea43a2813b0e850d8627b84e4869f0d3460a834e86bf1e2c3c14359956e)) (q (ReplayFast.packedGroup 6 0x16c35946b596e6285459146b3807e150a358cc450ccd1abe5d888a30d5b178422d46ab959a0cda354cba915a61b7c19446a791f6056447c413d8a6a04f42ae46179756212c30b429f853e09f206ac0d901aa198a0abc15714b9012602481b08d4b3cfc320cf571ed2190232ec65d12010c3618681b08d472ea43c486db042a31042ab46a18f1206ca34fc1b903451a767ef85cb0c6e1a6e7f68fef06a63f547ec4699912a151a34bcbab102e177c0ed44fd89fa073a34acf5103f73d947bc41db9756156c62d855c814b076c05281fa8d273bfc78941d79c0a075c70346919ee20e447b9464d8c9a120a347c6e714ca05043c1468d9f923f62345c6490a7d198612786f10cc11a26702879f1c0d1a1e7178e368d0b2c245828ab08d0708341ba46818a3a27fa221cf7108863dca33fc0f901d6153a081c3e10206116a120c24104762ea456682148cfb0b4c16681a08cf7094411646798dae068a33bc23b02ee08b233ace050f2e381a339cebd05223afa338cebd11463afa11cc23f04722ef2336c6f115be093c330c0b70f0519062de85e50b7e3e342e082a10c81196640986588cbf2274480816907c1197662088fe8bff20542ff465b974e096c087465990322efa32bcf691ef9195612d818f045114f65d486490a79194e12b82288ca301a45de464d95822b2c5df464b8be62012123c2470c93316c241464795be093a320c5c51f8218dc31fcfcd0c733f747f646378afa13241a0857f04de0e5c149463595c60022319c23b085918c640b81b28c5f095c5d3462b959a1c4456f8ab48c3f1c2c38781a28c3b38dc725453d8a7a14fc1208187045918662c986188c372b3447d4619959a23ea30bc6db0a6918062c888fb0c020364622866a8c2b08a45fe822e81b7164c47d80db0905161e2c381f68c271b9440a880c824f050c093880c8c232b14450860f91f2035448043d997620ae415b85df07b1183615b81b3113a154a0bdc47d02f5182e5d888a11672116a304c49108e5181e2ca86058bc2212c33246038e221ca417e8ba8835f210c0d744ff967613fc5d845f79762177c2fb460181b2035433345ff8dd220320d7c70d107904e65d481a917ee06ba09bc139026e2ef22fdc58b03ed17e62c681f68bb32ec42ec8b390bef2ec4450845a8beb20fc38b883c8be32ec42ef855d0212153a2f7ca6f14e206ca2f5c3fd07f606822f4c0cb07960e7a0a4c4f709d9051e0a4814714b917967be8f7f07023d947a38f50850f0a14143845a8bc73f1c7ed45d39f8e3f5a14ccfbd1f320a622e7cf751f0d17367a68f668b5b3d347b0457b9e4a3cea107c20f1e1d15e677d8f0e89a33bec78a44cb89a2132a2bbce5d1ce515d672e8e788ae709c472345719c66391a27cce331c9909a61348e20836b06d46fe44cd9bca37f214ac1b51bed09ce6f28df6844f089c27c8f26844f083c2668f10841f083c1138273052a3b12107c20f1df9089e2b882270af63a2a2b8c5710af239d22b8c2790aee397a13cc2710aea3922138c2710ae638d2138c2690ae2388a134c1ff04f238320ffc1b504e237e20e8c1b700260aa40ff41b584d207446f34035801e00340da805b05ce00d22cbc39313f501e60db80b900fe01e227dc79703ba13ea28ec8730bfd131e57488b4898b2ba42d644c39706229a043c51d010d076e0ed859683f7076c6b881fb098e3622134c1db04d2130c6b941c7838e13122c0c1c70b0115f62be85808b973f8c7f945c99fc23fca2e3cfe31fe117167f08ff08b873f0c7e945c19f863f422dfcf91054516f67b78f828b773db47c145b99ede3e022dbcf6d1f0116d67a18f5a8b673c6c79845b19e3a3cc22d7cf1d1e6516ae1458f06841739fc10545a99d02082a2d3ce551cd116967298e688b47395473545a19c5238fa2cece2b1c81002e0058e188b37002c70b45979ae209a20edc59703b635222cbcd451ab90976822825c8527410c12e4277a08a4122137d043209107c60f88e00844b07c46ff400b83e2002c70141f3844a37a20f8c59704de0a4c13b81f303e236c22cbc2251bd9160e1128dea84bb411c12e4341a0720d02262d0290989160681384c48a434094290457fa04614820e3cfff038d15f67fe81c689a73fec26944c99ff2134a25ecff709790a8e7cf82a285433e7415043bb9f360eec2648fa687770eec7d944f99e1a13361078ef885173b2c145427b9d9209ea13acec704e9132e7618272841f0a5426584cd1d82083c76844cd899a3b7a265c4cb1dd9082e748820a84d73a3c13542439d1a090a268ce89044d0a562bd829509a23a1c27c8e9689a31344752457b9ce215e672d85779c8a15d671885739c3e15c670482799bea09c60e88de284d3361c0fd41d1898e074413c82711b52361413441d183a23752263cd6f098735146ac41ed99b207b2153ccd703d90976153825d0986414a12ec25d20b50a9e15384c709864142263c25d20b1071e0e39013098e40220e3c1c72039134e2699011098e401a269c1c7203512f625e900f098e401225ec1c720310a8e15184c91f550a8e1dd8fb685430a842648fa885430eec7da4299853213247d2429987763ec2145c28b0532083c76c4299899a3b9a145c4cb1de909ee13d828b041e3b5a145c4cd1dc909ee2658ef284eb09d413d820f1da909ee2668ee284eb132c778427384e6) (q (ReplayFast.packedGroup 6 0x207e3788adf14b91fa644f83e08e6b0eb45de466781fa1fa22d3c22b17da08c22d1c5a70b46395c72c8e4f1816390a2e1c7d509ee13aa07ec66701fa19922e0cf1f12223c82151c2a30b8509d615185c08487090c13a41f383e6384a338c1f11c29170e39a85c287771cd47e7428b87763dd47c5427b84f619c41458f08903b09ec782473784f63c0a1ddc3bb0e6d0a867c782a08fd70e045d884430f3a1e6426f4743819a2e9a359c0cd174d12764288baa85df0bbc24e4485890a1faa14fc015053d01f603e807711b61e420bec14102f917c62f88baa816302c435946038e46180a1b3ca1b14420d9a0e8c00d03a10b2e04282ca86430fec19045e788ae1d0a18bc3f1062e0a1425945d18f5617442f385329033061c4148228810707a45cf8082899b08242664813803e0064164480b872a113c42386689007098412b84389003236c46c81a28ffb2e9c08b8bed02211a9e56686a68ff3228456288f88fe717843f7446f88de09f23f7c8a11672255a3e0c62910ba1f040d744c19756178442584c08fdb3e3415045439442286c271405d80ba150a3f5c1a303d61bac3d487e4853f17ac14f47e98d4e06ca3f2c6d90a811f8e53788ad14c11f860ab81b28fbf2cdc29b47dd915a19b40d947db89c615143ea4539884610a40aa8acf0a711f5e16581a28fab0fd41fb81a08f0f2eac3c385348fa70f3c1cf42cb810201ec3d482ca8fa3030c06381a08b07160c2e047b98f721eec5de41ff83fe09a41f981d71be51f367bc87c78e6e3e241dd412982522e9a3e2cba700be0ed23dfc669187a19aa350c78d0d411ef66c18d8102522e9a3ddcf1f0b9e3c823dccf211e3e0c3c5d74311861e0c445de45cf86222eba14cc5cf05311ede49183191761106646a84188f6b138c61284e88f5f18f431d840a8f4b202c62f880889ff13fc5d547a3974e095c08a47758c4617543d587748f4305fc0c181a08f232b7c0f58ab08f0f31bc251406380c606c23c2ce430442392c73047179752165438b463f89921cd431f47799fda1322316c62d13791ab63568bb08eef24a449681a28eeb24b42f9853286430c8414082bd053d139673384e51c86392a3b9c3190a2611623b8c23117d208a23b7c5ef14c9101e5d781fd182e101a3b6c91f13791dae0d084790a851c3e387858903ed1d9e48f89bc8dc3030c3b243dd9fca3f9c25483dc83c7395c3908e5883532ea411d81a883bf077c0f18bbc82ab05543708ba88ecb02542a2474388aa06c454087428ec71cd47e6475b854a158a3acc09906dd0d36608834c8eaf17740d9475597620a343a54753821e2f9c088436f86e2305c1b7474b97620d445ed834a8d0722bc341474994ce3184530456b976219fc2b5449d880e0bb424e820d14b91d1e3da8b2d16451d16001838b03610fae5d883ea8e87000c0d94741915e151a39dcadf0d57234c35547398136045a013c02b004e06aa018c2110062043a012c6a5004a01640d841699202183c0b481b28d4b2e9c08e808f022911d623a860887570c5405f83c9075507967028e0703ba07940d84045834e01140d4469d8242048c5de439989ee0e62320c183034d18de0de81b28a23144434e42a78a223e5c1538f2f1e823ca435245bf8a223e5c15386408b57144431b45839f2e16fa14cc2a71f2e0a6225ec51109790eee7cb83ba841308242c144cb8ce2132a13ac67104e909ee338827a844b19c42d541f3841208920f6c20903e506d60f68209036907c610481f0841f07b41048671041d15ce10481ed0ae509e610481ed04f1089e0f682090ce2089c79d429583da082414a4269841207b413441ff841207b40ff40a5841207b40524271841207b41388e4c8b43002c2d0459d801616722bec5110af9071e28881c68b0314442c044d38a22134a264c5110991170e15385c28b830a9c2e042a19f2e0a82151cf971f260a8a39bc2a71f7d1cd61538fc08e5f188431281a28523228c1488bb08053069c01481ac8e5b062c0c681a08e572ec414783a7062a0d22392c193032a0682390c825104206ca38ecba707a60454108809500b606821c6c30507ca2ef21c2c385071a2ef238dc17f05f91c665a586f110191a565d88f4907021a5238bc84b0a711c5612b80b3045d1c4e0f6820903fe14ac1f9470b8c4e26f2182c305060e2ef2384cf0b175e3cb4797870786163c4c382cef71dfd1c0e1538f971f8a3c2c5d78f011e263cbc7a08f551ed23df47c682a11f823f3437f8fc91f7e0eec7c48f791eca3d4479f87019e523cac1858ef70af11bfe2888fdf0d36172c2c084c90dfb0d042bf83970df910e64038c6f100905f60be84388df70f2418a836a8b372b1455d400b8412166c37f8df30ce61bec00546ff844a002a339c1d71bbd0a9e7dc8a211f7508266d28da7054e08245d542a782aa2ea20f6c1ed0b320a9a338c6710ce62ec237ed04b04b91bee0f981f08c1b18345d846778166096c33b41598b1a13540ac88fa8df3061437bc49708e51bd62958de08dc72ec42ef8999094d0f7e28783de8da7063c0c88ab28c6702cc31946d19696286c59146cf85360dec2b146cd91261b2e455854682af055c53243ab87560e7a060c0c1017e26f232fc65f1761192e33686f10c9607aa31acb710c691b265d4878d048f1c4412342cb8346102c37782ca8d8f03b407083488d67) (ReplayFast.packedGroup 6 0x13fc0af88971066164447b866510de188c3788822904f1ea43d588888967235c23384b3093a169c5d344b397561784230806512461d0c3da832b06321af427f815f112e2e9c05987d1122219940dc8591034611de3d58832885702b4331438394f229fc5df41d991be068a032c8d71212118422e846508ce2b7c271839909c213fc27784f300e22eac2f08065175e118446b839909c613fc5d585e10e86117423384b3104e2e9c2d380b30fa212740dc866503b216442c5804303aa057a032c2fd0c2a08ac130804d093a1e1c0aa80650bc2234c230845d122a2d5c4608ba70c16109421589050de2200a032c50f16aa15ac37884390136244420588c314ca083451e842508ae2ebc5d3847707a62ef41b9838500ca0e0c0d880570ff92446313858b0cc9209e3a185e108c2119c3d487ab1112162c5d380b3104e1992444c8891217068c44b86bc921311841584907902e205430649058be62d4c4b1895d103e2a942058627138d23f603087fc8ad7178431187ab124215ac332861302be16440d948f78caa2e9a44dc89b0d59231654081b28cf708dc33d489987023d1a431cfd51fb2218a2bfc57f072d141624c830489d313bc28284e8912b13bc2798bbc90a3386c44c444b918a112a0ffce1b112a07fa288c8c50a211bfe46286fe854f214446282a68e07231442887028e27386c44a87128b7f23142df45ab918a16aa2bdc8510af516d642885b4877b21441de41b5912a06d2107c8951c36083a2b9c8951c3615ca13cc8951c3609e214ac895052909a644a8e1b04d1029644a80a487e7386c1f942719c36225413845a19c361682005ce1b001638a47204341918a0d021cbc8c5072d23ce4288f3e91d7386c71348e99c363892471c8511e8123862cc866491bf102c3778a5c91af2eac3d3884116f618a4391885d107907660ec855c919b13bc28184ea820b057c08246318dce29c44414043902a18c201ac043006921860a8854a8ca32d4c40f455d8aba157c27f886082bb05742a5410d8dce0434531813f0945050e5bd862910790436086814314c501b62128651084201b4212406b89de13ac0358428844f386c42888951e16089a37ec8c50b021bf2465ca1b0a4915d62ba824280772ea40258ba902a212340d3402d807600b403143d187a209b2464c5930365231e4698486918b40cc5aa90348b3b386c713859c89cb39442724233820a19a206cc23301b2320447f48c38a1e2d5440f45358b1219e2082c535020a1572460cbb1122a153a447cbb1113a223a45fc4f7063e138a45ec3270a261eca45dc31f073122e678f89091e411ece3d984e0916b1d8c7ee43618a260d82365c72703d6075436548b1959a0efa454cb7b114b1c8c29241f9851e07e218dc5770995025e14788a480f3025c18d8078914f095c3e88614914b13dc2144447834211e4155844691470dcc5f28374913322542958ba903ca1ef40ff477784ae032c30a454783461ddc2a3488b911622566a08d43019a2e9a1e2c5130789224e28983190b85224639b8f16911f2ec42f084a6911b234446b81a28f6730b427347b18f621ecc0d1488b814a35b2444c7b707322ec45d587a903a9221e55c8c83156d221656f8a0d156d209e24e88270b4d15a62f585689107298c63e8a648e6b0e8c39a4641975200fc32048818716264c31b487f8c4e17ea2b2c37f011e159243ec1550f0d21ee04c86ce80a3090c7308e76804f2e9c02880270ff921e63e38fc88d9f21e41b54437886e1b3a43ccc2106d921de34a87c68d9f0b243678371011e06c243ac6f114d104f628d813c90e705442104039869200e41a846718bc2255a0b3c1670295090e3388242899719c4265426b8ce209aa2d4c6710b51082e338820a841f19c410742278ce2089a438cb4b103d18de31b81b0822b2e9c0598125022921be2ae85350cc602b4082444b9faa0eec7ee85110b963f242d58fc508963fb242dcc950822216c4de44f589ea073a3d1cba701321e8a18ec31d12462ec2019c37500660daa18ac3a7062a0e7a436c5950cc921ae78c87088cb72e9c02f865a8fcb28643f248678a123d72343ce6509ca08843434865974e017c08c47218e422eaa431cfe91fd6112c7e285d2861b3f947f38a830bcd040678f8f2102020c3229dc557188214ea430c42102ab05545d5408d811a027c30647578eae2ec242fc0b3174d011e0fc847b008e10a23abc75705711fa65d8897d0fd107f65d7830117ae07f2235cf1f08d63c822a4c6db102a1e242a4485b8c4e07d242cc6ef0a811db65b988d30ed918be31786148da31eb4368485581320f2c1b546bd8f6a2eac27f84f70d591ade35b86bd07b519c6742849d1d0507c633881f110a637ea0f8c1f11c25214e7028e07180a37ca428cf371e6a0c744918bb08bcf3f942f38fe6874b0e7c1d883a51779212664189c08313234c5068adf158a2af2058c1890161211604d820d12ee0f4c1b545338bae14ca421c0cb174d076e5d58b2d0f5a076a41dc7d50a95075e6f084cd1752383c70881d71be609ca41cc1d5137920de3db89bc906b2d2c3d68b2b0d6920ce28f813d827a06ca418cb550a1e2972415c89703aa151a414c31903a60dca23bc4770c1120965a587ad0bfe18c4406482383d61dea410cf791ef614247ae85ac868b26141a2433595be0cd2030c061174d)))) (q (q (ReplayFast.packedGroup 6 0x3f9c2db85e508aa2a0c2c187ed106612e42cb442d9bc207b40f8859d11d638ec2d18e6f041635b405281d711d238dc2728e7b04d609ec40e8f0b1e2e16bc38488e30b6a2ebc311870b08163f147c28fd51eba2ea47fa849d0c8610b46c18df30f2e1c7c36585710aee132c380870311e63d1c7ab837507023da47f28fe70b6e179422a85830fda20cc2cbc763041e1bfa0c0c64d174d05c60b881810b2d26760bf8183133a1e8243cc45508511bfe37f873110f126ee1dd8fdc875f0f2415f83ae84a70f741298030846b08dc11a49ad8faa22fa4d3c9290aed269631189a38c4e102a066c17704b6169c30a849d019a19924cfc49d0f0d252e55889bd0e16188c20548f78c46189c47b441f884a30b420f48519aae37844a583f3000a21422f3cfd51eba1cc42d682a108961d8c1458fdd0d22172c2f38fed0b552676155878893372eac3d58623027a235e46b8664932f054c036498588f20bf24bcc0bf05f925ce789893892df234c4de493b879624ea4b0c387071e2ef24abc1c91be525560de81b092a707ac29149519cf609aa031c391110100be0178062929f383c474494d956a323c55841dd83ba06924a5cd571bc22ea41f981ff0cea12e24a4c17f02cd0a7e173829e928f0cb449d494589f6381a14fc2ab053e068249ccf2911e51db6359876c854f24e415349439cc224e249ec6231071084e3d582128e073f1438488e31eaa3d747b485bd0b063f54380870311e63dc47b9869106ea2664186493b812a0daa49ccf131cee090c77f4937958a28342cd8c6d156d24ce3988f690f8e16f42f285830fda112a498c7391fcd24be1f98e38925b290451f845a92530fcc2b8409185920242493c3c9175d243678f8f210b8224345df49259ee23dcc3488880923714841cb49138fda15dc22584cb0f8e15e42bd873091573c0478948819332220244fcf2911e63d4244cc70111e50c0e3308766852f2ebc14b830305d910b64de8ba70e8610b2419ce051c0e07940dd877e8b633d7472786871cf609ac39b8e4b1cc216c478b8e771e5a090c4718eff0b6a3c4c15347f1800a12e237ec76320421bf21bacf5d1eae1fc2048c37506e20a5c048481b9cee090a3fac3f31c72392a3f8cf690b7a17942c187ed0b8a1d8c37ecfdd1fda132437e47dd82662ef23c4c29d04f9166e506859a8ecf1a3c3f046398b8a1d8c31c85aa8e8f2d3c31a473988aa115c0d847319ea63d9441088991ef114d64508ac50a691ba63748a8314bd1a6659686d0875f0c9c1d780bf073d193604c87528c2f14bc2d645f1966e2ccc5df420f841e089c2bd855d86163bda2abcc4907b1150650d8b7516921d1a29ac6dd148d14be2bc857a8983225c3a044bb96a61f7440f4477912e11963d487ab0345118e44f8a4688bb1d4c5d340699cae206c72c404d845201341154065975601a40328ba908ba0b2c31381d488bb01a43118bab00ca2ea4230845d0596189c0d188970d7906be45681ae88bb2eac48f814881af035c3314149965a2dcc36840f797520d54326406980ca2ea4034884b175501a603480651752118422e8bab0bc22cb429a84c10a5e108423b8065175201a429a84c108c21174297842108ca119c5d380cb123e0f2c5d58b2d0bc2185c3888327097605241cf815f0be22dcc0d984630b1e03dc3024477923e2dcc3b38ba90c2e1c4454b84f7120617c423b453597561eb4034453391561a6223bc15f03650cce375854082772ea42ca8acd027506be5408a5e826f2ea43c486db0aad01ae5bd885d107901a60328ba900d2212c5d5406980ca2ea4230845d08ce06bc2998bab0bc211dc19989231242247427084e300d601c45aa84ff09e61e1c16586f102aa14d40ea84250c0a19bc38780690ee204dc5d38baf00c22fb440183d30e710cce5d580651752178423087b509fe1e1c36d84f70a9e057c2ae87110a6606bc199846715be1bc439886f10f6a13fc19384e116aa1fc43368261108608a2398c9bd152a240c41981b30fe2041c3fa87308fe317842a7815f0366010c33f8107100e19a4130877088ef11dc5d5455d89362eba299c0651752118422e846508ce2b7c5538aaf152e236c5d786f712061bc4299806508c22ea43da84ff122514ce5d585e10596085440081d50f5617442ae853303661fc40ab41af80ca2ea45bd885d035e1e9c5d54837864e20da199c06517520ccc4258baa8667246c0328ba906661184197871115be1ed415888bd06c213fc41b8bab152a178448182150a9e1e1c0af81b31066041c3fb87fb0e6319bc39887829237126c5d7447796722422199c06517520ccc0328ba908c22a5c557832f12061ed415884ff18462eac2f082cb02be11dc400491397561784484c6df0f0d2416065865292072ea43c6858f09051a06340859691ef12145d548df8c52194c5d347979be61e5a46bc0c90cd11f9638f86eb0fc922262c889028f2f0a543cb460b8bc2182a3f4c69103621e7e7b8838b1ee51e5e1f986f503fd1c067858baf1e023c4c38047459ee23dcc348874508851d5e3f487568eff1e5c3cf81b2815b02b433580ab01a61dfa056c0ad01ae1dfa437c84f108e2efa413c7bf0cd616640d34065975601945968b73123e1b42259c20f0af50196032892311ae11842338adf09660bf430a822b04c22eac24e85e112221ed418c86bd104e) (ReplayFast.packedGroup 6 0x8ec38a8ba682c72ea42898adf0f660cb419587a1033209540b18ba6833338b45d5888b03ae23a471b8513019a1ecc1968ba906561e842f08d6d1bc237cc139885109f207b40f8859d11d638ec2d18e6f0416139473d826b04f60c647a38fc520423e147ea8ff51e162e9c2d38653114e127435983f70cd2199415986bd0b2223c4472815f0a9e3bdc79081e3020e1cdc2d98e6107b63c5c1de82a682c7229c0b18374832f2ea43948513032e0bf43b880bb01721ecc1558151040620ea0cbc5130f660cac5d585e117521ca45d385a7114e12741fb86bd0566227444b899b03d502a65d481c5015219dc5d340cd958a283444340a99fea2eac71681bf16e6408405481c511a603347e28f0b1be62ea46f081ed03e216744758e3b0b4639bc1058e431c9e08847328e7b04d609ec7c28fd51eba2e9c6b680a503ae09cc4748e370f0a39dc121881d1e2e16bc38488e30b6a0a5c0cb817f03060aac5d380b320423f947f38a8308ae2a0422a8745106616dc1f985830ae215dc265870111e63d5c7b485e50fda112c3e38f791eca3d447a38204832f16fc0cb88f303321c047028212832f05fc0c182ab01663f142df88f30e02132c2bb857107e6381433a8689032e110c2db85830b8a16ac7f68fdd0ec61fb47be8f691eaa3d1c27b84210faa072a14bcba90476169a109c9a70995081e1788210840b13dc27187d5039701fc3b241c99fca3f9c1ed845708aa12d20e2cff517522eac7168e6f037e2dcc8108e430442355c44581d711d238dc0e581c511a602a40668fc5039205dc3c28e7704863e1430a8d6d174e37840f681f10b3a23ac71d85a30416393c7328e7b04d609ec40e8f0b1e2e16bc38488e30b6a2ebc44581d711d238dc7ea8f5d1752030c06383750faa0cac3c482bd05c63bdc78f8eff0b623c4c7f28fe71e522a0c22b8a8111e61d1425c8f570b6e07fc7b485830ae2179448941cb9cde38b45d580a9037e234c0668fc5111637846f9827303da07c44758e3b1c86393c1108e651cf609ac0eb88e91c6e1e1473b8243103a16742d1820b04f62dcc8108f851eba3fd45d78f0b1e2e16bc3848d6d11c621442da85710aee132c38088f31eae24cc6f98d571faa37845d48fc50b7e3f947f38a8308aa2a0416b40cd958a2212054c0a90e522ea411d8ba70b4d02a65d581bf15462dcc8108adf175e2e9c1e980cd0d6602a43118d6d0396096c32d881901362a8c5498b7116da234c378876903d6203c44b86cd040e222402141cb9bc207b40f8859d11d638b471d85a31cde082c7218e4f175608847328e7b04d609ec6ab888b03ae23a471b87851cee090c40e8f0b1e2e16bc38488e30b6a2ebc5d4872911a63e147ea8f5d1fea37cc38f86f103d609cc366882b10a215c42bb84cb0e0223cc7ab8f690b7a17943f682a308961f1c398836f07a62eac2f08b390c161fcc0e58319184e026c3418b5514ca200c51e899f045903365d58e2d037e2db45b88b7320422a8c5d38ba915be081412d88d3175e0f4c5d585e10e521bc40e28769052e2ebc1e98bab0bc206dc3d582130136196c06387d5019a169c35e87b50b22127444e84ff04650a5e0f580010d9a169c24e86650b22010c1ba865b103210b2102c8d313862ebc7ae8e6f174e0f4c6f081ed03e216744758e3b0b46082c7218e4f0442399473d826b04f6355c44581d711d238dc3c28e77048620747858f170b5e1c2447185b517523e147ea8ff51be61c7c39382731ada21442b8857709961c044798f571ed216f42f287ed0546112c3e38731040a07ac366882b052e0dba216c09b101d0dd606180c70fa2054441d436f9f8a16fc7f28fe71506115416bc4b91066083a14bc6f10c161fcc0e58319184e05bc04d868316aa10e45328857072908163788d570442390c7c28f5d0426174404d81cb1f8a16fc7f28fe707b62a0c54086890972083a0e5c60b0fe60c64613837306de083441841bf975206fc5d3825712de1acc30a41bf91a62b7c4a5896f037e1acc3948ba904cd06fe7378e2d1ada02940eb88e91c6e2eac3c28e7704863c2c1ba88d315be25bc311870b08162aec4a58bab1cde38b46b680a503ae23a471b87851cee090c34c90210442390c2cd89c507261acc7c288ef03960b5c5d78adf15762b3c5d487291ada2e9c7378ff50e3e1b2c2cb8df3037e196c0d5809502a20b9a0e5c8d315be25bc311870b08162aec47a8bab0bc238b42cd8e4304421a648108e6f1ada02940eb88e91c6e1e1473b82431aae252c477842d0cc627141c986b311a62b7c2058abb11de35b42cd8e6f1f0a3fd40f5871f0d9620ac10685971be6255c0e583b5040a0a5c01886c10d7618da1bacef71dfe3c4c6f081ed03e216744758e3b0b4639bc10588d31ada02940eb88e91c6e139473d826b04f61e1473b8243103a3c2c78b85af0e12238c2da8baf15be25bc311870b08162aec55f8ac9129617846ab869920420884721859b1f8a27141c986b31f0a3f547fa86f103d61c7c44b86cd105610b42cb8df303961da432d83b5013610e45a18b4f14a210747f3866306ea239c4798f211e51165e6f081ed03e216744758e3b0b46082c05281d711d238dc2728e7b04d609ec40e8f0b1e2e16bc38488e30b6a2ebc6ab8fc51faa3d745d4827310a215c42bb84cb0e021c0c4798f471eae0dd41c08f691fca)) (q (ReplayFast.packedGroup 6 0x3c644e899307c102b64018614815319f44ce406780ce2eba038c0811279019e7168bab1ada2e9c7c28005087610f421a850f17523fd425083d31be6251c0338b7300e23bdc05680b301520cac3d082fc80cf2eac00284350a1e234c2178adf0d3225bc2cd84510bc21c2c4a5862303d6102c44b8abb08b62b3c03340b588522fdc21140a98bc202a2056cde103da07c42ce88eb1c76168c737820b1c86393c1108e651cf609ac13d80a503ae23a471b87851cee090c40e8eff1e3216bc43588e30b6a4084139850f1eba2ea46ab88510ae215dc265870111e63d5c7b485bd0bca1fb415180751f8a11443b18f470a223d447e48f650f8e1cc47bc8f711ee61a443cf81e5044e360c6c086c1025e220203ac5e10a1e01d430540a98a1e11445d380b307a6127c24984eb0eb6233427f84f30a9e1a741c388950cf60944103899c80eb1fbc18c8c270eb501c6038832b057a09f2038cbab0bc2143c3d08035053e152c15985a702aa267a033c4ff085100d6063803480b3077c0d8400581e22dec0548005015a2ea456f80f111a624dc0338baf064e144c5d3885501320f2c179875300ea016451088a480df177c4cc854e80db13fc27b845a800b03c45bd80a9015a0c9c5d48067175600140368ba707961a6451088cd175e2e9c05a84a5092a2f6434e83b480cf122c279806680db22940784067876209140e7400597561a6405680a911a62b7c07889370e46229455a8acf0e462b7c42e824f00c219b44938ba9174e2884378885d0f4e0c9c2a1814902c613cc0388805097e026c02187fd000a04840918997056901661e48513064e2e9c05a809910aa1d6402c82f30226048409182b502a601b4033869d112a01bc21140f1815a02a45d480f102da287450f8ba70c661bc405f8adf032e098430a41978c46029a0b6c0f1175202b40548adf12f21ca44dc852281e32eac5d480ad015202fc0b68a2114360c9c46982b1032e1eac4bc871b0c2a058c205872904c217ec49386f1174e01845d7843901361ff407280f10eca19f42f4419782da02a45d58ba9015a02fc56f819704c218520cbcba90de2286c1938a2105621af40b181e3113a065a0b6cbab0bc22ea4056823b015202fc56f81cb12f21c6c30a85610e52060c130821911a605b40f788bc83972ea405480ad0396084a0b6c0bf124e1bc43d68c6f02c6093c3368a65100e1a3c030809b02da2e9c3fe820501ca153c27f87da842708ec05f822b0e52234c56f81ef1179072e5d58adf175202a405680bf0396098430a41cb97521bc40f18163101a205c0e541e3847602fc4bc85610e5219820e5c5ff0fc104c609887dc838b13fc27b8104815b02b456f81c5105e18944168621039507165d580ad10821784054852d0cca16442c581e31442286c50e87b1064e07120f1c8a90159072e2058522838b138c45f84ff0209029e0d180a71045058e5aa8b4b029102b60548ba9015a2e9c065825b0c29052619387b2815b2eac0548ba915be05240b18b73137207141938a2105621bc450e8ba7019617842a186150f661af445f84ff04c22d5444e80ad08721e0c021867f101a06cc3d581410aa2066452f41c596e626e45d48ba701962eac44383270bc222f430a87b304c22d5437880ad08721d9c0ab804301e603e440686690cd61f24476867082c7052429289a51bc207b40f8859d11d638b471d85a31116075c4748e3709ca16a47378e7b04d609ec5d580a90292149450d832711a62b7c22082b10f0a39dc121881d044237cc1398ba91ada214472185710aee132c7808f190b5e21ac47185b5156a3d7450d832705621bc456f80cd119a40847e28ba701960f2c2f08ff50a8618543d986bd117e3c2c38084ff09e6098403a825116aa227447788ed1e8e153c47987b9015a10e41278ef70cd63d547a8809b01f201842bc8f691eca06cc08b857b0b7a179441081bd025e16b413a82a10fd2058a0ccc5fd041a131c11141638516112a0a4cbab02922ea439480a915be2e9c06583cb17560c9c0b18b6d16e226e455181c482c738b45d58adf175202a439487270e3e234c2cd8fc502c626a431181eb081620ac55d820d1bc207b40f8859d11d638ec2d18d571116075c4748e3709ca16a47378e7b04d609ec5d380cb0ca61e1473b8243103a08846f982731ada214472185710aee132c7808f190b5e21ac47185b50e0223cc7ab8f5d1ed216f42f28275157e2b247858baf11a61b3444b86f1175219ec1939021079617847ea8adf1fea1ecc30a822b00e2140c5aa82611006127411e87b90c6a29940cc808b01121a242c880d50972083c47f85e7057e0c547a3419981363d740cc866311ea3bdc2bc857b0e620a843b18fdd0b9616ac7f684a907b620a407c83ea82c72b7c5d387290196194c19387271756058c2058a210f66150c30a822b117e2d5427f8261093a15aa0b1cbab0bc2058a0e2cba70ca61bc42f086150456098424e86690cca16443d98b5514ca055c21c80f3033229dc0d941bf837a04020ccc09b01e606cc53e8141083a23f43be4197808620320b1cba70e52032c32986f1064e1c9c3d9861504562d54130849d087229940ab86690cca03cc2c88043036620340a087ab0efa1544030821f098a17f2054c0a916f625bc3d788a481533d745d481bf16e602a40b181bf16e602a40cb416382c6) (q (ReplayFast.packedGroup 6 0x1c4e38885e287c71adc1c143e197620f8407583e28dbb140c36e41ff8e2607fc5d446ff854a1f1a084c10901f2201a29cc49d108208aa0f9c1f31c0a07c40f68de11bbe300c70343cd8dfe2ec202ec01100b909a603d83cc839709a40e540db81b62ea229ac539175512d649584b4810b2ce429a4049810a01223bfc3ef14422b7c4584137826e2ea22e8c1850efd056e3d684e2801f003c0ad424f849e2ec20a1c7a70285130648b84c08a8324642a0439b87361382049c32301250b562e8880c81630b540584197964e065a13dc00f04f5007600e801903c9007e011801f03c91f1e28b836c8f7f19a424e88268997074c4b081ad89962ec2014c427005206b21accacd0e220d623d8c4ff1606138a256cb5509591e765aa8b0d09c105ee1f7817a8e2f16b41c7404997520c4c5668716805300a4024451b8a362eaa3c2c0430f491c5e36b87168baf0f9c16885d68a37176c28d424b8f0a2ad2124c5db0bdd00e603f86e0805f00e40178350810f0924043824a88df11bc0d0409380fe024a088cba707a604423cbc3270f651d6e00b80110556144c1b546ef958a121a355cb7309c5178e506875a826f212c09b44bd95be286c35541cb8396206a103c91b040e178c37784bc871f3dec3e34047851e011a198c8d7066101661c780588f2b0bd441a4613974e047430942079faa3f2c7ec88631fde081a1c4cac507111e166488ab285030a0417387888ccb127411d86648eff1ca43adcadf110d0d3623c861480bb1cb402e434b97620d341a546879c6e3944343475991a626fa25dc23b09750dc600f8019011e0b241b847539756212c48447478bc219a2138cbb1122a23044ac81e280670a9401941cb911608246fd894f1c7209c40e58baa8e632e9c1e780cb0cb503ae07580f90a9d1c264c88bbe87070e0c7f245d9975e0be460f82ec89fb2ec449085d883cb07942958ba88917122c27e467f89021be22ebc47d0df114a6569867e8a1b175c43642af8b2a120a12ac2af04a90f361638858864b0f342868528859b0c941664703877a16da380c5d70f7d1bfe1be860a8a7f1e3429f4493831e11ca0adc14f02b6124a377c3531fd1074604d81d084c72e9c02f826303011b762858bbc86fb24840ea841906f90f4628583d083032e9c1e98180872f0e5c7f246cb87920e7a135ce6104d51ad65108ab08d3f3cb422d4695863608845d54573975615cc110831a8d07055c111467f914223e233dca1b067919de24e823b0bc22442338c6f10cc2049e402812710190b3616687888c9b030c30a46439222075219ecb4b0de20cf438c8661024f03d4093463780ce253231ac101037611aa312c26110861852310cbaf1e160c2c4b94277856e1e7426b414390ba1c8c0a1400993e22d444348008824f29940ab81270365097613b825c828721040a14613811e045a305c10302d20f8202cc38b00b10a867bc82a08847108c15045fb94a61df22f4c81d1e2d179e7bd82a0837f06fc23545ab8dca20542d545dd85561d922e8cc4f101d172e08480f9100e2d54273424f8bba093a2dfc6f10cc21e0c2ce81b28abf026c19e45398f4e010c2af40af974e02bc29c45bd808a06c22dac6dd06610a4e378815684df09bc14945b18dce297a2d5c80f189e184a2d4c785103516763c98795177d165e03087808b0f177c2f685548aef30c42714575944222fa2b5c2bf0fa515a605282728aaf3cb42204387864e0e1a1c8c5a7174d0e1e28784e080b30e441c380588a973bdc2724539812a045a290c1c91fd91466030877c8a233dac7be41e19c0a078470344e589a2075c785857881533fa405444cb87c231242a944bf928a381225dc7a1045912d65a686b4893f38143bf8e068927004c41d427b802615a2038c07700e1082e105827a844b16a411243418416089213bc34104ed09be1a0826e88b7238c2da444b91c63d5a220c8e31ea907ce0f988ea83e307c4475426b9cfa09aa21ece1111d102d605a853880df01bc5d840f181e22ec221dc8690e8d10d635988de811b02840464249893a0922217c7a90fc910b63058bb081b3235443f40c98192036210fc061043d088e106822288471cc434a441f90fa107a01ac183006909562058254883b260c1f243f38b3e161a158cb5305610e0e1c18fe687d715e42bd8f5287973fb41dac9311fc90e5e53c8fe686df21743d3883c862b39842ba42f38dde1ea440442f18faa138a171c6230c4e068a16bc4f70f690ac634784ba854f07ac116829f8be6200a14dc55701190a5e59981cc84fb13dc154854284cf050452f4255911a13040d1424f9302154a122c3f309f1090e2b8883307e5089e3d082668433095c30a421391a62712103c4c901510816159895f118107ee5a988af143a207a0f1c8491385077e0fd82a083af3cac4794005800a075c5d5403b975208ec0bf803a83af1e9c420862900d71c8c03541cb844239820cbcb691592213c29b402d805a0ad414d856282db360c0978d808227225c34f40a9838e12f41a0852104ee0e5c12e407587a6251a033c8db11b21212002c0050876019c03a8067000a10f421a8ba9174e095c30a876d018e0ab40bf814a80eb143c1938855174d019e0028067174e2eac5d48baf0bc210ec28783270ac624ec065842f086a01d405a84ef09e613fc27b854f070e146433d817f0151) (ReplayFast.packedGroup 6 0x12d203fcbb1077201fc1a444418bd2110218aceff062923ae4978244905712e42b944eb87ea20aa1abc50f07d213aa18ac8a30629014e4948052821f0d5c1ad810e90e70fdc439435197620a3c27b835086932ec414784f706911c1e510872908da2ac235fcacf08fa121a14acdf309360a5447543a7863e0e9c2b546b78d6e0f6c35f83828883155c3838440892f164c36441e7851e0b820f0ce051c0e07840f381e488ff2ebc24b847e9237126c49788eb0f7a0792278c50309e213aa48cc7551c5e1a1a48bceff1115244e5d48acd120524265508a8d11f51dee030877a8fc30fbc3f0436d86da30941b94901974e096c43248ff86321162331c66301e61e9247ec6bb0bb6198a47ccf0109a123d624e851a91e7248c48f84e091db0e9c4e148898ae224a43de84be8067143c019410182022eba43dc28708b5153621e88951bc1145e152851707a621ea24dcdf311110c5622082879e163c4a041cba700b60872029c3150d2500de01b80530105021e14382cc8107021c041449383661a842c780d50d82153220cc2d10936124a175c41905d6068a3cbc5130f2d23ae49786f5105923a61c983c9138923161f7847290a7247c3db839c8b0f055436f84f703f101565d3811f00a9133652f8587118910f6266894f087a214c08e48e78196096c11445ef9756088402843eb87d63d92231c1b30bde118a472c1e5125123664a7867301491dee02f877a91ab143c152807484ef25fc2ce827688ff0a941e9847e8d53149c350447f975e0b3c23f81a0839b07344c4898703650f5e42586a884cb0f5c132421b80be086a468c8a112011d4e5d585e116721d4a052c0a5129e10f4429856891131d9c6fd843d112a37842b445a18b42222240ec4f9105e168c3aa88e4836b1d9c0da44419e5e1102225cf2f0895116e797845a8b5f20742d748a3903a3c6239bc7370b5d222e39b8f189037398c40d41f383e638ea430c1f31c79002e0f9800a83e307c471d482f83e238f227cc1f1001507fe0ff84f88ae307fc2b8482d83fe38e2266c88b099908264458208814b0294266481995a623623a6c09d0e992016451880480bb1e9c02e47f388ca2062140c01505011f86160882c8f870b9c3f947c196f21f021d5c2d107551e2648f88d4857b0af43c4448f863220ba161c3f710c101061618040877f11ec1df42698a261f820bac7c304d1052e0ba814a876f0edc24744c191a21302024c0810091003e0c5800e8abb022c2ae48d98dbe17bc4508b39148d1d3635086db0e9922262d188888ddb236473786ed1c7a082c4a88e2d0d0d23964a8820a9113222410548758e222b345b988d315651d9e05282088eab390c11088748ddb002c71e85a28d2b102c5584165943601f20a5c165029515ee2c586648af315ec2b9857889ab250426a427984f21a5229dc629107510ae29d8ba885bb02ac21540b785ba1bb43c180b70ecd081e7e28fc90d3613240e3820704b916f65d8837b0ea90cbe48f832e8843120c0aa8acf08410a265d48289090216f2471c5910192198a07ec59501f9186e446861a8d671acc31482289033068c36b881883af075c78585788cf72b7c33d48df93d6078a46cc1f10412222a46acb730d312326160818f105917ee52785fa8d631ac433548bd893a20fc1174721879e032c18f839e8abb028439044bd9ee2263c7b9438596e612f2136cf0b175e16bc2d9855d0e6d079e0f3838484cb0994136480586e6158c04d8b55100922a627f854e912b37cc29587f691131a1c4a8488584a208d2440c14317551d6e09381450c1d176627f8b2b0f69129610685d887a312941e843fb8e462b7c55e4011802e00441fd82ac89eb22bc2a3448f847a123c27a40398632068401c45af8b5e3c2c78b427387a6026414e875a823b222c139411b823a023c08d487f97620754216487d922a271a3fdc7bd02da255425c47f79bf6253a380c6230e0109663fb87fb0ef50936126825917791a9e2ca86a690f3143c1f4845081b7234c5d48acd01b51bde16086f690eb393c732486d8a1e0c6427542af959a0aba3acc7430c5a32243ac486b91a620ea431c8d30ddd1526372854887bf0c641ef466797621abc03240db8b2a04ec06d866690ab2d54428ca0d15be2992424c5e10cdd0c761c3850f09c20c740f1484395be21d22cdc8d30b350e6e287839a907b050c5d548118366010c2f68810907726fc64489bc86971b7c3a642c997620b241a5483581b606ca417c4f705751bde23d86f68c5b234c316482d88f6126c239482b850a0b32413c47b00ca11ca0aec58b0ff1053e0a7815c83ef236c0fb473989ee1ce414682ff02a606c2410c20d054a21c2146c28d10f1206630f8332901f088418d47f38faa0684155878985061e2215dc50f05750e76287839c81eb203407a88048fdf2d545a487b2817b06cc35080bd0f0114a62c685288d532ea42ca86a8864b096424c83248b632ea4464868a8b0f2a0c2d842b780860adc2c381b28f5f177c2aa44c1943a1302035c26104b619b202ec83f0f5e01aa020c0bb008201723f4c3130816221a0e7c23f039d0efe2468acf077e2ea21f6c15107da1092345cba90e221a8434547e584c2217411647e196aa1bc421c47dd96a619c202ac05502311f4e5378042842f2b7c10b47c78f420bf22bbc57709cd0dde15283d306ed))))) (q (q (q (ReplayFast.packedGroup 6 0x13dc15d41918eea07d209dcbab032204ec1b7817711ce2e9a09dcba910961654566813b174e096c1e780cb11a6017c10888fd078106461b7819111ce2e9a14fcbb1117e28842928bb1063e0dbc27b85770f662d5445f8a21019e2eac3948c6b0de207ec1148953053e2e9a052c25b11ce18540528ba886df2eac3918841114a287c50e872f06dd06c61c0851082c306c44988f4717623d740d8831502c1057650b8a19034622340ae43f192e225ac0f143c18d4e20d2141c28307e2209a17ccfd51f8a1fb445a85c90a420be21cfc3c1073d0f2e31386230fd10b4e16987da80333d9400c889e825b2ec47a483810df904ae7f28fe709520ed4229812b025903465d88f4907020f2a03dcfe51fce24e422b807a814b2b343204023814a38dc6ab8e4b00a2206c01180d08d871f0c10dcba704b6030c10d468387de2322320c8d30da5020e0638082881f360c6c084b90d86103a215cadf11a601c448e842a87973f142208eff0cae3c4c3f681c7116a3f242e487cd0afa3d9412e8f510afe24e426480190795143620585248a0f2b7c46981fb1076189c311842b8816254a03dca830c6901de03d80770c4e141a210c6270a190e86210842a873f0e841cf4111974e015c097811088ff06e423f450d8c460b1a1aac6230a19099e1aa8267177d18fe2a58528874f032c1d3412d825a2ef2319c2610ef518866f98ba91bc2047421f4561959e231a2aecd831b021ef435d81be8a9b1a0c43845299f8a2ec47a384411ea216ec7b285830e9a1fb434d88b50f9a1724290cf711ee61a442be89990ef209ba121c0210485135634f887b06161c120c6c275031910fe49486f5087d128601084958036090a231cd6d174e355c32b85a51eca3d442ae862104f11116128822e887f355c49486750ae2222404f84b881a312e42b840cf819e03444d6440f8d8a103a1f5cb1310b50f46104854c878f07ac46543bb959a13521d2cba910960aba1adc403080a190217cc5b90f9a160c7e485c91fb23fbc49d42f180761f0a054c8b51fda13242dc87cd0b063f241dd8fd90151098e5b6835a831b3f147a88f6505421a6c45a828b0b9216b42be852f04de0c6c2bf89290992007429041618032249446c41218c2e0a2a087cfc511b2195c0e487ed003a006434d89291272043a08dc6df158e118a077cac70e2503b60ff805080ab3fd4264404189ee0bc2016c4f707ea1aaa007c143174e2ebc059825b001e08b40778864801f050c7378d6d0ece2e9c3198ddf014a2ebc131881d105e1d544a880411dee1cdc059825b1c5a38dc2d48eff114621ec1e383d1023601545d4800f076a234c3c48899012a219409083d301da017c0c7818d0e5a3fd43ea82ab00020a7446683eb1f8a00b45d78143174e02cc12d8899012a0f1c0c682ab001e1f543c4805f127a1382016c02d053a19f41d2849505ed00b67c28f0b0a520f4c02f84a1088a143c21f82f902c200b2294cfd503621eec11c856087d72ce450685290c22119440c404182862ebc0208ba70166096c44c80950f860f1e0c5877086b721343ef434f89fe23020e0c4f7055215da0d8c5e91dfe16747898583127217142f2863e82473f5445a410f86360fac3e640e79ea21fb47b280e681db2e9c05983c702461f12073c7cd0d35003e0a18ba70c662ea41c28143174e18cc5d8831909ee16f412d80b300aa2ea4087822d175e017c08d8865113206c436380e101ce03b404a800f050a1dac1a788dd06b61dfc228410f97620c645d3825b016613dc0c5818d0072005414285c30e960704087469b9f8a24da0e3cfc5105a1a6c264857f038e097249ecba707a60da422e47798afe0c343bc493b8afa24ea339cf651262227a0dac0a50ce606d237ec5b70aae160c32b85c50fda1bf249bcfc9126d23662db86570b06236249dc93b04dd18fe2be87ed0c7e09ba49dc4c90afd18fe31f857e926f3f14416869b099215fc13781c7838e24ce2e4876306a63f522e9cfc910590a2e7bc828a8b8f174c7f543bb8776171a3b1c7630b8d20b63b18fde8e9b3dac7bf45bb9ed216ea2d2cf691efd13e627c85a48017002c2d245a389f2168a37bc00b0b4515f6810857c8b0340842c0457fa04215fa27ac4f50345177600685dc84ef25ec13b451581421d321a4c7ad069113c618c84f0806f038401b42c387ce1bda132c51504c907fe35c81fe82eb05fc1614041801a0102040c08102e911062208bae8d7310f441642af855e2ea20dac1b5129d1ade1de85b883cf12340f3425384a62e9a1f1c3e30d721ada493c23703a5046e1e9805f0235086e04a821a86fb24fc1be489984362e9a2f2cf5d0bc920ae1c983c9137d17962f282871ed116767ae85bb0b6e3da41c08f47062912f656f8292850f0a1c2254489891212f42ce47eb9506115c54084b90af318d42bc46c19c86226449c882b0ae6027449346219b0636040b686c1124916762ce87ea8abb3c0431040239cb2157472b40218046008408049318112022c235401b813e028423540198032006c08044d19dee152c268844a924f1ef40df48198d2e206246cc7ed0c73408431c4245848a17ba25ac1d71ea1120e6fd88d884cf2b44241410b8216099a129c25306190a065bd84b4802f0c6400b83f5050105ee168817a917324e4225482b9272226445c882a896b234c29d43499656) (ReplayFast.packedGroup 6 0x24e449286570319021e06481b712421eac40680db0a721f3c38380870f41032656f86f111a6102c286879114ca0a4c39488970a7203243a380f30aa206cc2fe8141098a087c3be40719f0a01c44de891d15be10ac0f58ba71ada19dc35a85a71e160b5c0bb8f471c5a0ef471b86210b520c6c77f863e821f17c42a740db8bc21d1c46b81c50a86049a011c01d1756189c3118049174e1d0c5d5801d0c2a098406d8e4304122eac11084f91dee39bc1a08ba70e86185412d83d1105e24644a887371be635b4311862711a63fd40548fc5003a17847ae810f174e0f4c7ae8e4304122eac11084f91dee39bc1a087430c2a096c1e8882f1232254439b8df304be09441308d6d0c46189c7fa80a91f8a26cc0a48b550a1e140c1348fd501361bc456f840b0a1a20c44a9873b05261ca410681451bc23c2c1158e2d06da0474448823d087e008c26584d50f720c6c77f859d095214bc2a5812c821f3e1408786230c4e17841f4850f0f6a23cc036889703d61432087cfd515be102c286842b12a61cec3668729112e378478585391c5a238c08e80231122188477f84d506363c4c2ce854b09a2160c2948381021d01265d480490b2a2b34175413b8bc2143c1cd8204825b179413a84230c7103762eb8adf08161f72053c17b0bae18540fd8adf04c22d4c37884390bda17cc0f580a7143e0ac206dc25b16a613043788adf100617cc4a98a1f014d03566ab83d1052a24bc068cd831b021ef435d84be815300745d580a901aa228459c85e1158a234c30884b700e220e40ae86d90f52291c3e9855a815303445d5801d167217843a186270152061429c87870db204b443f40d5803a2eac06888a1158a12dc21788bb10fd034646981c6814b228459c85e110fe129c36c81731016291a042ca71010900765d8801d0ee6234c5d8814709ee00741f78bab02761eb4052841101ba06140c38193032a2ea4154884b0b2a11643518b5501a2036c313842105be1fcc17a86cd164606cc35082e507421f6414880d50cb9036e5d4884b0822104c06d40dd814a04ec208801d17561eb401880dd0d662e9c130825b029a2ec4247414d90e219ec5a586f115be2a643ad81ea81bb04ec052814701ba00c42088bab0f5a00745d88413137a20ec3db8b0b16021164378848f11862b7c149854d116622dc261851d029a0324093804304c2202411888f50aa103262c880c90d61051e09d8bab085e06243938794827700745d88319073104b618c839881b72ea418980da81bb050c5d540c3849a08d45de40a5803a2ec405280c3174d03462ed88170cc5030e06182d1063e032c39083a9073e061444282d1063e11641f784750db9030e1c28ba881530f5c5d440a5803a22ec5d8401d803a2ea4566871111a6092a026c5d50675007602688d3003a029420888cb078e1ca42098434814b00745d884f707890076052804d11a63e1409d8f5d06de39bc7fa8f4917622eac77b82091c86088427c8341003a10443d6803110ea15846f0843d105e246429288210f22254456f86f11696104c49a86cd0e6e1d0c47483bd174e35b405483190a1e0fa436784370136030a054cfd501a237cc08e80dd125e16a418a80a881bb381c3448751024d03463b4855f0cb5030e00187848063234c1f5401d86de39bc77b8bab0442355c1048e4309f20d040528fc5009a3e1409d8f5d1fea3d245d888791faa2e9c6b6801d176213dc18c8542803b1cec6f0843d105e24644a88737077a00745d888790e76378421e85610a4a1bc456f8fd509ee234c7c283191fea18b406380c30b861f545aa829314ca051c1468791106603740c882690ed237ca00ec01d1f8a2ec41c085b70b062e9c1e988791faa39bc02f825b006238b471b85a91e16034200ecdf3023a064433a801d11163bfc2d486b90fe2246a00ec01d003e1a2433a8635039204b2052ca0d10c501361b7804d0eee2e9a026c36f176207d427b813b0632123c2a18adf0a461c446f087291faa3f141e483811eba3fd45d586250de2058c1498a5d14ca10e4106809b0df60db4285837906fe0dec0f2804d104a133c001873911a61afa026cf491cde3bdc104843d105e168c1a0891912a21cdc1de85b7175608847218bb1019e08ac026823d1c5a0f7471b85a91dfe0c5432b82750b8a15f412e857f09923fb445a82a11eca3d44272831b125204745d380a51be507d646981c7941a1bba054cfc517620e042db85830cae1fb445a85c91dee3bfc7218f491aae3c2c78986c11ea221dc7b2820701520a647f28fe70fd616b207ec595109603f447e8743120106467e28bb107023d2477b8d57041220bc2d183411232254439b83bd0b6e160c721811d125e16a477f83151146195c3f681c71f9221dc27285731b0636043de855d0d760c34096413b8276234c41d86270c4606440fa829f027608443ac8ba706de086214fc8751751084609d88d3032224ac4e289f113d620ec311862703ea2eac0cb87ad169a121c55f865912ea1e920c8c13b0a0e21e45d8413b86de0a7c09d88cb0e5224145d3413b853e2eac3d68b4d04220dbc09d829f17561eb45d8831f09ee18940c882bb0cf508465d4884b0b2a1c445668515055e244c46983590d4e1d743b0881083230dbc09d8625053e2d345d587ad17620c7c6358727032208440fd82930e32192c02142119762)) (q (ReplayFast.packedGroup 6 0x3fd473780a5019e2b7c03d8509122a07ec6b6808d0036378456683cb0c0d006e7ea8ef71c86355c104822109f20d041e8882f0eaa254439b83bd1be63f147858baf023a03542d48eff062a3c4c2dc801b0b063d4428887ed05f222d42e685c90afa09bc2bf84c91fda3f947f383e308aa115c5418d83010d01ee0678fd51e8e39bc77b8e4304122eac11084f9068202941e8882f0eaa254439b83bd004601cc7c28ff500f616a47168e36819f008c5d5801d19062e9c0678bab174e0fa45d885e1175e2354008850f0f6a1e8415988f300da169c0af8897093a19dc4cd846503d604f446b806b0d6503767e28ef71c86082411084f906820f44417875512a21cdc1de85b70b0637cc7858baf023a03542d48eff062a3c4c32b801b01cd033e5d889150eea0fa42f0850f01b604ec35e82b31386225c46087430c4e068c4b386150dd6200a052ce6f1dee390c1048bab044213e41a0802300e62ec42f0801d19063d1c7c28ff502ee02947ea8ba704b6169c359849d0cee38b430388d703e237843aa843d12a238dc39b85a9077a01ec3ba891516a6095448389c312ea0bca052c14b0022029c5d34073975600746418bb116e22db456287f911a210b427e858b135e0574052402380462ea403988bf11a61dfa039c023175601245d840238f2e03e4067861504c20c7c3d98b55117e28840968bab00461dd40a38adf03f61bc45d381eb0299008e7378ef71c8608245d5822109f20d0400e80ed01f204bc18f87b3019e1854039826116aa22fc51089b51f8a04b47ea8f0b175e3fd47ae80230c2a096c5d340238792140c1c08df307a21dfc40f8269105e03746f0820d0136254408e836d0e6e22441bd837903c224bc2d48eff09aa3c4c2db8ba704a204843dc83dd1e9224e42f28f5104ea008c31c414d900617b4158414784b62e9a097c3a9047a122a090c4f7019e0c7c19c834305a61c8207cc79717562ec42f0801d16e22db44d8812d01f21dd4260808d16a6051c56f86250de207ac21c87830cc217b4021860d056220343c9840b04ee24443e488c081f339bc5d58209003a26e45d886071bc210f4417875512a208847a38b7116da03b40968fd5029203e40bb88e7174d03e66f9862504d204746b680d50b5237cc7ae8e6f1dee355c1048de1087a20bc2d183410e6e0ef478588911c863f145d78ff51dfe1674789801b0bca3d4413a8f6502423c2c5d78e6f1dee108c1508f730d2203e40df852f025e0c6a090c69b116a17242be826f0afe13247f68fe51fce11545408a8308ae103c41987450c6a15cc090414782ee239c5d3412f9c5a188203dcf5d1f8a3c2c5d78ef71dfe05842948f1300f503b65d5801d136210b418f8ac5137226d4300812d141a17445d380cb0c2a098456f86f10f6622fc0b18269081210343b780f30bb61efa034c2450a5601a46f080ec825b0fa41c3401d803a2eba03bcb1300ee0b1a089c5ed102e1e9206ece2d0d0d01265d4884b0b2a01342f089110091036e3da896d12d222a2064c1eb0605029e3e8825b0c29008e7ae838103bd0076440801d175617840118ba910960d5448880488047007405380230192008c3bb8ba681931db45d38218814f008c46985130f660cb419588370f4210d2011c01d0046247c5d58b2d0da1008e5d5814300460fbc00e8bab0bc2029c3038ba9030a11f446980c90eea20ec5d384190bae169c0fd857b03d6189423280dc819300745d580a70c0e2ea401183ef0f6a0b5c27f80db0046029c00e8bab0c0e2ea446988370f66142c5aa83ef0f6a0e74466882b08fa061448e892101921bc408986770721044e0f58adf137e2d542f08839081611940ec82930666055411187bf116e131c28e89fd02e209a407a855081b714043578070819313cc23e818507de1784168841900e2182420d8adf0de218943df88230872018404d8ba702621ff2053cbab00460fbc00e86270c4602a448a80a7175202de42585e10f6a1af427f88970cf21e1a053c01d1756008c05489150e862e9c32a86230c4e1854053821304c202dc5d580a907de04ea05bc1fb15be102c23281eb0fb902a6311862707de17843da84ff016e0fbc3da84ff05ae1d0c5d386550c46189c2f081850c2a14e413080a908fa2e9c311862707de214c37c88d50d7a044c16740a981521af40af889708ca07ac035813c816f2ea442587870dae190c48540a988162b7c2f0891d11e6190c23281eb16aa146c05b4071830a11f403288c480472eac0a18022803724e400d8070810f20cc2bc40719aae1b0449c80211065008e469801d175617840118607175201c448a8775107621f45d389eb13e2032c30a86f115be2d4c260880303d62574286824b0d6a244455f88bf108e043a038ce4304122eac11084f91dee39bc1a0801d0046181c6f0843d105e24644a887371752234c7fa80a91eba20dc3d9850f1faa01c401188d3106e1ecc2878b55003a2eac3038ba90bc2189413486f115be026c5d387310196021c7378209003a2eac01186071bc210f4417891912a202a45d488d3106e1ecc31282690136143c3988d6d1be6047406a85a91dee390c11084f906821cdc77f88a310f616745d380cb0c2a094456f86f11faa142c281882b1eba3fd47e2858b00fa1c9c1f986b11442150c3bd8f0b05ae13cc3fe8f131e8e38b43dc812f062a) (q (ReplayFast.packedGroup 6 0x2e9c5d486ad00360cac19687a10b4e23c4332416f8f662d540ef8bb10bc2153c0f1816f02be1bc45d3826117da071c4018109008620343d5896f0aa22dc434041df8c9a1f0c0bf85a711e219920e2c1eb08ca01620a0c38f03c904463788adf14ca0a4c1308ba7038e049c3e4866901e60c0c2a881b30e4e17f40a084c5043e17ea087c9b9136e083c3c841078de20f4c56f801b057e032c193814902c6052c2b586150a16140c08483ad04a2096c0e3830503660c04203820d00c2042c3be4063803612345d8850f03ce04341f486af02ea05442198424803b2e9c1e9801b091a2ec42f082570a26026400e821102fe25241fb81510b4e1ed435e82b30f7e1274148854f02be044408388d7038a10940d980630ffe1ba4106836c81af043c21782e30de22ec459c8a0d15be178406b8b53001223044bd897f12ca29a410a81de81af2b7c0878bb101ae24840f586371342006c5d485e3040e248c21782e30de22e9c5d7803503ea07da10aca6b10dd07de3d98a3510a907d646a81f481af043c21782e317622ce45d385e11762057c23480d7093a169c39481f6842309cc45341df97622ce42f088c112f624545068adf025e235c40581df0ead01562e989330312015412e41f58bd60c720f2cfc503e9033e6b68ba71e8e2ec444f8f650b4a09d42e2818904de15fc0c888b50542179c3cf89250b5a07940b680ce838f01ac0e388d6841f05144618148840f1e245d84205910e2ad446d840a83ef24b42f141f58ba624cc0c4826f00ab15fc0c8805506a63f5434641e787d20aca0efc6e714d1071e39485388363227c0ef81b1038d04be59a812e83c33fa40d041df87021ada0e3c5830b8a071a0ecc8910aae195c13a85c5031209bc2bf8191116a0a847b28b7b113e39bc4a141d78aae171432b81c783121fb413788b5036b06442bf41ab89361d9c24141a79fde160202acfef00a906867f784d283233fb402a418d9e02228a0c4cff50af9061e22d85ba82f70ef42dd41778d3e16da0b9c45b0b6d05c634f85b882cf116c2dc416183ae112a0aec4630035053e1078bae829b099c5d4412f96da04ba00ec6290039052e42e8624828f004c2ee400996e2002209fcacb04c504ee01a848d10e60682004cae30011009e18c839b0aee0ff42f585dd067e009a097cac30a6d04b614784f7091a21cc01a82a8824316142cf81f681ab0fe406a410f97622ce448e889a821b235401a87c280d338b46f0843d1c6e2ea40348baa8023096c1f4850f17560acc00887b30f0e0cb40aa872d04f61f4411440d7975617843c3874711ae16d2069c0d301ad04165d48bb1158e2ce4082402f805e079a068c84b01a104165d885e1042a240c15c41038e4a0b0a07cc2e301db162430240e78f161e3c35440dd836a0f4206ac2c10cfd03463c6858f0695033e72182210965020e0418ba6811f0c644098371011e0dcc10688c2818f122426f88570f0502de2ca884b159a1c4428a40ad8c4e0fca054c09b100502962178794811b3d741c08656810f098412881d3100901a66ab806880f7176c35d866880d301a40688244803b1d0c317401b803a2dec00d40739762135c087405995be19c2026c78f0f161aa42a7401b80362dcc00e40278a1e02541bb401b80360fbc16b801b004e2eac5d48595109601341f7801d176217843038911135e02da024c2690291009e00d83ef05ae2eac00e801b030a009c21a88d3152a180454e8aa5174e0864063877707de169c11e849d17620cbc4e1839300e6061421a8bb10e8e1784470860707de0cbc23e80990a2615bc35e82b302ce05440a7889d0cce153c0d5826500b2041c1b681b3041a0432013c01b07de0b5c00d801d154a2ab454a88d3030a2e9c2d38bab1762178433b80271756006c0c28ba70b4e2ec433b88d3093a0122013c6f100f61dd448a808d004e07ec5a982550c02119442c86d5010d01ee5d5801b030a00745d385a7176219dc2f08a9d154a2a5446983ef093a1ed427f807b00362eac5d880a9175d01ee300874700f62d5447986bd08ee0412043c113036501ee5d885e10f0e055c5328233027e1ea423281b30c86225c081404997562ec42f0801d152a0fbc287839d0022214c35e82b3065a197c44b899b08fe068a016c5eb0735008e51b8a3d0f0d006e5d5801b00922ec45d4801d19061dfc16b401b8036008c27b83c48047006c00e8bab00462e9c56f86f116a613dc18c82d70f66150c01683f710621f444bb80ac804f1dd40fd81eb0de22b7c5a986270d66102c232826100d6055c2d588108047006c27b8e6f1dee390c6ab82091756088427c8341003a008c6418f851e162ebc7fa8f5d07020f7c18c82d71faa1ecc2a1802d07ee2d54013801d00360c6416b83f7005a029c5d340279be60f443bf8adf0de2207c4178de1052629941068755023a254439b8891004e2b14204840d147628dc51e8a710ba20e2430781b30b32010c2ed807b034d009e7e28ba707a61f4430a880301360db41bd837f106624bc2d48eff09aa3c4c6b680dd0d823d24143834311b21d943ed8fe5076a1e842018405004d01ee24e84a28037006c5d58bb10bc2144c3d9892306560cb43d08435174e229c2d383f7093a19dc35e82b30e8e235c44b8465020901ce5d885e10a26081200dc02300e62eac5d885e1003a3d1c5b88b6d1f0a) (ReplayFast.packedGroup 6 0x1d45b680270ca207ec441896b05c607ac5358a6d089e237c2f183950cb221bc016407d89ee01f45108a1f143a20041718baf074e1aac41d407b9752212c16580ef0e22200414784f7010e288450d8a1d0816114443682e30b121c3c1b18369026e02d4030859f035e1ff40d9807a810f007400284f70eea0b2c400871106322b7c00d81ef10f219440fd897112d6018c17188ed06a20d74273407d800a006c147801d09ee1bc45a98ba700fa001400d801d174e2dcc5d783a701f901f643c865112ee2ebc40180db02761932016ca33145e215c00384a30f320922013c035064200b401380130fa101d65068b5300fa1e4424384f5115e28c4421401d800a007427b8a1b14421ed2011c2570105007e31380ec803b007456f8711159a221a00ecba704420014737801d175e008c0288e2d00362ea401a83d30632355c6f0843d1ada07fc30e816d1c86144c048801f11d604746f9821b0b85008e00e8baf1e162e9c00284f71c5a0c641108075175e00145d4801d174e13dc18c8a0d0de221e400d8035021e010427381f717da1b845aa85d103d2214429c802280eb150c00d8ba9006a0a3c24684f710e61b0c06d831902761b8404a8fc51ada39bc1048de1087a20bc34389510bd221e47ea801b175213dc2d085af074e3e141e9830b076e0c6408783c509ce094412f8e4311861884106831b10520db445584a9068622e4084401d803600145d483b706322e9c50d87ad16962ebc1e9828f091a036c27b80a50276007456f86f11042299403a84cf0a16025c326844d010d043e18c80350c9a0102086c64d027502965b98165014904267a481b0820f288450d836081fb234c00d886b0c46189c286840b0e3e121c47784f481bb23e425a40db87ea0cac15e40cf82ce219c0c340c98f720762008cba7013222642cb821c800b00445d88915000a03bc42582cb0eea20040318a1d00d707ec4578b5315be178400d83bf0e82210c14884490192107a031c2cb05c603b43eb405f9f8a0a840f287630f9a06247c2826f064e15fc1ab812303210046002871115be004427f80cf0f6a28845668886802300141658bb10e222b7c06b8063176217845d3815f0a9e00145d782cb0de2212c3888adf0f0e1b6c0088f71088626643c688d700d60b743a186b305c6124c3c0818b00021c72008cd571762178400d815f000a212c3c386db097238b46b68adf0e22035c06d8ddf03fe39bc2f780cf175e0c2c0778f4700223f54083801b000a2e9c0678baf06162ec42f0815f10961e1c36d84b915be1c4406b80db00223f546ab8e2d1ada377c0ff852b1cde17bc11080ef1e8e0afc06583270f2e05243658e430a160e8c1d68f0b1f8a39bc6ab820903e235b406e85a10d0e25442d78f5d0e06006c1858571063606342ab865704ea2e9c1e988ab113e3d9415081e5116a0a2c49985ad0312053c1378df30afe017c07e82530321041e7c28f0b1f8a39bc6ab820903e235b406e85a10d0e25442d78f5d0e06160c6ef801b061614ac22086570fda079445a87cd12663d940c4889f04de22ac2bf8279032237cc56685950d9203f41ed406380c603b40ea40119e8e39bc6ab82091c5a07c46b680dd0b421a1c4a88ddf03fe001429585ef0b5e3d743818ba7019e03bc7e28bb1109617841f4838700223e146f9858304f206342ab86570fda07943e68f65113e3c2c45540db8e7e1cf444389a30c09035e5d885e11242153c0af884b0bc21eac06b86db102a1f9a06bc62306621c02067c7891761032627f81e707d2029e2188428814717b40048bb1122a2b7c2a9897d12f6258c2df87270e3e102c4008546800b2ea400d8ba7040e2ebc01a8005176224542f080690c2a19343a180cb0faa078c3da895f069d01a63788b531006036c4bb8a2107d2194200ec01b091a04341f6843302e900165d88adf000a248448e81eb00c639bc6f0843d041220bc1038bb1000a248c3d985131232254440e8ba900362e9c5d780351e1609b40538e6f1aae378421e8209105e081c06b8bb1000a248c3d9851312322544721850f1faa2d54490891d03d608843788f5d175e2e9c1e98fc500360c2c6b68adf0bc23d1c130825b17da01ac401877b1be6208c04d811d022e007420580a31c5a01a43358621088203cc094831b02f60c3445580ce814f19343e181b902fe075433b85a680c726bc31389ab0d290076181867101e61194051866a800b08843788f5d175e2e9c1e980d71762081c5d4801b006a0c2c1048de1087a20bc56f85e11cde007440e891912a2018c00284ff166e1ed451083f707ea1f5405382ab0fa206dc04a864d0f660984128825f16aa140c461826914ca08341b681110c4e3c2c13680c9041a0f4c5d885e100360afc2b589a9021e1cd421d8553060e05f417680610bf503267c280c90f6a288456f87b316aa0a4c6f98d57087a0824417891912a2390c3788fc51ada2e9c7a38bb10b960e2c24f87fb039615cc71684411156053c0bd815d113e17342d685830fda0502064c553028a0712002cba71752081c5d780d700c62b7c00e86f11762006c01a85e10a9e1ab400287430c46189c30a840b04c2096c0648bb1055606e444b82e281931ecc5aa88c302120514064400595be2ea41038baf01ae00745d88ba70d5e00142f0815f0d5a153c031801b006a041c0b78bb10bc2)))) (q (q (ReplayFast.packedGroup 6 0x138c3ce87b109c213cc40f83cd0a160834148889708de119405c8ba70b1a07f430d85cf061e021c188404d801e2ea437888d300fa020404b8fd50a1e214c0f387710cbe09842d887830bbe013204bcba9175e01f47a3800f0de201b416583ef1cde234c7c2801d0f561ed43b884ff09e613bc13083cd066a1e0c44e889700c2039c2d887d70bbe16342a78ba70c3623cc128825f07a6230c18884a4808f2d4c5d48081008e16c2048cbaf037a085c2578ba700c202cc1e983d50c260bea043c239088902060078241042e217c3f2401d80e2110c7858ba901023bdc0078df30442390c00583411bbe07b45d4852b0fee20bc48c89510e6e3d74716861d00a20c540bd85830cae1fb445a89330d26227c7b287cd0d1a069c137857f0342171c14c85ad0a5e00746b6408188d62434599869680fb0c641cc4071892e2ea2036c85706bd00b65d4852b1bbe390c6f989290ad235b200acbb116e6005427b83c4802b2ec40168b7309ee2dec73788d31e923bdc7c2800f174e35b4038806d174e0054038406d863216f4040807d1bc238b4785806c81032dec05982fc808302cc30a804103a2200a03ec17f03060aa456f84f71162150a00ac0b317622dcc27b831900ee060c0bf8039002a0a142e1835d0e9501de5bd82fc80e32dcc5d888d317521dfc16b406d9f8a0e047ae8df30442390c005834103e61d544a887370e06160c24d856907023d741108e430c3a014418a8693011a1fb40f287cd1eca227c24a806b901e0372031c38303860f72016cb73005900f60078ba7016612f4023803d0561011e5d388170bda08043b8403d8b6209043f2402d87de2ec416b4027893637cc5d48ddf0a5615a43fa401f861a0f6c35286130f1a098428c401d9be6377c2b48ba90a560884721831b1c5a24a200dc0b3174d0016002801b005a007427b8bab004e1dd401e801f03f607e40f58155008e007427b801b000a2eac5d7802d004e2e9c01e801f03f205543ba81fb03d60e9c0968399005a2dcc04082e310d5011e5d4884b05d100f60168bab000a006c00e8baf0eea0fbc14784f708f6035419082c302062ea40ca819306460b2c13e84ed008e029a013c01d0ee6001200fc42f15be00b400486f1003e28343ba8b5303f621443f182e3090a07ac535844f02421dbc02185db0bda201c2aa88570689007e427812e803b001400d801d031e1f845d7401d97622eac016801d1752212c3888915003e04143ba82cb1002009a00ecbb1174e2ebc00d800505822b7c5d585e1005a061406a801d175e006c0028ba717620b045d585e1005a245401e802d1762032c002801b05820f3c48a81850bc20c9410c8531110a150411e86290a5a0fbc03884e908ea0a441828735018604c420e8552807b2d4c378877500e20a443578b371666052c0518438803b24545a981fb02861dd400481eb007a2eac01681fb11ee007201ec07100c60a443578553049e01b459b8b3312f625f42df82610d6618540358959000a0fbc0c2801b090220f41ba87d104621bcc01e849d084e235c266401d805a2ec403589f1122a237c2f08b39141a11a400e827112fe256c46b82150e91007656f8bb10bc200740164063800a0a0c00d405982d629a2023cac715be1aac4008336805b001400d802d0d062eba016c01b000a01f423d83ef00b22eac378884b005a2d542898c250a1e2ebc06d8adf0e22011c27f87b109c6137426c87c115fe055420a815714ca0cf45418261174e04342588086808f006c00283ef0e222eac56f850f184a2d5442580630b0e13dc1cc80470f0e056c0f485e10bb6175425582c90e56205400181b305262c3c03b402d803600141f7805917561bc442588ff1762178447982b30d5e057c5d782c115be1c44413802d032a064c02182ab03b61eca043c0430366176c2ac406397562b7c378884b1762035c2f0802d00c62eac4258bb10bc21e1c36b850f16aa20c40ab813d010e03e42324063943a018a043cbb1123a0514356407d97560164002807d16aa143c04385d907fe10045d387d1175e0f4c00d800505822884378871115be050c40f846108da083417b86330451021e03e8a0d00b22eac2878b5510961b7c3c385db0de21c4456f8ac701a21dba03ec0590ea62ec447f800480b32eac0a1807d184a2ebc0028ba907de2e9c02c84f7010e0e642a1882080b300145d58ba9030a0fbc00d8baf058211d403e8ba70b4e08f411b86dd0a1612741e98481118a144c2878c250a062d545d885e10f120194271829109fe01b4253891d124225840f582db071a04cc3a386270d661194205826100b1021e00d83d3076e00140c2850b0a060b0424084730c12169c11b86dd0a0a074c41483b307ca03ec07f822880fb2eac0a18005175e2ea41f7807d010e2e9a03ec00507de2ebc5d58ba9176223cc03e408780360c641b383b7000a0614160848108e6182427084991042169c493856280fb001400d82c107de01c415986ae80f7218437b407583562182002c005175501ae48a81e280cf23ac2f740538cae16947b88f730d223d944cc84bf00a6227a002c143000900b616e80d30f01009e205806b034500765068bb1167218c415c40058de22b7c00e877516a6001400d807b003a001418c8775174e006c03e801d00121bc456f8775174e001400d8a0d069210bc0338baf074e) (ReplayFast.packedGroup 6 0x1665d4823b0455010605b8040802b39bc00a4041801a234c217802d16e6009a016cad317622ce445083cc804f1dfc16b40238b2614fa00ac0510ada009a006c015001a2dec5b985130f660cb419580b717521e844c2817504061dc200acb73001a144c3d9832b065a2dec0168baf16e6003428987b306321edc46980150efe008a016cba904761e844c28231040605d2011c8d3159a144c159865f001e1c445bd8ba70166095c10c88bd030216c428f806115be096200ec8cf112e182a00dcba7004602cc12b871504e60b1438e80e1088d0036007801d16f62dcc016823b001a0054469801b00b21b945a984c1174e021c56f8675037a3c2c77b8e6f1be6023c430891912a222441108e4300160d0439b8509175e3f147c283d300c638b46f0807d01021a4c494831b02c2033c2c180411e8e01ac28887ed03ca1f342e6852f020201de30986330d4901065d38b530dca2dcc5bd831900ee060c020405995be0054006801b005a08ec5bd86f116a613045d3808700b1023e6b6849a810f1ca41534059801e00745bd802d001a005448a801b00ce11ac7858ef71cde37cc6b68075093624644a888910442390c00583410e6e14245b98fc51f0a01647a3855702e2160c0238de10ad201f4349889f0a221fb40f287cd0b9a14bc18d80871c5a24a2043c6890536127a03ece6f00a238b430e40478de22b34165804680cf2e9c5a986f10bda200c30a4059974e2d4c3788b7316f60c6403b81830081003656f8f0b1dee00745bd8e6f001e37cc5b9802d001a38b40f9875512a222441108e4300160d0439b8675013a3d747e28f8500ce003404e808b07b6003c33a81bd1eba00b47858baf1dee37cc1108e43001600745bd8e6f06822dcc7e28f85070221e47ea80590e222a8c6f081ed1c5a1fdc0f9861d123209ac028873711221a4c0b985830b8a0624137857f032222d43f6808d11720584080831b125215a46b583d3011d019e7a380670e2237840f687f70c3a01443498315030e160c03e89290ad235b2033cf0b1dee22440078df30442002c73783410e6e38b433a809d175e234c7e28f8500c637840f680810fee019c4948693062a01f40c38582810337cc2b48d6c80fb3bdc7858baf063601ac7b285a50fda07943e6838f0d2206fc30b4063837a003c3bf8549010212bc10b8a8302fe06740cd8ba700c2098421280b307a60f541a6827f0569016618c8879001e0b5c51083f707ea0d34130868f16aa1eca006cadf005a2dec006872904762e9c2d3400d801a3d1c00786f1003a234c02c88b11bc207b47ae802d1e162ebc77b8df30442390c0058b7b1cde0d045b98b7116da00547e28ab7159e2afc063806307d20fdc1fa8c2d1faa0d3423c82610cda191c03080870eaa254439b8703174e35b41e9825f04a2126c3e3832d028e02bc71687b301c6047c30e8503039e072406440638de2031c7a38de11eba3bdc6f982211c86002c1a08fc51f0a38b40f9875512a21cdc44887030b06018c04f8d6d093615a430e80510d260c5432b87ed00fa0792044cfc508d60f6c0eb40879c5a07c203ec7cd1eca227c121806a80c73d1c6f081ed1eba3bdc6f9846b0aae195c3f681e50f9a3d9444f869300a218743da87f709fe3814703849f111e1e6c4c58708801b00b45bd806307ee0fd423c8ba7007200343e3406396e60b5a02ccef7001e37cc1108e43001600745bd8e6f06822dcc5108e2d03e61d544a887371eba00b47858b7116da00547e28f850de201f400e8a1f001e1bc477b8df30442390c0058b7b1cde0d045b98a211c5a07cc3aa89510e6e2a345518f5d005a3c2c5b88b6d002a3f147c2806d05ae3d1c023808908861c0c02c8fc51dee37cc1108e4300160d040f9875512a21cdc3818583102e3c2c52a8a4d1ada126c30e80510d260c5432b87ed03ca1f347b2889f0b822434293829680b33f5402c8923119a2e9c6b680b309361ed447986150c3a13cc28582510f72018a02ccfc51dee37cc110800b16f639bc1a087371e8e3d7438185df1e1638b45b88b6d16e61ed427f854f132a263448683831ada01640ec407d9bc20b5c7a3807d0e0635b42c1849b0ad218740288693062a195c3f681e50f9a3d9444f84a100d501f655184890886031c3c0890f01562422031c06303b1016624d861c805b2ea405b8015003a2dcc5b68b7116f639bc016804d922a2ea4566807111a61dfc0268ba90efe0b5a026c3d909fe1ed2016cf0b1dee377c0f6800f1be62ea429587f7105e24644a888910442390c3888f5d1c5a18740288693005a12241d2402d9f8a3e1477b800f1be60884721800b0682377c0f68ba90a561fdc417891912a21cdc0b985831c5a1874028804d1e8e0c5432b87ed03ca1f347b2806b005901365d488d30efe0b5a00ecb7b003a006c2b6404791a6013444e815903aa011a026c1b3017a1862023c1690359007654a8b7b16e62a945b88b6d155a2a7400a8ba907de234c7e2800f0de201b400e891500362d4c023889d115a016432e4047808e11c4233845f012201c40218ba709822d4c5d482cb0b620adc08985df0bda1eac23282010b1a22f430d853d065205e43c781550f962efc03982ff14fe073200ec00f17521bc403683ef009a06540c9847108ce02441568fd5175e0aac1cc8f4707de23345d482cb1cde234c7c2801d0f56)) (q (ReplayFast.packedGroup 6 0x37cc7218e6f03e61d544a888d30006003c0778fc51f0a3d747a38e6f1be60884005820b04da3c2c220817b0b0600045d780db05961bc456f8fd507a602cc1858bb10e2214ac6b6884b004a227c455831b125222c42ca8569143a377c171800d003221241308095024a1dec3fe40259f8a2b7c7b2874d0fda079445a87cd0b923dc47b98189133209bc00f81b4803302cc11340159eba3d1c5d886570b4a0064492400d8c9a12ea001c8d30002000c0068baf17620fbc1608ba90902061402581a9076e08ec1dc84730c1213c424c8771009e0c140e98bbd05c20f0c1c6813500560a22006c0031762009a001c00307de2e9c0598653032a064c2b74003801a00045d780150f6e26bc48e892105820fbc3788ba701660f4c0018711154a1f5c2fc84e100c22d5446182ef041a0b6403282f6802b2ebc0068ba70166000c00a8a9d152a2a940008711174e02cc37880db07a600a4013856d0ca22d4c1f88977007a200c392822f018a051c11f8036802b39bc0078df31ada01d424d891912a22e9c0598e430442005478585e90ece20742d783ef00022ebc00187110a560c2c0068f851eba1bc40148e2d0ada3f546ef8adf0ad201b4494831b115622e40678b6d16e22a545528071004e00947a38fc5113e160c7b2874d00361fb44dd868d0b92069c137857f03c20e5c1ed85df0a4e153c27f87b480530b0c0c98195055600a2012cb390bee010408d400d87de003419780c1174e194c0ca81930add00360068baf004a018c7a340259cde003c6f982211c86002c48a8e2d03e61d544a8820b04da3c2c000830b1eba3e145d38d6d0166000c2b680150a56377c220856902f624a418d88ab113e3d943a687ed05462b34038801b1242247430f8ba707a602cc00086f105821edc1f78adf007e00847e284e110a61ed42858fd509e622d4499868d034e09742bf81e1039204ac1848057004900a61f7850f09c1009608b836505d9006e3e680b7088500360608003137a1cec1658a1d05c5000e5d4856c8003050c00180011762003400d88d3004a1db45d382570c562ea411d822d0e52232a012c0250f6e000c28987b2804b006c46980030052144c006821301820e4c5d387a304ae02645d782730c562ea411d84bb045a06dc19681470e52009406f8adf040a054c56781dd0de2004200dc02900062ebc00d402180ee2e9a001c001001a01e400188d3001a01f4001800d004201647e24021801a00040018baf00622ec4490891d00b6378471680211dee39bc0078e2d001a00040148003175e00c43db805b1bc23c2c1108e431be607b433a87f70c3a01447c28f471eba002c1a081f30eaa254439b831502f6160c045809d07b606f4040892900a62e9c18d806b1faa0f4c7b280330e9a04043f6852f0e2e0152010cf0b1dee39bc0078df30442390c005834103e61d544a8873703d6234c0148f5d00023d1c5d8800d1f0a14345d38d6d01660f4c24d85690c3a014418a80430d2605ec3f6858300aa036405680610886184c3e68f65113e01ac01088e480fb18ac5d440799762247c34c405b91a618aa021cf47062a1a4c02140539e8e2ec430e8051062a1a4c0bd85830b8a062412e857f032222d43f6865700a6010c348809d037d010e7a38bb10cae1694339844280630034001896f11a60304311870b0a1a180a001c003174e02cc2b6400380022ea45d883ef0de200344698acd059601c401887b7124207541be83bb0b1a056434580430d2e1e7442580030e1e19bc1a380f3100d00c639d8a1d05c625ba014c00d00022ec448a803111a62e9c3158ba9047603042608adf0de22d4c0438ab1143e00a2018cba7016615b4000800d17622ea416584c10051008e5d485930f1a192401140038c4e165417540018006000400688d30a75001e5d383b500ae047c08c40018006016c0068031070a2ea40038001174d001e018800d00b6001c001403180b60e145d48078800f00245a687ad11a624ac0cb803110d6193c4e28645090e2c8c4f58abf09b6196442b800705aa1d743a785228047008c5d4405b80b60a040014001847602cc12b8093045a12ec39480010a4a287c014405b8006003402d807910f2141a03ccba7016615b202dc8d3001a2ea4031862a80b32b7c2cd403f941a1cea014c2e310d5000e5d78003174e095c03c808311260f4c28b80990a261b3c5a5820d020e207a001cbaf0286234c0068ba701660f4c02c803f0f5a000c01f8059174e0f4c059800d054a1bc41c2878916962ea418c84f7047616f401488cb0a1e1ca436780a90459000e56f86f1070a286c5a58ba9104221c435f8a65063208ec0018ba9016615b2001c8cb0e5208b41308803100a049c422837f0006133c39c402987a6286c18c8565070a2ea411d84f711a61afc1f38317030a02c40148151007100fe02c8fc5174e0f4c0598ef7001e37cc1108e43001639bc1a088d307023d740068f8510f23f5456f80631ada126c03a891912a21cdc3158ba9047601f4510870707ee0fd435f803900b60d6c01f86131fca01140808e2d0c3a014448b81770b0617140c4825d0afe064445a87ed011a22e4785869280fb13dc18c84e280c70c641cc4059958a2e9c05988d3001a2b7c506859b066e2ea42b64041941a0212006c00d158a01045d480590e5206142f1405996f6010402c80b3174d) (q (ReplayFast.packedGroup 5 0x1c44378806d059614ac09f802d008e00247e281bb1cde35b40288569062a24a435b831b01ba144413a800700022ebc5d483af001e2b7c05f88d300222ec41c28711008e2e9c09f877f064e233456686f100da0b2c1e482d10d960ec400689b303aa17e42c6806111f6000c479875f0a1609a404d845d022e094434e83110029003600984ff0f69001e00689b1009a004c7ae84ff095a1ec47b2800700bd0056248840680272ea45d88ba70bbe205c1938697003a03ac2a787ab0f3a068c0248995131a08042c68869117a0532008c3ab06b222c42ba400397522b34123400180062dcc000891f0d310006000800317620e140088bae800f1bc45d383d3003e001c13080f48007050c001400996f621743d385f50c7618f441f870d0de22b7c33682cb00ba1f5c3c1880103aa0fec29987330a69000e0008013175e000c05c80bb05e1000e0018009002e1ca400a401780262ea417e401595be0332009c00301de0022008cba9091a012c11d803b09ee0a3c1dc8319002e01fc3d082e702720114017400980060044004801319060c645d484f70efe1aaa009c00d17510046000848d001213dc1478873174e2ebc00b803500710036469862a8017144c3d9832b08f2144c3e3832d0f6500263788adf00122e9c059800100762ea45d7803507a6036c3e1834d0c0602540a382610ef6039408b4009974e00243a98bb08013003c0058001175e000c0068013001100360008baf01b6002c0598011003200340a381e900d10046005800f0e222b7c378806d03f60042009c3e901b600d400c8013055900263888adf0de201b45a982cb07d22ec448a8009027e1dd42f08801002222bc50e87411086159c1df82910892135c1a7842880230b2c5d88915001204fc388884b0eea178417187d711be1624039819f01ed002e1108e6f00160144059800f0a5637cc0088e430432377c71681ed112a23ac2b48d6c8023003c0088e2d0c39004624d8d6c8017000c077800b0132144c12b8f0b175e0f4c7ae80b300020c2c0018bb1001e1c447378df304321c543d98ddf1c5a1edc0f681f3112a1bb434385b312a2004437f81e7159a0904078806f0b6100467e28f851e8e11040bd85830bd2144c3d987b7176204fc3888fd515be1bc44698acd0c561dfc011824116e20acc2218089022a004404f881701d6039c3d7400b80161d4c5d8400b80162ebc46a8e431e163d74000830b0006003c38882211e8e39bc7c28df31f8a036c00c8e2d1bbe07cc0f68755112a20744a885b3088205ec2c18acd004635b47168f5d0a563d1c5d88df30ad224a418d88ab113e00547b287ed00360792005ce2d001e) (ReplayFast.packedGroup 4 0x5d58005110200240038001017e000c11d822f04c215b40078603175e234c0068adf02c61bc421c87830016027405085ff0d1e042c3d58a1d03321542005c001017e000c11d822f04c2003c3018009175e0c9c00581630de210e404d85450c8e01841e480e5022d002e0008009001e2ebc19388d3017e180c001856d047608bc13080070016058c378843901362b7c3c1864700c22ec43c4866d12f2060c38d83c90f8e19f43ea829d059a1b2c3da836d0522105c20d84ff0dc606cc0788021022e26c427d80e9034a092a006c32707920a941f4850f06d60e1c04d8adf0de21a1421c400b800202fc001897903061c6c5d784eb00722e9a004c001017e000c38d856d0c06002c5b988ca800f003c00080bf0006180c38d8979030608ec1178261000e00245d88327122a00340078001017e000c301871b12f2060c11d822f04c2001c0048bb107d21e241c3400d95be1e2403387ef0cda1bc43c183030092150c4b4897709fe042c1f040098012123c3d6867a800f000405f80030e3615b4003800a8013052c0e088bf14422b7c03382b0800f02fc3018b731195000e5d480b7175e00045d483af1dee003c6f98ddf03da225403d886115be02fc469801117620e143cb8755044a0884721877f1c5a18741358737159a01c42218f47064e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88018006000008080006000000004080020008000000814000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88018006000008080006000000004080020008000000814000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88018006000008080006000000004080020008000000814000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 52, 59, 87, 101, 115, 122, 157, 158, 175, 183, 205, 206, 219, 220, 231, 235] 0x88018006000008080006000000004080020008000000814000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j16.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
